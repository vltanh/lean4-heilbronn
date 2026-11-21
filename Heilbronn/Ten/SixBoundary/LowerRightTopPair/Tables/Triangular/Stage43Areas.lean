module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage42Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage43Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 43 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage43Areas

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

theorem previous42 (hg : AllHold (SFact.Holds W) Context16.given) :
    AllHold (SFact.Holds W) Context15.given := by
  have hn : Context15.given.all (Context16.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(145447813/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (145447813/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(333547/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound38 S ht (previous42 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(310477/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound40 S ht (previous42 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(645297607519/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (645297607519/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(7581/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound48 S ht (previous42 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(8080504253/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (8080504253/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(2931/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound50 S ht (previous42 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(122539/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound52 S ht (previous42 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(188377/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound56 S ht (previous42 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(95377/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound58 S ht (previous42 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(170029/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound66 S ht (previous42 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(727239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (727239/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(58057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound78 S ht (previous42 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(13109/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound88 S ht (previous42 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (120837170491/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(62515155969/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (62515155969/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(125493/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound94 S ht (previous42 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(667652591067/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (667652591067/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(168613/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound102 S ht (previous42 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(223341/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (223341/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(2878/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound106 S ht (previous42 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),false,(106530279547/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,6) false false [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])] (106530279547/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(1)⟩ : Endpoint).Holds (areaVars W) := by
  exact (S.domain.area_vars (areaIndex (1,5,8))).2

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(241869/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound114 S ht (previous42 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(23999/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound116 S ht (previous42 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),false,(18990201123/25000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,9) true false [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9])] (18990201123/25000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),false,(276133/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound125 S ht (previous42 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(136809/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound126 S ht (previous42 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound128 S ht (previous42 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(314076723827/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (314076723827/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(2501/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound136 S ht (previous42 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(143959/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound154 S ht (previous42 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(47259/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound160 S ht (previous42 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),false,(108796840441/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,9) true false [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9])] (108796840441/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(28673/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound170 S ht (previous42 hg)

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound178 S ht (previous42 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(147547/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound188 S ht (previous42 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(124477/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound190 S ht (previous42 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(48839/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound194 S ht (previous42 hg)

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(124231/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound206 S ht (previous42 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(106369/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound210 S ht (previous42 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound220 S ht (previous42 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(143959/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound222 S ht (previous42 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(323407/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound224 S ht (previous42 hg)

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(137407/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound226 S ht (previous42 hg)

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage43Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(1981/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage42Areas.bound232 S ht (previous42 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,9),true,(1981/15625)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(137407/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(323407/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(143959/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(329959/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(4869503823/6250000000)⟩,
    ⟨areaIndex (4,6,9),true,(106369/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(124231/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(48839/500000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(124477/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(147547/1000000)⟩,
    ⟨areaIndex (3,5,8),false,(583597/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,6),true,(5669/40000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130341137577/250000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,6),true,(28673/200000)⟩,
    ⟨areaIndex (2,7,9),false,(108796840441/250000000000)⟩,
    ⟨areaIndex (2,7,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,6,9),true,(47259/500000)⟩,
    ⟨areaIndex (2,5,9),true,(143959/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(2501/25000)⟩,
    ⟨areaIndex (2,3,8),false,(314076723827/1000000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(5669/40000)⟩,
    ⟨areaIndex (2,3,4),true,(136809/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(276133/500000)⟩,
    ⟨areaIndex (1,8,9),true,(279/1000)⟩,
    ⟨areaIndex (1,7,9),false,(18990201123/25000000000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(23999/200000)⟩,
    ⟨areaIndex (1,5,9),true,(241869/1000000)⟩,
    ⟨areaIndex (1,5,8),false,(1)⟩,
    ⟨areaIndex (1,5,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,5,6),false,(106530279547/250000000000)⟩,
    ⟨areaIndex (1,4,9),true,(2878/15625)⟩,
    ⟨areaIndex (1,4,8),false,(223341/250000)⟩,
    ⟨areaIndex (1,4,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,4,7),true,(168613/500000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),false,(667652591067/1000000000000)⟩,
    ⟨areaIndex (1,3,8),true,(125493/1000000)⟩,
    ⟨areaIndex (1,3,7),false,(62515155969/125000000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),false,(120837170491/125000000000)⟩,
    ⟨areaIndex (1,3,5),true,(13109/40000)⟩,
    ⟨areaIndex (1,3,4),false,(223341/250000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(58057/500000)⟩,
    ⟨areaIndex (1,2,5),false,(727239/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(170029/500000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(95377/500000)⟩,
    ⟨areaIndex (0,5,8),true,(188377/500000)⟩,
    ⟨areaIndex (0,5,6),true,(122539/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(2931/25000)⟩,
    ⟨areaIndex (0,4,8),false,(8080504253/10000000000)⟩,
    ⟨areaIndex (0,4,8),true,(7581/25000)⟩,
    ⟨areaIndex (0,4,7),false,(21803/25000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(645297607519/1000000000000)⟩,
    ⟨areaIndex (0,3,9),true,(310477/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(333547/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(145447813/200000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (1,2,9) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,3,9) 6
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .fan (1,4,8) 9
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .fan (1,5,8) 9
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .fan (1,7,9) 6
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨7,1,2,3,9⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨9,1,2,5,8⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨9,1,3,4,5⟩
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨1,3,4,7,8⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨8,1,3,4,7⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨9,1,3,4,8⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨1,4,6,8,9⟩
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨1,5,6,8,9⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨6,1,5,8,9⟩
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨9,1,5,7,8⟩
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨3,2,4,7,8⟩
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def relation16 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause16 : Clause := [(relation16.index facts false).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel)

def terms17 : SignedPoly := [((-1),[(3,6,8),
    (2,3,8)]),
    ((1023/1000),[(3,6,8)]),
    ((-1023/1000),[(2,6,8)])]
def clause17 : Clause := [(terms17.index facts).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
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

def terms19 : SignedPoly := [((1),[(1,7,9),
    (1,8,9)]),
    ((-1023/1000),[(1,7,9)]),
    ((1023/1000),[(1,7,8)])]
def clause19 : Clause := [(terms19.index facts).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation20 : Relation := .affine (0,3,4,6)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (0,3,5,6)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (0,3,6,9)
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .affine (1,2,6,9)
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .affine (1,3,4,6)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (1,3,5,6)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .affine (1,3,6,9)
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .affine (1,4,6,7)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (1,6,7,9)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .affine (1,6,8,9)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .affine (2,4,8,9)
def clause30 : Clause := [(relation30.index facts false).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel)

def relation31 : Relation := .affine (2,5,8,9)
def clause31 : Clause := [(relation31.index facts false).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel)

def relation32 : Relation := .affine (3,4,8,9)
def clause32 : Clause := [(relation32.index facts false).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel)

def relation33 : Relation := .affine (3,5,8,9)
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .affine (4,6,8,9)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .affine (5,6,8,9)
def clause35 : Clause := [(relation35.index facts true).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel)

def relation36 : Relation := .affine (5,7,8,9)
def clause36 : Clause := [(relation36.index facts true).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel)

def relation37 : Relation := .plucker ⟨9,0,3,4,5⟩
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def relation38 : Relation := .plucker ⟨7,1,2,3,4⟩
def clause38 : Clause := [(relation38.index facts false).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel)

def relation39 : Relation := .plucker ⟨4,1,3,8,9⟩
def clause39 : Clause := [(relation39.index facts true).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel)

def terms40 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause40 : Clause := [(terms40.index facts).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause41 : Clause := [(terms41.index facts).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause42 : Clause := [(terms42.index facts).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause43 : Clause := [(terms43.index facts).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation44 : Relation := .affine (0,3,6,8)
def clause44 : Clause := [(relation44.index facts false).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel)

def relation45 : Relation := .affine (0,4,8,9)
def clause45 : Clause := [(relation45.index facts false).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel)

def relation46 : Relation := .affine (0,5,8,9)
def clause46 : Clause := [(relation46.index facts false).getD []]
theorem clause46_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause46 :=
  UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel)

def relation47 : Relation := .affine (0,6,7,8)
def clause47 : Clause := [(relation47.index facts true).getD []]
theorem clause47_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause47 :=
  UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel)

def relation48 : Relation := .plucker ⟨8,1,3,4,9⟩
def clause48 : Clause := [(relation48.index facts false).getD []]
theorem clause48_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause48 :=
  UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel)

def relation49 : Relation := .plucker ⟨4,1,5,7,9⟩
def clause49 : Clause := [(relation49.index facts true).getD []]
theorem clause49_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause49 :=
  UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel)

def terms50 : SignedPoly := [((1),[(1,2,9),
    (1,8,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,8)])]
def clause50 : Clause := [(terms50.index facts).getD []]
theorem clause50_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause50 := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation51 : Relation := .plucker ⟨8,1,2,5,9⟩
def clause51 : Clause := [(relation51.index facts false).getD []]
theorem clause51_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause51 :=
  UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel)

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
    clause48,
    clause49,
    clause50,
    clause51]

def steps0 : List Step := [.regular ⟨.polynomial 0,[63,
    28,
    43],⟨areaIndex (1,2,9),true,(18977/62500)⟩⟩,
    .regular ⟨.polynomial 1,[59,
    17,
    44],⟨areaIndex (1,3,9),true,(310477/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[53,
    8,
    43],⟨areaIndex (1,4,9),false,(130341/250000)⟩⟩,
    .regular ⟨.polynomial 3,[50,
    4,
    44],⟨areaIndex (1,5,9),false,(157/250)⟩⟩,
    .regular ⟨.polynomial 4,[49,
    4,
    47],⟨areaIndex (1,7,9),true,(339779/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[67,
    19,
    0,
    42,
    30],⟨areaIndex (1,3,7),true,(18697/200000)⟩⟩,
    .regular ⟨.polynomial 6,[5,
    7,
    47,
    35,
    2],⟨areaIndex (2,8,9),true,(2723/25000)⟩⟩,
    .regular ⟨.polynomial 7,[5,
    18,
    53,
    28,
    4],⟨areaIndex (3,5,9),true,(49263/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,5,9),true,(49263/500000)⟩,
    ⟨areaIndex (2,8,9),true,(2723/25000)⟩,
    ⟨areaIndex (1,3,7),true,(18697/200000)⟩,
    ⟨areaIndex (1,7,9),true,(339779/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(157/250)⟩,
    ⟨areaIndex (1,4,9),false,(130341/250000)⟩,
    ⟨areaIndex (1,3,9),true,(310477/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(18977/62500)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[2,
    60,
    64,
    61,
    69],⟨areaIndex (1,7,8),true,(119873/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[61,
    24,
    0,
    32,
    17],⟨areaIndex (1,3,8),true,(31407/250000)⟩⟩,
    .regular ⟨.polynomial 10,[8,
    16,
    51,
    31,
    7],⟨areaIndex (3,8,9),true,(105149/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[63,
    54,
    61,
    55,
    51],⟨areaIndex (1,4,6),true,(147691/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[60,
    55,
    58,
    56,
    52],⟨areaIndex (1,5,6),true,(157403/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[57,
    17,
    56,
    18,
    62],⟨areaIndex (6,8,9),true,(103431/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[9,
    15,
    55,
    16,
    10],⟨areaIndex (7,8,9),true,(111363/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[54,
    30,
    52,
    38,
    50],⟨areaIndex (3,4,7),true,(123123/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,4,7),true,(123123/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(111363/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(103431/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(157403/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(147691/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(105149/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(31407/250000)⟩,
    ⟨areaIndex (1,7,8),true,(119873/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 16,[54,
    31,
    53,
    35,
    51],⟨areaIndex (3,5,7),true,(124579/1000000)⟩⟩,
    .support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [34,
    52] ⟨areaIndex (2,6,8),true,(102247/1000000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [17,
    73] ⟨areaIndex (1,2,3),true,(105469/1000000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [14,
    59] ⟨areaIndex (1,7,8),true,(156349/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[104,
    50,
    92,
    103,
    99,
    54,
    12],⟨areaIndex (3,6,9),true,(25177/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[99,
    0,
    88,
    102,
    109,
    2,
    20],⟨areaIndex (1,2,6),true,(125153/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[100,
    1,
    89,
    103,
    107,
    16,
    17],⟨areaIndex (1,6,7),true,(25727/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,9,false⟩,[87,
    53,
    10,
    1,
    21,
    57,
    15],⟨areaIndex (3,6,9),true,(62979/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,6,9),true,(62979/500000)⟩,
    ⟨areaIndex (1,6,7),true,(25727/200000)⟩,
    ⟨areaIndex (1,2,6),true,(125153/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(25177/200000)⟩,
    ⟨areaIndex (1,7,8),true,(156349/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(105469/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(102247/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(124579/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[88,
    54,
    11,
    2,
    19,
    50,
    26],⟨areaIndex (6,7,9),true,(661/5000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[76,
    31,
    66,
    75,
    6,
    64,
    61],⟨areaIndex (2,3,9),true,(107979/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[77,
    32,
    67,
    76,
    20,
    10,
    41],⟨areaIndex (3,7,9),true,(102457/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[74,
    32,
    71,
    14,
    8,
    65,
    63],⟨areaIndex (2,3,6),true,(20329/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[75,
    29,
    69,
    74,
    88,
    46],⟨areaIndex (3,5,9),false,(336021/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[69,
    15,
    72,
    73,
    116,
    104,
    102],⟨areaIndex (0,4,6),true,(26497/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[70,
    16,
    73,
    74,
    116,
    101,
    100],⟨areaIndex (0,5,6),true,(39311/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[53,
    37,
    20,
    52,
    21,
    82],⟨areaIndex (1,8,9),false,(276121/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,8,9),false,(276121/500000)⟩,
    ⟨areaIndex (0,5,6),true,(39311/250000)⟩,
    ⟨areaIndex (0,4,6),true,(26497/200000)⟩,
    ⟨areaIndex (3,5,9),false,(336021/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(20329/200000)⟩,
    ⟨areaIndex (3,7,9),true,(102457/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(107979/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(661/5000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[54,
    38,
    21,
    53,
    4,
    64,
    14],⟨areaIndex (2,6,9),true,(96191/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[55,
    39,
    22,
    54,
    16,
    45,
    36],⟨areaIndex (5,7,9),true,(34933/250000)⟩⟩,
    .regular ⟨.polynomial 20,[4,
    115,
    58],⟨areaIndex (0,3,4),true,(7377/20000)⟩⟩,
    .regular ⟨.polynomial 21,[4,
    116,
    55],⟨areaIndex (0,3,5),true,(391969/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[117,
    103,
    12],⟨areaIndex (0,3,9),true,(155979/500000)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    80,
    4],⟨areaIndex (1,2,9),true,(39293/125000)⟩⟩,
    .regular ⟨.polynomial 24,[26,
    96,
    62],⟨areaIndex (1,3,4),true,(48007/125000)⟩⟩,
    .regular ⟨.polynomial 25,[26,
    97,
    59],⟨areaIndex (1,3,5),true,(6127/15625)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,3,5),true,(6127/15625)⟩,
    ⟨areaIndex (1,3,4),true,(48007/125000)⟩,
    ⟨areaIndex (1,2,9),true,(39293/125000)⟩,
    ⟨areaIndex (0,3,9),true,(155979/500000)⟩,
    ⟨areaIndex (0,3,5),true,(391969/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(7377/20000)⟩,
    ⟨areaIndex (5,7,9),true,(34933/250000)⟩,
    ⟨areaIndex (2,6,9),true,(96191/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 26,[98,
    83,
    16],⟨areaIndex (1,3,9),true,(155979/500000)⟩⟩,
    .regular ⟨.polynomial 27,[29,
    18,
    51],⟨areaIndex (1,4,7),true,(400557/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[19,
    85,
    17],⟨areaIndex (1,7,9),true,(70767/200000)⟩⟩,
    .regular ⟨.polynomial 29,[87,
    86,
    29],⟨areaIndex (1,8,9),true,(289431/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[37,
    75,
    50],⟨areaIndex (2,4,8),true,(7373/25000)⟩⟩,
    .regular ⟨.polynomial 31,[38,
    74,
    46],⟨areaIndex (2,5,8),true,(345879/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[35,
    67,
    52],⟨areaIndex (3,4,8),true,(291149/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[36,
    39,
    48],⟨areaIndex (3,5,8),true,(11867/40000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,5,8),true,(11867/40000)⟩,
    ⟨areaIndex (3,4,8),true,(291149/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(345879/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(7373/25000)⟩,
    ⟨areaIndex (1,8,9),true,(289431/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(70767/200000)⟩,
    ⟨areaIndex (1,4,7),true,(400557/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(155979/500000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 34,[54,
    57,
    34],⟨areaIndex (4,6,8),true,(757/2500)⟩⟩,
    .regular ⟨.polynomial 35,[50,
    53,
    35],⟨areaIndex (5,6,8),true,(34039/100000)⟩⟩,
    .regular ⟨.polynomial 36,[51,
    16,
    35],⟨areaIndex (5,7,8),true,(68819/200000)⟩⟩,
    .regular ⟨.polynomial 2,[102,
    57,
    7],⟨areaIndex (1,4,9),false,(510933/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[99,
    53,
    8],⟨areaIndex (1,5,9),false,(617569/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[16,
    64,
    123,
    74,
    24],⟨areaIndex (0,4,9),true,(69567/500000)⟩⟩,
    .regular ⟨.polynomial 38,[116,
    38,
    12,
    91,
    111],⟨areaIndex (2,4,7),true,(4869/50000)⟩⟩,
    .regular ⟨.polynomial 5,[117,
    28,
    12,
    92,
    80],⟨areaIndex (1,3,7),true,(9751/100000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,3,7),true,(9751/100000)⟩,
    ⟨areaIndex (2,4,7),true,(4869/50000)⟩,
    ⟨areaIndex (0,4,9),true,(69567/500000)⟩,
    ⟨areaIndex (1,5,9),false,(617569/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(510933/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(68819/200000)⟩,
    ⟨areaIndex (5,6,8),true,(34039/100000)⟩,
    ⟨areaIndex (4,6,8),true,(757/2500)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 6,[18,
    57,
    12,
    85,
    3],⟨areaIndex (2,8,9),true,(22961/200000)⟩⟩,
    .regular ⟨.polynomial 7,[16,
    68,
    103,
    78,
    5],⟨areaIndex (3,5,9),true,(100807/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[110,
    73,
    38,
    11,
    66],⟨areaIndex (1,3,8),true,(17641/125000)⟩⟩,
    .regular ⟨.polynomial 39,[20,
    65,
    111,
    80,
    81],⟨areaIndex (1,4,9),true,(6003/31250)⟩⟩,
    .regular ⟨.polynomial 10,[19,
    66,
    16,
    81,
    8],⟨areaIndex (3,8,9),true,(13683/125000)⟩⟩,
    .regular ⟨.polynomial 11,[113,
    104,
    1,
    105,
    29],⟨areaIndex (1,4,6),true,(37257/250000)⟩⟩,
    .regular ⟨.polynomial 12,[110,
    105,
    108,
    106,
    30],⟨areaIndex (1,5,6),true,(15741/100000)⟩⟩,
    .regular ⟨.polynomial 13,[107,
    67,
    106,
    13,
    112],⟨areaIndex (6,8,9),true,(26427/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (6,8,9),true,(26427/250000)⟩,
    ⟨areaIndex (1,5,6),true,(15741/100000)⟩,
    ⟨areaIndex (1,4,6),true,(37257/250000)⟩,
    ⟨areaIndex (3,8,9),true,(13683/125000)⟩,
    ⟨areaIndex (1,4,9),true,(6003/31250)⟩,
    ⟨areaIndex (1,3,8),true,(17641/125000)⟩,
    ⟨areaIndex (3,5,9),true,(100807/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(22961/200000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 14,[21,
    65,
    20,
    30,
    11],⟨areaIndex (7,8,9),true,(118771/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[104,
    80,
    102,
    18,
    100],⟨areaIndex (3,4,7),true,(396/3125)⟩⟩,
    .regular ⟨.polynomial 16,[104,
    81,
    103,
    18,
    101],⟨areaIndex (3,5,7),true,(32453/250000)⟩⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [29,
    122] ⟨areaIndex (1,2,3),true,(109189/1000000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [25,
    36] ⟨areaIndex (1,7,8),true,(6513/40000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [20,
    91] ⟨areaIndex (3,4,6),true,(464/3125)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [25,
    92] ⟨areaIndex (2,3,4),true,(18077/125000)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [21,
    89] ⟨areaIndex (3,5,6),true,(29241/200000)⟩]
def state8 : List Endpoint := [⟨areaIndex (3,5,6),true,(29241/200000)⟩,
    ⟨areaIndex (2,3,4),true,(18077/125000)⟩,
    ⟨areaIndex (3,4,6),true,(464/3125)⟩,
    ⟨areaIndex (1,7,8),true,(6513/40000)⟩,
    ⟨areaIndex (1,2,3),true,(109189/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(32453/250000)⟩,
    ⟨areaIndex (3,4,7),true,(396/3125)⟩,
    ⟨areaIndex (7,8,9),true,(118771/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [26,
    90] ⟨areaIndex (2,3,5),true,(148563/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,8,false⟩,[157,
    103,
    42,
    156,
    153,
    109,
    25],⟨areaIndex (3,6,8),true,(149807/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[158,
    104,
    43,
    157,
    37,
    48,
    16],⟨areaIndex (3,6,9),true,(129359/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[159,
    105,
    44,
    158,
    141,
    102,
    24],⟨areaIndex (6,7,8),true,(4897/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[154,
    1,
    143,
    157,
    164,
    8,
    38],⟨areaIndex (1,2,6),true,(127233/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[155,
    2,
    144,
    158,
    162,
    21,
    34],⟨areaIndex (1,6,7),true,(131241/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,2,7,false⟩,[152,
    84,
    143,
    24,
    160,
    23,
    105],⟨areaIndex (2,7,9),true,(1461/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,9,false⟩,[143,
    109,
    16,
    2,
    38,
    53,
    21],⟨areaIndex (3,6,9),true,(129361/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,6,9),true,(129361/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(1461/15625)⟩,
    ⟨areaIndex (1,6,7),true,(131241/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(127233/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(4897/31250)⟩,
    ⟨areaIndex (3,6,9),true,(129359/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(149807/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(148563/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[144,
    110,
    17,
    3,
    38,
    25,
    92],⟨areaIndex (4,6,7),true,(66639/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[145,
    111,
    18,
    4,
    38,
    2,
    47],⟨areaIndex (6,7,9),true,(134883/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[141,
    10,
    19,
    140,
    22,
    103,
    93],⟨areaIndex (4,6,9),true,(107987/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,9),6,0,4,true⟩,[138,
    3,
    126,
    141,
    170,
    48,
    29],⟨areaIndex (0,4,6),true,(2757/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,2,3,false⟩,[135,
    35,
    128,
    22,
    16,
    13,
    120],⟨areaIndex (2,3,6),true,(5193/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[136,
    91,
    41,
    25,
    17,
    14,
    121],⟨areaIndex (2,3,9),true,(111407/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[137,
    92,
    42,
    26,
    148,
    31,
    113],⟨areaIndex (2,7,9),true,(94419/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[138,
    93,
    43,
    27,
    31,
    21,
    102],⟨areaIndex (3,7,9),true,(52197/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,7,9),true,(52197/500000)⟩,
    ⟨areaIndex (2,7,9),true,(94419/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(111407/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(5193/50000)⟩,
    ⟨areaIndex (0,4,6),true,(2757/20000)⟩,
    ⟨areaIndex (4,6,9),true,(107987/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(134883/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(66639/500000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[135,
    89,
    44,
    134,
    48,
    106],⟨areaIndex (3,5,9),false,(40493/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[57,
    25,
    132,
    133,
    175,
    160,
    159],⟨areaIndex (0,5,6),true,(157247/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[112,
    96,
    29,
    111,
    54,
    167,
    161],⟨areaIndex (0,5,9),true,(39389/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[113,
    97,
    30,
    112,
    51,
    145,
    139],⟨areaIndex (1,5,9),true,(253357/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[114,
    98,
    31,
    113,
    33,
    143],⟨areaIndex (1,8,9),false,(549477/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[115,
    99,
    32,
    114,
    20,
    126,
    47],⟨areaIndex (2,5,9),true,(148019/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[116,
    100,
    33,
    115,
    9,
    126,
    76],⟨areaIndex (2,6,9),true,(48293/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[117,
    101,
    34,
    116,
    23,
    108,
    45],⟨areaIndex (5,6,9),true,(146619/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (5,6,9),true,(146619/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(48293/500000)⟩,
    ⟨areaIndex (2,5,9),true,(148019/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(549477/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(253357/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(39389/200000)⟩,
    ⟨areaIndex (0,5,6),true,(157247/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(40493/125000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[118,
    102,
    35,
    117,
    29,
    108,
    45],⟨areaIndex (5,7,9),true,(36089/250000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    178,
    25],⟨areaIndex (0,3,5),true,(99113/250000)⟩⟩,
    .regular ⟨.polynomial 44,[179,
    166,
    24],⟨areaIndex (0,3,8),true,(335807/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[180,
    166,
    19],⟨areaIndex (0,3,9),true,(315361/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[165,
    46,
    106],⟨areaIndex (0,4,8),true,(162567/500000)⟩⟩,
    .regular ⟨.polynomial 46,[166,
    10,
    102],⟨areaIndex (0,5,8),true,(76589/200000)⟩⟩,
    .regular ⟨.polynomial 47,[171,
    170,
    26],⟨areaIndex (0,7,8),true,(21419/62500)⟩⟩,
    .regular ⟨.polynomial 23,[26,
    146,
    8],⟨areaIndex (1,2,9),true,(316819/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,2,9),true,(316819/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(21419/62500)⟩,
    ⟨areaIndex (0,5,8),true,(76589/200000)⟩,
    ⟨areaIndex (0,4,8),true,(162567/500000)⟩,
    ⟨areaIndex (0,3,9),true,(315361/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(335807/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(99113/250000)⟩,
    ⟨areaIndex (5,7,9),true,(36089/250000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 24,[42,
    162,
    34],⟨areaIndex (1,3,4),true,(97627/250000)⟩⟩,
    .regular ⟨.polynomial 25,[42,
    163,
    33],⟨areaIndex (1,3,5),true,(79323/200000)⟩⟩,
    .regular ⟨.polynomial 26,[164,
    149,
    26],⟨areaIndex (1,3,9),true,(315361/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[45,
    29,
    26],⟨areaIndex (1,4,7),true,(413547/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[30,
    151,
    26],⟨areaIndex (1,7,9),true,(89781/250000)⟩⟩,
    .regular ⟨.polynomial 29,[153,
    152,
    45],⟨areaIndex (1,8,9),true,(72927/250000)⟩⟩,
    .regular ⟨.polynomial 30,[53,
    141,
    116],⟨areaIndex (2,4,8),true,(60161/200000)⟩⟩,
    .regular ⟨.polynomial 31,[54,
    17,
    112],⟨areaIndex (2,5,8),true,(22239/62500)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,5,8),true,(22239/62500)⟩,
    ⟨areaIndex (2,4,8),true,(60161/200000)⟩,
    ⟨areaIndex (1,8,9),true,(72927/250000)⟩,
    ⟨areaIndex (1,7,9),true,(89781/250000)⟩,
    ⟨areaIndex (1,4,7),true,(413547/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(315361/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(79323/200000)⟩,
    ⟨areaIndex (1,3,4),true,(97627/250000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 32,[51,
    133,
    118],⟨areaIndex (3,4,8),true,(36933/125000)⟩⟩,
    .regular ⟨.polynomial 33,[52,
    55,
    114],⟨areaIndex (3,5,8),true,(303271/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[120,
    31,
    50],⟨areaIndex (4,6,8),true,(61339/200000)⟩⟩,
    .regular ⟨.polynomial 35,[116,
    19,
    51],⟨areaIndex (5,6,8),true,(345327/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[117,
    19,
    51],⟨areaIndex (5,7,8),true,(356127/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[168,
    123,
    7],⟨areaIndex (1,4,9),false,(31791/62500)⟩⟩,
    .regular ⟨.polynomial 3,[165,
    119,
    8],⟨areaIndex (1,5,9),false,(153823/250000)⟩⟩,
    .regular ⟨.polynomial 37,[19,
    130,
    28,
    140,
    30],⟨areaIndex (0,4,9),true,(36769/250000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,4,9),true,(36769/250000)⟩,
    ⟨areaIndex (1,5,9),false,(153823/250000)⟩,
    ⟨areaIndex (1,4,9),false,(31791/62500)⟩,
    ⟨areaIndex (5,7,8),true,(356127/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(345327/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(61339/200000)⟩,
    ⟨areaIndex (3,5,8),true,(303271/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(36933/125000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 38,[182,
    54,
    12,
    157,
    177],⟨areaIndex (2,4,7),true,(20093/200000)⟩⟩,
    .regular ⟨.polynomial 5,[183,
    33,
    12,
    158,
    146],⟨areaIndex (1,3,7),true,(49527/500000)⟩⟩,
    .regular ⟨.polynomial 6,[18,
    123,
    12,
    28,
    3],⟨areaIndex (2,8,9),true,(118061/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[16,
    134,
    31,
    144,
    5],⟨areaIndex (3,5,9),true,(103981/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[176,
    139,
    55,
    11,
    132],⟨areaIndex (1,3,8),true,(2889/20000)⟩⟩,
    .regular ⟨.polynomial 39,[20,
    131,
    177,
    146,
    147],⟨areaIndex (1,4,9),true,(193247/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[1,
    132,
    16,
    13,
    177],⟨areaIndex (3,8,9),true,(55757/500000)⟩⟩,
    .regular ⟨.polynomial 11,[179,
    170,
    1,
    171,
    34],⟨areaIndex (1,4,6),true,(149973/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,4,6),true,(149973/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(55757/500000)⟩,
    ⟨areaIndex (1,4,9),true,(193247/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(2889/20000)⟩,
    ⟨areaIndex (3,5,9),true,(103981/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(118061/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(49527/500000)⟩,
    ⟨areaIndex (2,4,7),true,(20093/200000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 12,[176,
    171,
    36,
    172,
    35],⟨areaIndex (1,5,6),true,(160147/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[173,
    33,
    172,
    13,
    178],⟨areaIndex (6,8,9),true,(53683/500000)⟩⟩,
    .regular ⟨.polynomial 14,[21,
    131,
    20,
    33,
    11],⟨areaIndex (7,8,9),true,(122719/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[60,
    146,
    168,
    18,
    166],⟨areaIndex (3,4,7),true,(13031/100000)⟩⟩,
    .regular ⟨.polynomial 16,[59,
    147,
    169,
    18,
    167],⟨areaIndex (3,5,7),true,(13379/100000)⟩⟩,
    .support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [59,
    168] ⟨areaIndex (2,6,8),true,(103813/1000000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [30,
    189] ⟨areaIndex (1,2,3),true,(110049/1000000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [26,
    42] ⟨areaIndex (1,7,8),true,(16623/100000)⟩]
def state16 : List Endpoint := [⟨areaIndex (1,7,8),true,(16623/100000)⟩,
    ⟨areaIndex (1,2,3),true,(110049/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(103813/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(13379/100000)⟩,
    ⟨areaIndex (3,4,7),true,(13031/100000)⟩,
    ⟨areaIndex (7,8,9),true,(122719/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(53683/500000)⟩,
    ⟨areaIndex (1,5,6),true,(160147/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [21,
    158] ⟨areaIndex (3,4,6),true,(15039/100000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [26,
    159] ⟨areaIndex (2,3,4),true,(147501/1000000)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [22,
    156] ⟨areaIndex (3,5,6),true,(74163/500000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [27,
    157] ⟨areaIndex (2,3,5),true,(76417/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[224,
    170,
    50,
    223,
    40,
    54,
    16],⟨areaIndex (3,6,9),true,(66309/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[225,
    171,
    51,
    224,
    38,
    168,
    24],⟨areaIndex (6,7,8),true,(158581/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[220,
    1,
    209,
    223,
    230,
    7,
    38],⟨areaIndex (1,2,6),true,(127713/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[221,
    2,
    210,
    224,
    228,
    21,
    34],⟨areaIndex (1,6,7),true,(66113/500000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (1,6,7),true,(66113/500000)⟩,
    ⟨areaIndex (1,2,6),true,(127713/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(158581/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(66309/500000)⟩,
    ⟨areaIndex (2,3,5),true,(76417/500000)⟩,
    ⟨areaIndex (3,5,6),true,(74163/500000)⟩,
    ⟨areaIndex (2,3,4),true,(147501/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(15039/100000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[220,
    63,
    213,
    60,
    45,
    31,
    159],⟨areaIndex (3,6,8),true,(9481/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,9,false⟩,[209,
    175,
    16,
    2,
    38,
    59,
    21],⟨areaIndex (3,6,9),true,(132647/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[210,
    176,
    17,
    3,
    38,
    25,
    158],⟨areaIndex (4,6,7),true,(27127/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[211,
    177,
    18,
    4,
    38,
    60,
    50],⟨areaIndex (6,7,9),true,(137039/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[207,
    9,
    19,
    206,
    22,
    169,
    159],⟨areaIndex (4,6,9),true,(108381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),6,2,3,false⟩,[200,
    34,
    193,
    21,
    14,
    11,
    185],⟨areaIndex (2,3,6),true,(52263/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[201,
    156,
    40,
    24,
    15,
    12,
    186],⟨areaIndex (2,3,9),true,(11257/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[202,
    157,
    41,
    25,
    213,
    30,
    178],⟨areaIndex (2,7,9),true,(95437/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,7,9),true,(95437/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(11257/100000)⟩,
    ⟨areaIndex (2,3,6),true,(52263/500000)⟩,
    ⟨areaIndex (4,6,9),true,(108381/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(137039/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(27127/200000)⟩,
    ⟨areaIndex (3,6,9),true,(132647/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(9481/62500)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[203,
    158,
    42,
    26,
    30,
    20,
    167],⟨areaIndex (3,7,9),true,(26453/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[200,
    154,
    43,
    61,
    47,
    171],⟨areaIndex (3,5,9),false,(161099/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[61,
    24,
    197,
    198,
    241,
    53,
    34],⟨areaIndex (0,4,6),true,(141441/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[62,
    25,
    198,
    199,
    241,
    53,
    64],⟨areaIndex (0,5,6),true,(79833/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[178,
    162,
    29,
    177,
    58,
    233,
    54],⟨areaIndex (0,5,9),true,(198849/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[179,
    163,
    30,
    178,
    51,
    211,
    205],⟨areaIndex (1,5,9),true,(127079/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[180,
    164,
    31,
    179,
    33,
    209],⟨areaIndex (1,8,9),false,(109777/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[181,
    165,
    32,
    180,
    19,
    192,
    47],⟨areaIndex (2,5,9),true,(30111/200000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,5,9),true,(30111/200000)⟩,
    ⟨areaIndex (1,8,9),false,(109777/200000)⟩,
    ⟨areaIndex (1,5,9),true,(127079/500000)⟩,
    ⟨areaIndex (0,5,9),true,(198849/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(79833/500000)⟩,
    ⟨areaIndex (0,4,6),true,(141441/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(161099/500000)⟩,
    ⟨areaIndex (3,7,9),true,(26453/250000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[182,
    166,
    33,
    181,
    10,
    192,
    26],⟨areaIndex (2,6,9),true,(12123/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[183,
    167,
    34,
    182,
    22,
    174,
    45],⟨areaIndex (5,6,9),true,(73939/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[184,
    168,
    35,
    183,
    29,
    174,
    45],⟨areaIndex (5,7,9),true,(36803/250000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    244,
    24],⟨areaIndex (0,3,5),true,(12531/31250)⟩⟩,
    .regular ⟨.polynomial 44,[245,
    232,
    19],⟨areaIndex (0,3,8),true,(10553/31250)⟩⟩,
    .regular ⟨.polynomial 22,[246,
    232,
    19],⟨areaIndex (0,3,9),true,(318647/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[231,
    46,
    172],⟨areaIndex (0,4,8),true,(83269/250000)⟩⟩,
    .regular ⟨.polynomial 46,[232,
    10,
    168],⟨areaIndex (0,5,8),true,(384849/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,5,8),true,(384849/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(83269/250000)⟩,
    ⟨areaIndex (0,3,9),true,(318647/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(10553/31250)⟩,
    ⟨areaIndex (0,3,5),true,(12531/31250)⟩,
    ⟨areaIndex (5,7,9),true,(36803/250000)⟩,
    ⟨areaIndex (5,6,9),true,(73939/500000)⟩,
    ⟨areaIndex (2,6,9),true,(12123/125000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 47,[237,
    236,
    26],⟨areaIndex (0,7,8),true,(344581/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[26,
    212,
    8],⟨areaIndex (1,2,9),true,(317697/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[42,
    228,
    33],⟨areaIndex (1,3,4),true,(393363/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[42,
    229,
    32],⟨areaIndex (1,3,5),true,(401473/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[230,
    215,
    26],⟨areaIndex (1,3,9),true,(318647/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[45,
    29,
    26],⟨areaIndex (1,4,7),true,(208917/500000)⟩⟩,
    .regular ⟨.polynomial 28,[30,
    217,
    26],⟨areaIndex (1,7,9),true,(72453/200000)⟩⟩,
    .regular ⟨.polynomial 29,[219,
    218,
    45],⟨areaIndex (1,8,9),true,(146683/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (1,8,9),true,(146683/500000)⟩,
    ⟨areaIndex (1,7,9),true,(72453/200000)⟩,
    ⟨areaIndex (1,4,7),true,(208917/500000)⟩,
    ⟨areaIndex (1,3,9),true,(318647/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(401473/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(393363/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(317697/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(344581/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 30,[53,
    207,
    182],⟨areaIndex (2,4,8),true,(304061/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[54,
    17,
    178],⟨areaIndex (2,5,8),true,(22601/62500)⟩⟩,
    .regular ⟨.polynomial 32,[51,
    199,
    184],⟨areaIndex (3,4,8),true,(148757/500000)⟩⟩,
    .regular ⟨.polynomial 33,[52,
    55,
    180],⟨areaIndex (3,5,8),true,(61699/200000)⟩⟩,
    .regular ⟨.polynomial 34,[186,
    31,
    50],⟨areaIndex (4,6,8),true,(308747/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[182,
    19,
    51],⟨areaIndex (5,6,8),true,(87061/250000)⟩⟩,
    .regular ⟨.polynomial 36,[183,
    19,
    51],⟨areaIndex (5,7,8),true,(362931/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[234,
    189,
    7],⟨areaIndex (1,4,9),false,(253499/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,4,9),false,(253499/500000)⟩,
    ⟨areaIndex (5,7,8),true,(362931/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(87061/250000)⟩,
    ⟨areaIndex (4,6,8),true,(308747/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(61699/200000)⟩,
    ⟨areaIndex (3,4,8),true,(148757/500000)⟩,
    ⟨areaIndex (2,5,8),true,(22601/62500)⟩,
    ⟨areaIndex (2,4,8),true,(304061/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 3,[231,
    185,
    8],⟨areaIndex (1,5,9),false,(306817/500000)⟩⟩,
    .regular ⟨.polynomial 37,[19,
    196,
    28,
    206,
    31],⟨areaIndex (0,4,9),true,(149371/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[248,
    54,
    12,
    223,
    243],⟨areaIndex (2,4,7),true,(10193/100000)⟩⟩,
    .regular ⟨.polynomial 5,[249,
    34,
    12,
    224,
    212],⟨areaIndex (1,3,7),true,(25007/250000)⟩⟩,
    .regular ⟨.polynomial 6,[18,
    189,
    12,
    28,
    3],⟨areaIndex (2,8,9),true,(60063/500000)⟩⟩,
    .regular ⟨.polynomial 7,[16,
    200,
    31,
    210,
    5],⟨areaIndex (3,5,9),true,(105071/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[242,
    205,
    54,
    11,
    198],⟨areaIndex (1,3,8),true,(73089/500000)⟩⟩,
    .regular ⟨.polynomial 39,[20,
    197,
    243,
    212,
    213],⟨areaIndex (1,4,9),true,(48439/250000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,4,9),true,(48439/250000)⟩,
    ⟨areaIndex (1,3,8),true,(73089/500000)⟩,
    ⟨areaIndex (3,5,9),true,(105071/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(60063/500000)⟩,
    ⟨areaIndex (1,3,7),true,(25007/250000)⟩,
    ⟨areaIndex (2,4,7),true,(10193/100000)⟩,
    ⟨areaIndex (0,4,9),true,(149371/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(306817/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 48,[1,
    198,
    16,
    13,
    243],⟨areaIndex (3,8,9),true,(22583/200000)⟩⟩,
    .regular ⟨.polynomial 49,[247,
    200,
    19,
    204,
    9],⟨areaIndex (4,5,7),true,(93703/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[246,
    237,
    2,
    238,
    35],⟨areaIndex (1,4,6),true,(150221/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[243,
    238,
    37,
    239,
    36],⟨areaIndex (1,5,6),true,(32091/200000)⟩⟩,
    .regular ⟨.polynomial 13,[240,
    34,
    239,
    14,
    245],⟨areaIndex (6,8,9),true,(108277/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[22,
    198,
    21,
    34,
    12],⟨areaIndex (7,8,9),true,(62641/500000)⟩⟩,
    .regular ⟨.polynomial 15,[60,
    213,
    235,
    19,
    233],⟨areaIndex (3,4,7),true,(131771/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[59,
    214,
    236,
    19,
    234],⟨areaIndex (3,5,7),true,(68301/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,5,7),true,(68301/500000)⟩,
    ⟨areaIndex (3,4,7),true,(131771/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(62641/500000)⟩,
    ⟨areaIndex (6,8,9),true,(108277/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(32091/200000)⟩,
    ⟨areaIndex (1,4,6),true,(150221/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(93703/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(22583/200000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [55,
    235] ⟨areaIndex (2,6,8),true,(52561/500000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    256] ⟨areaIndex (1,2,3),true,(55177/500000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    43] ⟨areaIndex (1,7,8),true,(167893/1000000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    225] ⟨areaIndex (3,4,6),true,(37849/250000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    226] ⟨areaIndex (2,3,4),true,(74549/500000)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    223] ⟨areaIndex (3,5,6),true,(149579/1000000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    224] ⟨areaIndex (2,3,5),true,(77661/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[291,
    237,
    51,
    290,
    41,
    56,
    17],⟨areaIndex (3,6,9),true,(134029/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,6,9),true,(134029/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(77661/500000)⟩,
    ⟨areaIndex (3,5,6),true,(149579/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(74549/500000)⟩,
    ⟨areaIndex (3,4,6),true,(37849/250000)⟩,
    ⟨areaIndex (1,7,8),true,(167893/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(55177/500000)⟩,
    ⟨areaIndex (2,6,8),true,(52561/500000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[292,
    238,
    52,
    291,
    39,
    235,
    25],⟨areaIndex (6,7,8),true,(159691/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[287,
    1,
    276,
    290,
    297,
    7,
    39],⟨areaIndex (1,2,6),true,(31971/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[288,
    2,
    277,
    291,
    295,
    22,
    35],⟨areaIndex (1,6,7),true,(132819/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[287,
    64,
    280,
    56,
    46,
    32,
    226],⟨areaIndex (3,6,8),true,(4777/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,9,false⟩,[276,
    242,
    16,
    2,
    39,
    61,
    22],⟨areaIndex (3,6,9),true,(134037/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[277,
    243,
    17,
    3,
    39,
    26,
    19],⟨areaIndex (4,6,7),true,(17121/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[278,
    244,
    18,
    4,
    39,
    62,
    51],⟨areaIndex (6,7,9),true,(138663/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[274,
    9,
    19,
    273,
    23,
    236,
    226],⟨areaIndex (4,6,9),true,(10859/100000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (4,6,9),true,(10859/100000)⟩,
    ⟨areaIndex (6,7,9),true,(138663/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(17121/125000)⟩,
    ⟨areaIndex (3,6,9),true,(134037/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(4777/31250)⟩,
    ⟨areaIndex (1,6,7),true,(132819/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(31971/250000)⟩,
    ⟨areaIndex (6,7,8),true,(159691/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[267,
    222,
    40,
    24,
    14,
    11,
    252],⟨areaIndex (2,3,9),true,(28307/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[268,
    223,
    41,
    25,
    279,
    30,
    244],⟨areaIndex (2,7,9),true,(23983/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,3,7,true⟩,[269,
    224,
    42,
    26,
    30,
    19,
    233],⟨areaIndex (3,7,9),true,(106463/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[266,
    37,
    263,
    23,
    17,
    12,
    255],⟨areaIndex (2,3,6),true,(104839/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[267,
    221,
    44,
    62,
    48,
    238],⟨areaIndex (3,5,9),false,(160389/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[263,
    6,
    264,
    10,
    275,
    27,
    232],⟨areaIndex (4,5,6),true,(46543/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    25,
    265,
    266,
    309,
    55,
    36],⟨areaIndex (0,4,6),true,(35807/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    26,
    266,
    267,
    309,
    55,
    66],⟨areaIndex (0,5,6),true,(160383/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,5,6),true,(160383/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(35807/250000)⟩,
    ⟨areaIndex (4,5,6),true,(46543/500000)⟩,
    ⟨areaIndex (3,5,9),false,(160389/500000)⟩,
    ⟨areaIndex (2,3,6),true,(104839/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(106463/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(23983/250000)⟩,
    ⟨areaIndex (2,3,9),true,(28307/250000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[246,
    230,
    31,
    245,
    60,
    301,
    56],⟨areaIndex (0,5,9),true,(99999/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[247,
    231,
    32,
    246,
    53,
    279,
    273],⟨areaIndex (1,5,9),true,(15939/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[248,
    232,
    33,
    247,
    35,
    277],⟨areaIndex (1,8,9),false,(17143/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[249,
    233,
    34,
    248,
    20,
    260,
    49],⟨areaIndex (2,5,9),true,(4751/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[250,
    234,
    35,
    249,
    8,
    260,
    27],⟨areaIndex (2,6,9),true,(48637/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[251,
    235,
    36,
    250,
    23,
    7,
    47],⟨areaIndex (5,6,9),true,(148677/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[252,
    236,
    37,
    251,
    30,
    36,
    47],⟨areaIndex (5,7,9),true,(149379/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    312,
    25],⟨areaIndex (0,3,5),true,(201481/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,3,5),true,(201481/500000)⟩,
    ⟨areaIndex (5,7,9),true,(149379/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(148677/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(48637/500000)⟩,
    ⟨areaIndex (2,5,9),true,(4751/31250)⟩,
    ⟨areaIndex (1,8,9),false,(17143/31250)⟩,
    ⟨areaIndex (1,5,9),true,(15939/62500)⟩,
    ⟨areaIndex (0,5,9),true,(99999/500000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 44,[313,
    300,
    20],⟨areaIndex (0,3,8),true,(21179/62500)⟩⟩,
    .regular ⟨.polynomial 22,[314,
    300,
    20],⟨areaIndex (0,3,9),true,(320037/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[299,
    48,
    240],⟨areaIndex (0,4,8),true,(335371/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[300,
    10,
    236],⟨areaIndex (0,5,8),true,(192999/500000)⟩⟩,
    .regular ⟨.polynomial 47,[305,
    304,
    27],⟨areaIndex (0,7,8),true,(345691/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[27,
    280,
    8],⟨areaIndex (1,2,9),true,(159079/500000)⟩⟩,
    .regular ⟨.polynomial 24,[43,
    296,
    34],⟨areaIndex (1,3,4),true,(394617/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[43,
    297,
    33],⟨areaIndex (1,3,5),true,(201517/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (1,3,5),true,(201517/500000)⟩,
    ⟨areaIndex (1,3,4),true,(394617/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(159079/500000)⟩,
    ⟨areaIndex (0,7,8),true,(345691/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(192999/500000)⟩,
    ⟨areaIndex (0,4,8),true,(335371/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(320037/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(21179/62500)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 26,[298,
    283,
    27],⟨areaIndex (1,3,9),true,(320037/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[46,
    30,
    27],⟨areaIndex (1,4,7),true,(52501/125000)⟩⟩,
    .regular ⟨.polynomial 28,[31,
    285,
    27],⟨areaIndex (1,7,9),true,(182241/500000)⟩⟩,
    .regular ⟨.polynomial 29,[287,
    286,
    46],⟨areaIndex (1,8,9),true,(294277/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[55,
    275,
    250],⟨areaIndex (2,4,8),true,(153063/500000)⟩⟩,
    .regular ⟨.polynomial 31,[56,
    17,
    246],⟨areaIndex (2,5,8),true,(182579/500000)⟩⟩,
    .regular ⟨.polynomial 32,[53,
    267,
    252],⟨areaIndex (3,4,8),true,(59783/200000)⟩⟩,
    .regular ⟨.polynomial 33,[54,
    57,
    248],⟨areaIndex (3,5,8),true,(155493/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,5,8),true,(155493/500000)⟩,
    ⟨areaIndex (3,4,8),true,(59783/200000)⟩,
    ⟨areaIndex (2,5,8),true,(182579/500000)⟩,
    ⟨areaIndex (2,4,8),true,(153063/500000)⟩,
    ⟨areaIndex (1,8,9),true,(294277/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(182241/500000)⟩,
    ⟨areaIndex (1,4,7),true,(52501/125000)⟩,
    ⟨areaIndex (1,3,9),true,(320037/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 34,[254,
    32,
    51],⟨areaIndex (4,6,8),true,(309867/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[250,
    19,
    52],⟨areaIndex (5,6,8),true,(174977/500000)⟩⟩,
    .regular ⟨.polynomial 36,[251,
    19,
    52],⟨areaIndex (5,7,8),true,(367661/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[302,
    257,
    7],⟨areaIndex (1,4,9),false,(506087/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[299,
    253,
    8],⟨areaIndex (1,5,9),false,(612723/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[19,
    264,
    28,
    274,
    32],⟨areaIndex (0,4,9),true,(9423/62500)⟩⟩,
    .regular ⟨.polynomial 38,[316,
    55,
    12,
    291,
    311],⟨areaIndex (2,4,7),true,(51303/500000)⟩⟩,
    .regular ⟨.polynomial 5,[317,
    36,
    12,
    292,
    280],⟨areaIndex (1,3,7),true,(100641/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,3,7),true,(100641/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(51303/500000)⟩,
    ⟨areaIndex (0,4,9),true,(9423/62500)⟩,
    ⟨areaIndex (1,5,9),false,(612723/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(506087/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(367661/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(174977/500000)⟩,
    ⟨areaIndex (4,6,8),true,(309867/1000000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 6,[18,
    257,
    12,
    28,
    3],⟨areaIndex (2,8,9),true,(30327/250000)⟩⟩,
    .regular ⟨.polynomial 7,[16,
    268,
    31,
    278,
    5],⟨areaIndex (3,5,9),true,(52837/500000)⟩⟩,
    .regular ⟨.polynomial 9,[310,
    273,
    55,
    11,
    266],⟨areaIndex (1,3,8),true,(29423/200000)⟩⟩,
    .regular ⟨.polynomial 39,[20,
    265,
    311,
    280,
    281],⟨areaIndex (1,4,9),true,(9699/50000)⟩⟩,
    .regular ⟨.polynomial 48,[1,
    266,
    16,
    13,
    311],⟨areaIndex (3,8,9),true,(56889/500000)⟩⟩,
    .regular ⟨.polynomial 49,[315,
    268,
    19,
    272,
    9],⟨areaIndex (4,5,7),true,(94271/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[314,
    305,
    2,
    306,
    35],⟨areaIndex (1,4,6),true,(18793/125000)⟩⟩,
    .regular ⟨.polynomial 12,[311,
    306,
    37,
    307,
    36],⟨areaIndex (1,5,6),true,(40173/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (1,5,6),true,(40173/250000)⟩,
    ⟨areaIndex (1,4,6),true,(18793/125000)⟩,
    ⟨areaIndex (4,5,7),true,(94271/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(56889/500000)⟩,
    ⟨areaIndex (1,4,9),true,(9699/50000)⟩,
    ⟨areaIndex (1,3,8),true,(29423/200000)⟩,
    ⟨areaIndex (3,5,9),true,(52837/500000)⟩,
    ⟨areaIndex (2,8,9),true,(30327/250000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 13,[308,
    34,
    307,
    14,
    313],⟨areaIndex (6,8,9),true,(4353/40000)⟩⟩,
    .regular ⟨.polynomial 14,[22,
    266,
    21,
    34,
    12],⟨areaIndex (7,8,9),true,(15883/125000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    281,
    303,
    19,
    301],⟨areaIndex (3,4,7),true,(132659/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[60,
    282,
    304,
    19,
    302],⟨areaIndex (3,5,7),true,(34519/250000)⟩⟩,
    .support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [56,
    303] ⟨areaIndex (2,6,8),true,(26483/250000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    324] ⟨areaIndex (1,2,3),true,(55257/500000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    43] ⟨areaIndex (1,7,8),true,(169031/1000000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    293] ⟨areaIndex (3,4,6),true,(30389/200000)⟩]
def state33 : List Endpoint := [⟨areaIndex (3,4,6),true,(30389/200000)⟩,
    ⟨areaIndex (1,7,8),true,(169031/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(55257/500000)⟩,
    ⟨areaIndex (2,6,8),true,(26483/250000)⟩,
    ⟨areaIndex (3,5,7),true,(34519/250000)⟩,
    ⟨areaIndex (3,4,7),true,(132659/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(15883/125000)⟩,
    ⟨areaIndex (6,8,9),true,(4353/40000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    294] ⟨areaIndex (2,3,4),true,(150111/1000000)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    291] ⟨areaIndex (3,5,6),true,(150313/1000000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    292] ⟨areaIndex (2,3,5),true,(39211/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[359,
    305,
    51,
    358,
    41,
    58,
    17],⟨areaIndex (3,6,9),true,(4211/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[360,
    306,
    52,
    359,
    39,
    303,
    25],⟨areaIndex (6,7,8),true,(80219/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[355,
    1,
    344,
    358,
    365,
    7,
    39],⟨areaIndex (1,2,6),true,(127973/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[356,
    2,
    345,
    359,
    363,
    22,
    35],⟨areaIndex (1,6,7),true,(133227/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[355,
    65,
    348,
    56,
    46,
    32,
    294],⟨areaIndex (3,6,8),true,(153571/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,6,8),true,(153571/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(133227/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(127973/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(80219/500000)⟩,
    ⟨areaIndex (3,6,9),true,(4211/31250)⟩,
    ⟨areaIndex (2,3,5),true,(39211/250000)⟩,
    ⟨areaIndex (3,5,6),true,(150313/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(150111/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,9,false⟩,[344,
    310,
    16,
    2,
    39,
    63,
    22],⟨areaIndex (3,6,9),true,(33689/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[345,
    311,
    17,
    3,
    39,
    26,
    19],⟨areaIndex (4,6,7),true,(17221/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[346,
    312,
    18,
    4,
    39,
    64,
    51],⟨areaIndex (6,7,9),true,(139679/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[342,
    9,
    19,
    341,
    23,
    304,
    294],⟨areaIndex (4,6,9),true,(108701/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[335,
    290,
    40,
    24,
    14,
    11,
    320],⟨areaIndex (2,3,9),true,(22727/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[336,
    291,
    41,
    25,
    347,
    30,
    312],⟨areaIndex (2,7,9),true,(24041/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[333,
    36,
    330,
    22,
    16,
    11,
    322],⟨areaIndex (2,3,6),true,(52533/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[334,
    288,
    43,
    61,
    47,
    305],⟨areaIndex (3,5,9),false,(160051/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,5,9),false,(160051/500000)⟩,
    ⟨areaIndex (2,3,6),true,(52533/500000)⟩,
    ⟨areaIndex (2,7,9),true,(24041/250000)⟩,
    ⟨areaIndex (2,3,9),true,(22727/200000)⟩,
    ⟨areaIndex (4,6,9),true,(108701/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(139679/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(17221/125000)⟩,
    ⟨areaIndex (3,6,9),true,(33689/250000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[335,
    289,
    44,
    62,
    32,
    20,
    303],⟨areaIndex (3,7,9),true,(4279/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[331,
    6,
    332,
    10,
    343,
    27,
    300],⟨areaIndex (4,5,6),true,(18631/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    25,
    333,
    334,
    377,
    55,
    36],⟨areaIndex (0,4,6),true,(71941/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    26,
    334,
    335,
    377,
    55,
    66],⟨areaIndex (0,5,6),true,(160811/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[314,
    298,
    31,
    313,
    60,
    369,
    56],⟨areaIndex (0,5,9),true,(100277/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[315,
    299,
    32,
    314,
    53,
    347,
    341],⟨areaIndex (1,5,9),true,(255303/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[316,
    300,
    33,
    315,
    35,
    345],⟨areaIndex (1,8,9),false,(548409/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[317,
    301,
    34,
    316,
    20,
    328,
    49],⟨areaIndex (2,5,9),true,(30587/200000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (2,5,9),true,(30587/200000)⟩,
    ⟨areaIndex (1,8,9),false,(548409/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(255303/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(100277/500000)⟩,
    ⟨areaIndex (0,5,6),true,(160811/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(71941/500000)⟩,
    ⟨areaIndex (4,5,6),true,(18631/200000)⟩,
    ⟨areaIndex (3,7,9),true,(4279/40000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[318,
    302,
    35,
    317,
    9,
    328,
    27],⟨areaIndex (2,6,9),true,(97459/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[319,
    303,
    36,
    318,
    23,
    7,
    47],⟨areaIndex (5,6,9),true,(74579/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[320,
    304,
    37,
    319,
    30,
    36,
    47],⟨areaIndex (5,7,9),true,(150851/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    380,
    25],⟨areaIndex (0,3,5),true,(101031/250000)⟩⟩,
    .regular ⟨.polynomial 44,[381,
    368,
    20],⟨areaIndex (0,3,8),true,(339571/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[382,
    368,
    20],⟨areaIndex (0,3,9),true,(80189/250000)⟩⟩,
    .regular ⟨.polynomial 45,[367,
    48,
    308],⟨areaIndex (0,4,8),true,(5262/15625)⟩⟩,
    .regular ⟨.polynomial 46,[368,
    10,
    304],⟨areaIndex (0,5,8),true,(193277/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,5,8),true,(193277/500000)⟩,
    ⟨areaIndex (0,4,8),true,(5262/15625)⟩,
    ⟨areaIndex (0,3,9),true,(80189/250000)⟩,
    ⟨areaIndex (0,3,8),true,(339571/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(101031/250000)⟩,
    ⟨areaIndex (5,7,9),true,(150851/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(74579/500000)⟩,
    ⟨areaIndex (2,6,9),true,(97459/1000000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 47,[373,
    372,
    27],⟨areaIndex (0,7,8),true,(173219/500000)⟩⟩,
    .regular ⟨.polynomial 23,[27,
    348,
    8],⟨areaIndex (1,2,9),true,(9951/31250)⟩⟩,
    .regular ⟨.polynomial 24,[43,
    364,
    34],⟨areaIndex (1,3,4),true,(395289/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[43,
    365,
    33],⟨areaIndex (1,3,5),true,(80801/200000)⟩⟩,
    .regular ⟨.polynomial 26,[366,
    351,
    27],⟨areaIndex (1,3,9),true,(80189/250000)⟩⟩,
    .regular ⟨.polynomial 27,[46,
    30,
    27],⟨areaIndex (1,4,7),true,(421339/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[31,
    353,
    27],⟨areaIndex (1,7,9),true,(182953/500000)⟩⟩,
    .regular ⟨.polynomial 29,[355,
    354,
    46],⟨areaIndex (1,8,9),true,(11793/40000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (1,8,9),true,(11793/40000)⟩,
    ⟨areaIndex (1,7,9),true,(182953/500000)⟩,
    ⟨areaIndex (1,4,7),true,(421339/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(80189/250000)⟩,
    ⟨areaIndex (1,3,5),true,(80801/200000)⟩,
    ⟨areaIndex (1,3,4),true,(395289/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(9951/31250)⟩,
    ⟨areaIndex (0,7,8),true,(173219/500000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 30,[55,
    343,
    318],⟨areaIndex (2,4,8),true,(76827/250000)⟩⟩,
    .regular ⟨.polynomial 31,[56,
    17,
    314],⟨areaIndex (2,5,8),true,(367243/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[53,
    335,
    320],⟨areaIndex (3,4,8),true,(149889/500000)⟩⟩,
    .regular ⟨.polynomial 33,[54,
    57,
    316],⟨areaIndex (3,5,8),true,(78113/250000)⟩⟩,
    .regular ⟨.polynomial 34,[322,
    32,
    51],⟨areaIndex (4,6,8),true,(155263/500000)⟩⟩,
    .regular ⟨.polynomial 35,[318,
    19,
    52],⟨areaIndex (5,6,8),true,(350983/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[319,
    19,
    52],⟨areaIndex (5,7,8),true,(74183/200000)⟩⟩,
    .regular ⟨.polynomial 2,[370,
    325,
    7],⟨areaIndex (1,4,9),false,(505539/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (1,4,9),false,(505539/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(74183/200000)⟩,
    ⟨areaIndex (5,6,8),true,(350983/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(155263/500000)⟩,
    ⟨areaIndex (3,5,8),true,(78113/250000)⟩,
    ⟨areaIndex (3,4,8),true,(149889/500000)⟩,
    ⟨areaIndex (2,5,8),true,(367243/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(76827/250000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 3,[367,
    321,
    8],⟨areaIndex (1,5,9),false,(24487/40000)⟩⟩,
    .regular ⟨.polynomial 37,[19,
    332,
    28,
    342,
    33],⟨areaIndex (0,4,9),true,(151457/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[384,
    55,
    12,
    359,
    379],⟨areaIndex (2,4,7),true,(51509/500000)⟩⟩,
    .regular ⟨.polynomial 5,[385,
    34,
    12,
    360,
    348],⟨areaIndex (1,3,7),true,(20211/200000)⟩⟩,
    .regular ⟨.polynomial 6,[18,
    325,
    12,
    28,
    3],⟨areaIndex (2,8,9),true,(122029/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[16,
    336,
    31,
    346,
    5],⟨areaIndex (3,5,9),true,(105973/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[378,
    341,
    55,
    11,
    334],⟨areaIndex (1,3,8),true,(147739/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[20,
    333,
    379,
    348,
    349],⟨areaIndex (1,4,9),true,(1941/10000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,4,9),true,(1941/10000)⟩,
    ⟨areaIndex (1,3,8),true,(147739/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(105973/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(122029/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(20211/200000)⟩,
    ⟨areaIndex (2,4,7),true,(51509/500000)⟩,
    ⟨areaIndex (0,4,9),true,(151457/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(24487/40000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 48,[1,
    334,
    16,
    13,
    379],⟨areaIndex (3,8,9),true,(114311/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[383,
    336,
    19,
    340,
    9],⟨areaIndex (4,5,7),true,(47309/500000)⟩⟩,
    .regular ⟨.polynomial 11,[382,
    373,
    2,
    374,
    35],⟨areaIndex (1,4,6),true,(15041/100000)⟩⟩,
    .regular ⟨.polynomial 12,[379,
    374,
    37,
    375,
    36],⟨areaIndex (1,5,6),true,(160789/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[376,
    34,
    375,
    14,
    381],⟨areaIndex (6,8,9),true,(54577/500000)⟩⟩,
    .regular ⟨.polynomial 14,[22,
    334,
    21,
    34,
    12],⟨areaIndex (7,8,9),true,(128237/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    349,
    371,
    19,
    369],⟨areaIndex (3,4,7),true,(66607/500000)⟩⟩,
    .regular ⟨.polynomial 16,[60,
    350,
    372,
    19,
    370],⟨areaIndex (3,5,7),true,(138961/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,5,7),true,(138961/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(66607/500000)⟩,
    ⟨areaIndex (7,8,9),true,(128237/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(54577/500000)⟩,
    ⟨areaIndex (1,5,6),true,(160789/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(15041/100000)⟩,
    ⟨areaIndex (4,5,7),true,(47309/500000)⟩,
    ⟨areaIndex (3,8,9),true,(114311/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [56,
    371] ⟨areaIndex (2,6,8),true,(53211/500000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    392] ⟨areaIndex (1,2,3),true,(110609/1000000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    43] ⟨areaIndex (1,7,8),true,(169751/1000000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    361] ⟨areaIndex (3,4,6),true,(38067/250000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    362] ⟨areaIndex (2,3,4),true,(15069/100000)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    359] ⟨areaIndex (3,5,6),true,(30151/200000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    360] ⟨areaIndex (2,3,5),true,(157739/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[427,
    373,
    51,
    426,
    41,
    58,
    17],⟨areaIndex (3,6,9),true,(135133/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,6,9),true,(135133/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(157739/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(30151/200000)⟩,
    ⟨areaIndex (2,3,4),true,(15069/100000)⟩,
    ⟨areaIndex (3,4,6),true,(38067/250000)⟩,
    ⟨areaIndex (1,7,8),true,(169751/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(110609/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(53211/500000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[428,
    374,
    52,
    427,
    39,
    371,
    25],⟨areaIndex (6,7,8),true,(160949/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[423,
    1,
    412,
    426,
    433,
    7,
    39],⟨areaIndex (1,2,6),true,(64013/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[424,
    2,
    413,
    427,
    431,
    22,
    35],⟨areaIndex (1,6,7),true,(133491/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[423,
    65,
    416,
    56,
    46,
    32,
    362],⟨areaIndex (3,6,8),true,(77/500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[412,
    378,
    16,
    2,
    38,
    25,
    18],⟨areaIndex (4,6,7),true,(8641/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[413,
    379,
    17,
    3,
    38,
    63,
    50],⟨areaIndex (6,7,9),true,(70143/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[409,
    8,
    18,
    408,
    22,
    371,
    361],⟨areaIndex (4,6,9),true,(54383/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[402,
    357,
    39,
    23,
    13,
    10,
    387],⟨areaIndex (2,3,9),true,(113871/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,3,9),true,(113871/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(54383/500000)⟩,
    ⟨areaIndex (6,7,9),true,(70143/500000)⟩,
    ⟨areaIndex (4,6,7),true,(8641/62500)⟩,
    ⟨areaIndex (3,6,8),true,(77/500)⟩,
    ⟨areaIndex (1,6,7),true,(133491/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(64013/500000)⟩,
    ⟨areaIndex (6,7,8),true,(160949/1000000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[403,
    358,
    40,
    24,
    414,
    29,
    379],⟨areaIndex (2,7,9),true,(48153/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[400,
    35,
    397,
    21,
    15,
    10,
    389],⟨areaIndex (2,3,6),true,(105201/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[401,
    355,
    42,
    60,
    46,
    372],⟨areaIndex (3,5,9),false,(79923/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[402,
    356,
    43,
    61,
    31,
    19,
    370],⟨areaIndex (3,7,9),true,(107299/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[398,
    6,
    399,
    9,
    410,
    26,
    367],⟨areaIndex (4,5,6),true,(46599/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[62,
    24,
    400,
    401,
    444,
    54,
    35],⟨areaIndex (0,4,6),true,(144251/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[63,
    25,
    401,
    402,
    444,
    54,
    65],⟨areaIndex (0,5,6),true,(8051/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[381,
    365,
    30,
    380,
    59,
    436,
    55],⟨areaIndex (0,5,9),true,(200861/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,5,9),true,(200861/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(8051/50000)⟩,
    ⟨areaIndex (0,4,6),true,(144251/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(46599/500000)⟩,
    ⟨areaIndex (3,7,9),true,(107299/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(79923/250000)⟩,
    ⟨areaIndex (2,3,6),true,(105201/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(48153/500000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[382,
    366,
    31,
    381,
    52,
    414,
    408],⟨areaIndex (1,5,9),true,(63869/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[383,
    367,
    32,
    382,
    34,
    412],⟨areaIndex (1,8,9),false,(274149/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[384,
    368,
    33,
    383,
    19,
    395,
    48],⟨areaIndex (2,5,9),true,(76733/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[385,
    369,
    34,
    384,
    9,
    395,
    26],⟨areaIndex (2,6,9),true,(9757/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[386,
    370,
    35,
    385,
    22,
    7,
    46],⟨areaIndex (5,6,9),true,(18681/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[387,
    371,
    36,
    386,
    29,
    35,
    46],⟨areaIndex (5,7,9),true,(151813/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    447,
    24],⟨areaIndex (0,3,5),true,(16191/40000)⟩⟩,
    .regular ⟨.polynomial 44,[448,
    435,
    19],⟨areaIndex (0,3,8),true,(17/50)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,3,8),true,(17/50)⟩,
    ⟨areaIndex (0,3,5),true,(16191/40000)⟩,
    ⟨areaIndex (5,7,9),true,(151813/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(18681/125000)⟩,
    ⟨areaIndex (2,6,9),true,(9757/100000)⟩,
    ⟨areaIndex (2,5,9),true,(76733/500000)⟩,
    ⟨areaIndex (1,8,9),false,(274149/500000)⟩,
    ⟨areaIndex (1,5,9),true,(63869/250000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 22,[449,
    435,
    24],⟨areaIndex (0,3,9),true,(321133/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[434,
    47,
    375],⟨areaIndex (0,4,8),true,(337457/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[435,
    10,
    371],⟨areaIndex (0,5,8),true,(386861/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[440,
    439,
    26],⟨areaIndex (0,7,8),true,(346949/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[26,
    415,
    8],⟨areaIndex (1,2,9),true,(79649/250000)⟩⟩,
    .regular ⟨.polynomial 24,[42,
    431,
    33],⟨areaIndex (1,3,4),true,(197839/500000)⟩⟩,
    .regular ⟨.polynomial 25,[42,
    432,
    32],⟨areaIndex (1,3,5),true,(6321/15625)⟩⟩,
    .regular ⟨.polynomial 26,[433,
    418,
    31],⟨areaIndex (1,3,9),true,(321133/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (1,3,9),true,(321133/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(6321/15625)⟩,
    ⟨areaIndex (1,3,4),true,(197839/500000)⟩,
    ⟨areaIndex (1,2,9),true,(79649/250000)⟩,
    ⟨areaIndex (0,7,8),true,(346949/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(386861/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(337457/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(321133/1000000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 27,[45,
    29,
    27],⟨areaIndex (1,4,7),true,(422157/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[30,
    420,
    27],⟨areaIndex (1,7,9),true,(366777/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[422,
    421,
    45],⟨areaIndex (1,8,9),true,(147577/500000)⟩⟩,
    .regular ⟨.polynomial 30,[54,
    410,
    385],⟨areaIndex (2,4,8),true,(308029/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[55,
    17,
    381],⟨areaIndex (2,5,8),true,(73699/200000)⟩⟩,
    .regular ⟨.polynomial 32,[52,
    402,
    387],⟨areaIndex (3,4,8),true,(300311/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[53,
    56,
    383],⟨areaIndex (3,5,8),true,(78321/250000)⟩⟩,
    .regular ⟨.polynomial 34,[389,
    32,
    50],⟨areaIndex (4,6,8),true,(7773/25000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (4,6,8),true,(7773/25000)⟩,
    ⟨areaIndex (3,5,8),true,(78321/250000)⟩,
    ⟨areaIndex (3,4,8),true,(300311/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(73699/200000)⟩,
    ⟨areaIndex (2,4,8),true,(308029/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(147577/500000)⟩,
    ⟨areaIndex (1,7,9),true,(366777/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(422157/1000000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 35,[385,
    19,
    51],⟨areaIndex (5,6,8),true,(175801/500000)⟩⟩,
    .regular ⟨.polynomial 36,[386,
    19,
    51],⟨areaIndex (5,7,8),true,(7461/20000)⟩⟩,
    .regular ⟨.polynomial 2,[437,
    392,
    7],⟨areaIndex (1,4,9),false,(50521/100000)⟩⟩,
    .regular ⟨.polynomial 3,[434,
    388,
    8],⟨areaIndex (1,5,9),false,(305923/500000)⟩⟩,
    .regular ⟨.polynomial 37,[19,
    399,
    28,
    409,
    33],⟨areaIndex (0,4,9),true,(3037/20000)⟩⟩,
    .regular ⟨.polynomial 38,[451,
    54,
    12,
    426,
    446],⟨areaIndex (2,4,7),true,(103273/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[452,
    34,
    12,
    427,
    415],⟨areaIndex (1,3,7),true,(10131/100000)⟩⟩,
    .regular ⟨.polynomial 7,[15,
    402,
    30,
    412,
    4],⟨areaIndex (3,5,9),true,(106143/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,5,9),true,(106143/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(10131/100000)⟩,
    ⟨areaIndex (2,4,7),true,(103273/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(3037/20000)⟩,
    ⟨areaIndex (1,5,9),false,(305923/500000)⟩,
    ⟨areaIndex (1,4,9),false,(50521/100000)⟩,
    ⟨areaIndex (5,7,8),true,(7461/20000)⟩,
    ⟨areaIndex (5,6,8),true,(175801/500000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 9,[444,
    407,
    53,
    10,
    400],⟨areaIndex (1,3,8),true,(37033/250000)⟩⟩,
    .regular ⟨.polynomial 39,[19,
    399,
    445,
    414,
    415],⟨areaIndex (1,4,9),true,(194169/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[1,
    400,
    15,
    12,
    445],⟨areaIndex (3,8,9),true,(57319/500000)⟩⟩,
    .regular ⟨.polynomial 49,[449,
    402,
    18,
    406,
    8],⟨areaIndex (4,5,7),true,(94831/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[448,
    439,
    2,
    440,
    34],⟨areaIndex (1,4,6),true,(37613/250000)⟩⟩,
    .regular ⟨.polynomial 12,[445,
    440,
    36,
    441,
    35],⟨areaIndex (1,5,6),true,(160851/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[442,
    33,
    441,
    13,
    447],⟨areaIndex (6,8,9),true,(109353/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[21,
    400,
    20,
    33,
    11],⟨areaIndex (7,8,9),true,(16123/125000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (7,8,9),true,(16123/125000)⟩,
    ⟨areaIndex (6,8,9),true,(109353/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(160851/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(37613/250000)⟩,
    ⟨areaIndex (4,5,7),true,(94831/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(57319/500000)⟩,
    ⟨areaIndex (1,4,9),true,(194169/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(37033/250000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 15,[59,
    415,
    437,
    18,
    435],⟨areaIndex (3,4,7),true,(16693/125000)⟩⟩,
    .regular ⟨.polynomial 16,[58,
    416,
    438,
    18,
    436],⟨areaIndex (3,5,7),true,(8717/62500)⟩⟩,
    .support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [54,
    437] ⟨areaIndex (2,6,8),true,(106719/1000000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [30,
    458] ⟨areaIndex (1,2,3),true,(55333/500000)⟩,
    .support 50 ⟨areaIndex (1,2,9),areaIndex (1,8,9),areaIndex (1,2,8),(1023/1000)⟩ [31,
    42] ⟨areaIndex (1,2,8),true,(147837/1000000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    43] ⟨areaIndex (1,7,8),true,(34039/200000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    428] ⟨areaIndex (3,4,6),true,(152461/1000000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    429] ⟨areaIndex (2,3,4),true,(37761/250000)⟩]
def state50 : List Endpoint := [⟨areaIndex (2,3,4),true,(37761/250000)⟩,
    ⟨areaIndex (3,4,6),true,(152461/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(34039/200000)⟩,
    ⟨areaIndex (1,2,8),true,(147837/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(55333/500000)⟩,
    ⟨areaIndex (2,6,8),true,(106719/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(8717/62500)⟩,
    ⟨areaIndex (3,4,7),true,(16693/125000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    426] ⟨areaIndex (3,5,6),true,(151021/1000000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    427] ⟨areaIndex (2,3,5),true,(158277/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[494,
    440,
    51,
    493,
    41,
    58,
    18],⟨areaIndex (3,6,9),true,(135347/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[495,
    441,
    52,
    494,
    39,
    438,
    25],⟨areaIndex (6,7,8),true,(20161/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[490,
    1,
    479,
    493,
    500,
    8,
    39],⟨areaIndex (1,2,6),true,(64029/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[491,
    2,
    480,
    494,
    498,
    22,
    35],⟨areaIndex (1,6,7),true,(66827/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[490,
    65,
    483,
    56,
    46,
    32,
    429],⟨areaIndex (3,6,8),true,(154263/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[479,
    445,
    17,
    2,
    38,
    25,
    19],⟨areaIndex (4,6,7),true,(34639/250000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (4,6,7),true,(34639/250000)⟩,
    ⟨areaIndex (3,6,8),true,(154263/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(66827/500000)⟩,
    ⟨areaIndex (1,2,6),true,(64029/500000)⟩,
    ⟨areaIndex (6,7,8),true,(20161/125000)⟩,
    ⟨areaIndex (3,6,9),true,(135347/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(158277/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(151021/1000000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[480,
    446,
    18,
    3,
    38,
    63,
    50],⟨areaIndex (6,7,9),true,(35167/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[476,
    8,
    19,
    475,
    23,
    438,
    428],⟨areaIndex (4,6,9),true,(27201/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[469,
    424,
    39,
    24,
    14,
    10,
    454],⟨areaIndex (2,3,9),true,(22803/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[470,
    425,
    40,
    25,
    481,
    29,
    446],⟨areaIndex (2,7,9),true,(48197/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[467,
    35,
    464,
    22,
    16,
    10,
    456],⟨areaIndex (2,3,6),true,(52641/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,8,false⟩,[468,
    422,
    42,
    60,
    16,
    40],⟨areaIndex (2,8,9),true,(122511/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[469,
    423,
    43,
    61,
    47,
    440],⟨areaIndex (3,5,9),false,(319449/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[470,
    424,
    44,
    62,
    32,
    21,
    438],⟨areaIndex (3,7,9),true,(107489/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (3,7,9),true,(107489/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(319449/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(122511/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(52641/500000)⟩,
    ⟨areaIndex (2,7,9),true,(48197/500000)⟩,
    ⟨areaIndex (2,3,9),true,(22803/200000)⟩,
    ⟨areaIndex (4,6,9),true,(27201/250000)⟩,
    ⟨areaIndex (6,7,9),true,(35167/250000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[466,
    7,
    467,
    10,
    478,
    28,
    435],⟨areaIndex (4,5,6),true,(11653/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    26,
    468,
    469,
    512,
    55,
    36],⟨areaIndex (0,4,6),true,(28889/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    27,
    469,
    470,
    512,
    55,
    66],⟨areaIndex (0,5,6),true,(80569/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[449,
    433,
    32,
    448,
    60,
    504,
    56],⟨areaIndex (0,5,9),true,(25129/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[450,
    434,
    33,
    449,
    53,
    482,
    476],⟨areaIndex (1,5,9),true,(63893/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[451,
    435,
    34,
    450,
    36,
    480],⟨areaIndex (1,8,9),false,(137057/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[452,
    436,
    35,
    451,
    20,
    463,
    49],⟨areaIndex (2,5,9),true,(76893/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[453,
    437,
    36,
    452,
    10,
    463,
    28],⟨areaIndex (2,6,9),true,(48819/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,6,9),true,(48819/500000)⟩,
    ⟨areaIndex (2,5,9),true,(76893/500000)⟩,
    ⟨areaIndex (1,8,9),false,(137057/250000)⟩,
    ⟨areaIndex (1,5,9),true,(63893/250000)⟩,
    ⟨areaIndex (0,5,9),true,(25129/125000)⟩,
    ⟨areaIndex (0,5,6),true,(80569/500000)⟩,
    ⟨areaIndex (0,4,6),true,(28889/200000)⟩,
    ⟨areaIndex (4,5,6),true,(11653/125000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[454,
    438,
    37,
    453,
    23,
    7,
    47],⟨areaIndex (5,6,9),true,(74811/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[455,
    439,
    38,
    454,
    31,
    37,
    47],⟨areaIndex (5,7,9),true,(76211/500000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    515,
    25],⟨areaIndex (0,3,5),true,(405159/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[516,
    503,
    20],⟨areaIndex (0,3,8),true,(340263/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[517,
    503,
    25],⟨areaIndex (0,3,9),true,(321347/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[502,
    48,
    443],⟨areaIndex (0,4,8),true,(6757/20000)⟩⟩,
    .regular ⟨.polynomial 46,[503,
    10,
    439],⟨areaIndex (0,5,8),true,(48379/125000)⟩⟩,
    .regular ⟨.polynomial 47,[508,
    507,
    27],⟨areaIndex (0,7,8),true,(43411/125000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,7,8),true,(43411/125000)⟩,
    ⟨areaIndex (0,5,8),true,(48379/125000)⟩,
    ⟨areaIndex (0,4,8),true,(6757/20000)⟩,
    ⟨areaIndex (0,3,9),true,(321347/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(340263/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(405159/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(76211/500000)⟩,
    ⟨areaIndex (5,6,9),true,(74811/500000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.polynomial 23,[27,
    483,
    8],⟨areaIndex (1,2,9),true,(39837/125000)⟩⟩,
    .regular ⟨.polynomial 24,[44,
    499,
    34],⟨areaIndex (1,3,4),true,(395913/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[44,
    500,
    33],⟨areaIndex (1,3,5),true,(50609/125000)⟩⟩,
    .regular ⟨.polynomial 26,[501,
    486,
    32],⟨areaIndex (1,3,9),true,(321347/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[47,
    30,
    28],⟨areaIndex (1,4,7),true,(211331/500000)⟩⟩,
    .regular ⟨.polynomial 28,[31,
    488,
    28],⟨areaIndex (1,7,9),true,(183661/500000)⟩⟩,
    .regular ⟨.polynomial 29,[490,
    489,
    47],⟨areaIndex (1,8,9),true,(295353/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[25,
    478,
    453],⟨areaIndex (2,4,8),true,(308511/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,4,8),true,(308511/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(295353/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(183661/500000)⟩,
    ⟨areaIndex (1,4,7),true,(211331/500000)⟩,
    ⟨areaIndex (1,3,9),true,(321347/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(50609/125000)⟩,
    ⟨areaIndex (1,3,4),true,(395913/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(39837/125000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.polynomial 31,[26,
    17,
    449],⟨areaIndex (2,5,8),true,(369297/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[54,
    470,
    455],⟨areaIndex (3,4,8),true,(150319/500000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    58,
    451],⟨areaIndex (3,5,8),true,(313781/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[457,
    33,
    52],⟨areaIndex (4,6,8),true,(311157/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[453,
    19,
    53],⟨areaIndex (5,6,8),true,(14079/40000)⟩⟩,
    .regular ⟨.polynomial 36,[454,
    19,
    53],⟨areaIndex (5,7,8),true,(187203/500000)⟩⟩,
    .regular ⟨.polynomial 2,[505,
    460,
    7],⟨areaIndex (1,4,9),false,(505011/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[502,
    456,
    8],⟨areaIndex (1,5,9),false,(611647/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (1,5,9),false,(611647/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(505011/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(187203/500000)⟩,
    ⟨areaIndex (5,6,8),true,(14079/40000)⟩,
    ⟨areaIndex (4,6,8),true,(311157/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(313781/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(150319/500000)⟩,
    ⟨areaIndex (2,5,8),true,(369297/1000000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 37,[19,
    467,
    28,
    477,
    33],⟨areaIndex (0,4,9),true,(76039/500000)⟩⟩,
    .regular ⟨.polynomial 38,[519,
    56,
    12,
    494,
    514],⟨areaIndex (2,4,7),true,(103429/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[520,
    34,
    12,
    495,
    483],⟨areaIndex (1,3,7),true,(101467/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[15,
    470,
    30,
    480,
    4],⟨areaIndex (3,5,9),true,(53121/500000)⟩⟩,
    .regular ⟨.polynomial 9,[512,
    475,
    54,
    10,
    468],⟨areaIndex (1,3,8),true,(1187/8000)⟩⟩,
    .regular ⟨.polynomial 39,[19,
    467,
    513,
    482,
    483],⟨areaIndex (1,4,9),true,(194211/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[1,
    468,
    15,
    12,
    513],⟨areaIndex (3,8,9),true,(114839/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[517,
    470,
    18,
    474,
    8],⟨areaIndex (4,5,7),true,(94961/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (4,5,7),true,(94961/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(114839/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(194211/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(1187/8000)⟩,
    ⟨areaIndex (3,5,9),true,(53121/500000)⟩,
    ⟨areaIndex (1,3,7),true,(101467/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(103429/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(76039/500000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 11,[516,
    507,
    2,
    508,
    34],⟨areaIndex (1,4,6),true,(75239/500000)⟩⟩,
    .regular ⟨.polynomial 12,[513,
    508,
    36,
    509,
    35],⟨areaIndex (1,5,6),true,(160887/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[510,
    33,
    509,
    13,
    515],⟨areaIndex (6,8,9),true,(3421/31250)⟩⟩,
    .regular ⟨.polynomial 14,[21,
    468,
    20,
    33,
    11],⟨areaIndex (7,8,9),true,(32363/250000)⟩⟩,
    .regular ⟨.polynomial 15,[60,
    483,
    505,
    18,
    503],⟨areaIndex (3,4,7),true,(26749/200000)⟩⟩,
    .regular ⟨.polynomial 16,[59,
    484,
    506,
    18,
    504],⟨areaIndex (3,5,7),true,(139779/1000000)⟩⟩,
    .support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [55,
    505] ⟨areaIndex (2,6,8),true,(106901/1000000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [30,
    526] ⟨areaIndex (1,2,3),true,(110701/1000000)⟩]
def state58 : List Endpoint := [⟨areaIndex (1,2,3),true,(110701/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(106901/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(139779/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(26749/200000)⟩,
    ⟨areaIndex (7,8,9),true,(32363/250000)⟩,
    ⟨areaIndex (6,8,9),true,(3421/31250)⟩,
    ⟨areaIndex (1,5,6),true,(160887/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(75239/500000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.support 50 ⟨areaIndex (1,2,9),areaIndex (1,8,9),areaIndex (1,2,8),(1023/1000)⟩ [31,
    42] ⟨areaIndex (1,2,8),true,(73953/500000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    43] ⟨areaIndex (1,7,8),true,(170473/1000000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    496] ⟨areaIndex (3,4,6),true,(76289/500000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    497] ⟨areaIndex (2,3,4),true,(1891/12500)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    494] ⟨areaIndex (3,5,6),true,(151181/1000000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    495] ⟨areaIndex (2,3,5),true,(158621/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[562,
    508,
    51,
    561,
    41,
    59,
    18],⟨areaIndex (3,6,9),true,(8467/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[563,
    509,
    52,
    562,
    39,
    506,
    25],⟨areaIndex (6,7,8),true,(32301/200000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (6,7,8),true,(32301/200000)⟩,
    ⟨areaIndex (3,6,9),true,(8467/62500)⟩,
    ⟨areaIndex (2,3,5),true,(158621/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(151181/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(1891/12500)⟩,
    ⟨areaIndex (3,4,6),true,(76289/500000)⟩,
    ⟨areaIndex (1,7,8),true,(170473/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(73953/500000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[558,
    1,
    547,
    561,
    568,
    8,
    39],⟨areaIndex (1,2,6),true,(64039/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[559,
    2,
    548,
    562,
    566,
    22,
    35],⟨areaIndex (1,6,7),true,(26751/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[558,
    66,
    551,
    56,
    46,
    32,
    497],⟨areaIndex (3,6,8),true,(6177/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[547,
    513,
    17,
    2,
    38,
    25,
    19],⟨areaIndex (4,6,7),true,(138741/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[548,
    514,
    18,
    3,
    38,
    64,
    50],⟨areaIndex (6,7,9),true,(140907/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[544,
    8,
    19,
    543,
    23,
    506,
    496],⟨areaIndex (4,6,9),true,(27207/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[537,
    492,
    39,
    24,
    14,
    10,
    522],⟨areaIndex (2,3,9),true,(11411/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[538,
    493,
    40,
    25,
    549,
    29,
    514],⟨areaIndex (2,7,9),true,(96447/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,7,9),true,(96447/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(11411/100000)⟩,
    ⟨areaIndex (4,6,9),true,(27207/250000)⟩,
    ⟨areaIndex (6,7,9),true,(140907/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(138741/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(6177/40000)⟩,
    ⟨areaIndex (1,6,7),true,(26751/200000)⟩,
    ⟨areaIndex (1,2,6),true,(64039/500000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[535,
    35,
    532,
    22,
    16,
    10,
    524],⟨areaIndex (2,3,6),true,(105333/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,8,false⟩,[536,
    490,
    42,
    60,
    16,
    40],⟨areaIndex (2,8,9),true,(30707/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[537,
    491,
    43,
    61,
    47,
    508],⟨areaIndex (3,5,9),false,(319303/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[538,
    492,
    44,
    62,
    32,
    21,
    506],⟨areaIndex (3,7,9),true,(107603/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[534,
    7,
    535,
    10,
    546,
    28,
    503],⟨areaIndex (4,5,6),true,(2331/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    26,
    536,
    537,
    580,
    55,
    36],⟨areaIndex (0,4,6),true,(144557/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    27,
    537,
    538,
    580,
    55,
    66],⟨areaIndex (0,5,6),true,(32241/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[517,
    501,
    32,
    516,
    60,
    572,
    56],⟨areaIndex (0,5,9),true,(201131/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,5,9),true,(201131/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(32241/200000)⟩,
    ⟨areaIndex (0,4,6),true,(144557/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(2331/25000)⟩,
    ⟨areaIndex (3,7,9),true,(107603/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(319303/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(30707/250000)⟩,
    ⟨areaIndex (2,3,6),true,(105333/1000000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[518,
    502,
    33,
    517,
    53,
    550,
    544],⟨areaIndex (1,5,9),true,(255631/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[519,
    503,
    34,
    518,
    36,
    548],⟨areaIndex (1,8,9),false,(109637/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[520,
    504,
    35,
    519,
    20,
    531,
    49],⟨areaIndex (2,5,9),true,(15399/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[521,
    505,
    36,
    520,
    10,
    531,
    28],⟨areaIndex (2,6,9),true,(97679/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[522,
    506,
    37,
    521,
    23,
    7,
    47],⟨areaIndex (5,6,9),true,(4679/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[523,
    507,
    38,
    522,
    31,
    37,
    47],⟨areaIndex (5,7,9),true,(76401/500000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    583,
    25],⟨areaIndex (0,3,5),true,(202693/500000)⟩⟩,
    .regular ⟨.polynomial 44,[584,
    571,
    20],⟨areaIndex (0,3,8),true,(13617/40000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,3,8),true,(13617/40000)⟩,
    ⟨areaIndex (0,3,5),true,(202693/500000)⟩,
    ⟨areaIndex (5,7,9),true,(76401/500000)⟩,
    ⟨areaIndex (5,6,9),true,(4679/31250)⟩,
    ⟨areaIndex (2,6,9),true,(97679/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(15399/100000)⟩,
    ⟨areaIndex (1,8,9),false,(109637/200000)⟩,
    ⟨areaIndex (1,5,9),true,(255631/1000000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.polynomial 22,[585,
    571,
    25],⟨areaIndex (0,3,9),true,(5023/15625)⟩⟩,
    .regular ⟨.polynomial 45,[570,
    48,
    511],⟨areaIndex (0,4,8),true,(169039/500000)⟩⟩,
    .regular ⟨.polynomial 46,[571,
    10,
    507],⟨areaIndex (0,5,8),true,(387131/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[576,
    575,
    27],⟨areaIndex (0,7,8),true,(69501/200000)⟩⟩,
    .regular ⟨.polynomial 23,[27,
    551,
    8],⟨areaIndex (1,2,9),true,(318757/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[44,
    567,
    34],⟨areaIndex (1,3,4),true,(49507/125000)⟩⟩,
    .regular ⟨.polynomial 25,[44,
    568,
    33],⟨areaIndex (1,3,5),true,(101267/250000)⟩⟩,
    .regular ⟨.polynomial 26,[569,
    554,
    32],⟨areaIndex (1,3,9),true,(5023/15625)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (1,3,9),true,(5023/15625)⟩,
    ⟨areaIndex (1,3,5),true,(101267/250000)⟩,
    ⟨areaIndex (1,3,4),true,(49507/125000)⟩,
    ⟨areaIndex (1,2,9),true,(318757/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(69501/200000)⟩,
    ⟨areaIndex (0,5,8),true,(387131/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(169039/500000)⟩,
    ⟨areaIndex (0,3,9),true,(5023/15625)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.polynomial 27,[47,
    30,
    28],⟨areaIndex (1,4,7),true,(211487/500000)⟩⟩,
    .regular ⟨.polynomial 28,[31,
    556,
    28],⟨areaIndex (1,7,9),true,(183831/500000)⟩⟩,
    .regular ⟨.polynomial 29,[558,
    557,
    47],⟨areaIndex (1,8,9),true,(18467/62500)⟩⟩,
    .regular ⟨.polynomial 30,[25,
    546,
    521],⟨areaIndex (2,4,8),true,(77207/250000)⟩⟩,
    .regular ⟨.polynomial 31,[26,
    17,
    517],⟨areaIndex (2,5,8),true,(184909/500000)⟩⟩,
    .regular ⟨.polynomial 32,[54,
    538,
    523],⟨areaIndex (3,4,8),true,(300839/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    58,
    519],⟨areaIndex (3,5,8),true,(314081/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[525,
    33,
    52],⟨areaIndex (4,6,8),true,(3113/10000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (4,6,8),true,(3113/10000)⟩,
    ⟨areaIndex (3,5,8),true,(314081/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(300839/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(184909/500000)⟩,
    ⟨areaIndex (2,4,8),true,(77207/250000)⟩,
    ⟨areaIndex (1,8,9),true,(18467/62500)⟩,
    ⟨areaIndex (1,7,9),true,(183831/500000)⟩,
    ⟨areaIndex (1,4,7),true,(211487/500000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.polynomial 35,[521,
    19,
    53],⟨areaIndex (5,6,8),true,(1761/5000)⟩⟩,
    .regular ⟨.polynomial 36,[522,
    19,
    53],⟨areaIndex (5,7,8),true,(187627/500000)⟩⟩,
    .regular ⟨.polynomial 2,[573,
    528,
    7],⟨areaIndex (1,4,9),false,(126223/250000)⟩⟩,
    .regular ⟨.polynomial 3,[570,
    524,
    8],⟨areaIndex (1,5,9),false,(76441/125000)⟩⟩,
    .regular ⟨.polynomial 37,[19,
    535,
    28,
    545,
    33],⟨areaIndex (0,4,9),true,(152213/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[587,
    56,
    12,
    562,
    582],⟨areaIndex (2,4,7),true,(25881/250000)⟩⟩,
    .regular ⟨.polynomial 5,[588,
    34,
    12,
    563,
    551],⟨areaIndex (1,3,7),true,(25391/250000)⟩⟩,
    .regular ⟨.polynomial 7,[15,
    538,
    30,
    548,
    4],⟨areaIndex (3,5,9),true,(106301/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (3,5,9),true,(106301/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(25391/250000)⟩,
    ⟨areaIndex (2,4,7),true,(25881/250000)⟩,
    ⟨areaIndex (0,4,9),true,(152213/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(76441/125000)⟩,
    ⟨areaIndex (1,4,9),false,(126223/250000)⟩,
    ⟨areaIndex (5,7,8),true,(187627/500000)⟩,
    ⟨areaIndex (5,6,8),true,(1761/5000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.polynomial 9,[580,
    543,
    54,
    10,
    536],⟨areaIndex (1,3,8),true,(74263/500000)⟩⟩,
    .regular ⟨.polynomial 39,[19,
    535,
    581,
    550,
    551],⟨areaIndex (1,4,9),true,(48559/250000)⟩⟩,
    .regular ⟨.polynomial 48,[1,
    536,
    15,
    12,
    581],⟨areaIndex (3,8,9),true,(114961/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[585,
    538,
    18,
    542,
    8],⟨areaIndex (4,5,7),true,(95041/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[584,
    575,
    2,
    576,
    34],⟨areaIndex (1,4,6),true,(75247/500000)⟩⟩,
    .regular ⟨.polynomial 12,[581,
    576,
    36,
    577,
    35],⟨areaIndex (1,5,6),true,(16091/100000)⟩⟩,
    .regular ⟨.polynomial 13,[578,
    33,
    577,
    13,
    583],⟨areaIndex (6,8,9),true,(13693/125000)⟩⟩,
    .regular ⟨.polynomial 14,[21,
    536,
    20,
    33,
    11],⟨areaIndex (7,8,9),true,(64871/500000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (7,8,9),true,(64871/500000)⟩,
    ⟨areaIndex (6,8,9),true,(13693/125000)⟩,
    ⟨areaIndex (1,5,6),true,(16091/100000)⟩,
    ⟨areaIndex (1,4,6),true,(75247/500000)⟩,
    ⟨areaIndex (4,5,7),true,(95041/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(114961/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(48559/250000)⟩,
    ⟨areaIndex (1,3,8),true,(74263/500000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 15,[60,
    551,
    573,
    18,
    571],⟨areaIndex (3,4,7),true,(1071/8000)⟩⟩,
    .regular ⟨.polynomial 16,[59,
    552,
    574,
    18,
    572],⟨areaIndex (3,5,7),true,(139969/1000000)⟩⟩,
    .support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [55,
    573] ⟨areaIndex (2,6,8),true,(53507/500000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [30,
    594] ⟨areaIndex (1,2,3),true,(55361/500000)⟩,
    .support 50 ⟨areaIndex (1,2,9),areaIndex (1,8,9),areaIndex (1,2,8),(1023/1000)⟩ [31,
    42] ⟨areaIndex (1,2,8),true,(147947/1000000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    43] ⟨areaIndex (1,7,8),true,(85323/500000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    564] ⟨areaIndex (3,4,6),true,(19081/125000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    565] ⟨areaIndex (2,3,4),true,(37859/250000)⟩]
def state67 : List Endpoint := [⟨areaIndex (2,3,4),true,(37859/250000)⟩,
    ⟨areaIndex (3,4,6),true,(19081/125000)⟩,
    ⟨areaIndex (1,7,8),true,(85323/500000)⟩,
    ⟨areaIndex (1,2,8),true,(147947/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(55361/500000)⟩,
    ⟨areaIndex (2,6,8),true,(53507/500000)⟩,
    ⟨areaIndex (3,5,7),true,(139969/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(1071/8000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    562] ⟨areaIndex (3,5,6),true,(75639/500000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    563] ⟨areaIndex (2,3,5),true,(31769/200000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[630,
    576,
    51,
    629,
    41,
    59,
    18],⟨areaIndex (3,6,9),true,(33887/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[631,
    577,
    52,
    630,
    39,
    574,
    25],⟨areaIndex (6,7,8),true,(161641/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[626,
    1,
    615,
    629,
    636,
    8,
    39],⟨areaIndex (1,2,6),true,(12809/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[627,
    2,
    616,
    630,
    634,
    22,
    35],⟨areaIndex (1,6,7),true,(66909/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[626,
    66,
    619,
    56,
    46,
    32,
    565],⟨areaIndex (3,6,8),true,(38631/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[615,
    581,
    17,
    2,
    38,
    25,
    19],⟨areaIndex (4,6,7),true,(69427/500000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (4,6,7),true,(69427/500000)⟩,
    ⟨areaIndex (3,6,8),true,(38631/250000)⟩,
    ⟨areaIndex (1,6,7),true,(66909/500000)⟩,
    ⟨areaIndex (1,2,6),true,(12809/100000)⟩,
    ⟨areaIndex (6,7,8),true,(161641/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(33887/250000)⟩,
    ⟨areaIndex (2,3,5),true,(31769/200000)⟩,
    ⟨areaIndex (3,5,6),true,(75639/500000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[616,
    582,
    18,
    3,
    38,
    64,
    50],⟨areaIndex (6,7,9),true,(2204/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[612,
    8,
    19,
    611,
    23,
    574,
    564],⟨areaIndex (4,6,9),true,(54421/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[605,
    560,
    39,
    24,
    14,
    10,
    590],⟨areaIndex (2,3,9),true,(28543/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[606,
    561,
    40,
    25,
    617,
    29,
    582],⟨areaIndex (2,7,9),true,(603/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[603,
    35,
    600,
    22,
    16,
    10,
    592],⟨areaIndex (2,3,6),true,(21073/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,8,false⟩,[604,
    558,
    42,
    60,
    16,
    40],⟨areaIndex (2,8,9),true,(123029/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[605,
    559,
    43,
    61,
    47,
    576],⟨areaIndex (3,5,9),false,(63843/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[606,
    560,
    44,
    62,
    32,
    21,
    574],⟨areaIndex (3,7,9),true,(53837/500000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,7,9),true,(53837/500000)⟩,
    ⟨areaIndex (3,5,9),false,(63843/200000)⟩,
    ⟨areaIndex (2,8,9),true,(123029/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(21073/200000)⟩,
    ⟨areaIndex (2,7,9),true,(603/6250)⟩,
    ⟨areaIndex (2,3,9),true,(28543/250000)⟩,
    ⟨areaIndex (4,6,9),true,(54421/500000)⟩,
    ⟨areaIndex (6,7,9),true,(2204/15625)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[602,
    7,
    603,
    10,
    614,
    28,
    571],⟨areaIndex (4,5,6),true,(93249/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    26,
    604,
    605,
    648,
    55,
    36],⟨areaIndex (0,4,6),true,(144623/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    27,
    605,
    606,
    648,
    55,
    66],⟨areaIndex (0,5,6),true,(40311/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[585,
    569,
    32,
    584,
    60,
    640,
    56],⟨areaIndex (0,5,9),true,(201189/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[586,
    570,
    33,
    585,
    53,
    618,
    612],⟨areaIndex (1,5,9),true,(127833/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[587,
    571,
    34,
    586,
    36,
    616],⟨areaIndex (1,8,9),false,(274079/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[588,
    572,
    35,
    587,
    20,
    599,
    49],⟨areaIndex (2,5,9),true,(154123/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[589,
    573,
    36,
    588,
    10,
    599,
    28],⟨areaIndex (2,6,9),true,(19541/200000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (2,6,9),true,(19541/200000)⟩,
    ⟨areaIndex (2,5,9),true,(154123/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(274079/500000)⟩,
    ⟨areaIndex (1,5,9),true,(127833/500000)⟩,
    ⟨areaIndex (0,5,9),true,(201189/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(40311/250000)⟩,
    ⟨areaIndex (0,4,6),true,(144623/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(93249/1000000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[590,
    574,
    37,
    589,
    23,
    7,
    47],⟨areaIndex (5,6,9),true,(149791/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[591,
    575,
    38,
    590,
    31,
    37,
    47],⟨areaIndex (5,7,9),true,(153039/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    651,
    25],⟨areaIndex (0,3,5),true,(202761/500000)⟩⟩,
    .regular ⟨.polynomial 44,[652,
    639,
    20],⟨areaIndex (0,3,8),true,(85131/250000)⟩⟩,
    .regular ⟨.polynomial 22,[653,
    639,
    25],⟨areaIndex (0,3,9),true,(80387/250000)⟩⟩,
    .regular ⟨.polynomial 45,[638,
    48,
    579],⟨areaIndex (0,4,8),true,(338213/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[639,
    10,
    575],⟨areaIndex (0,5,8),true,(387189/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[644,
    643,
    27],⟨areaIndex (0,7,8),true,(347641/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (0,7,8),true,(347641/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(387189/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(338213/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(80387/250000)⟩,
    ⟨areaIndex (0,3,8),true,(85131/250000)⟩,
    ⟨areaIndex (0,3,5),true,(202761/500000)⟩,
    ⟨areaIndex (5,7,9),true,(153039/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(149791/1000000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.polynomial 23,[27,
    619,
    8],⟨areaIndex (1,2,9),true,(63759/200000)⟩⟩,
    .regular ⟨.polynomial 24,[44,
    635,
    34],⟨areaIndex (1,3,4),true,(198071/500000)⟩⟩,
    .regular ⟨.polynomial 25,[44,
    636,
    33],⟨areaIndex (1,3,5),true,(101297/250000)⟩⟩,
    .regular ⟨.polynomial 26,[637,
    622,
    32],⟨areaIndex (1,3,9),true,(80387/250000)⟩⟩,
    .regular ⟨.polynomial 27,[47,
    30,
    28],⟨areaIndex (1,4,7),true,(211583/500000)⟩⟩,
    .regular ⟨.polynomial 28,[31,
    624,
    28],⟨areaIndex (1,7,9),true,(183937/500000)⟩⟩,
    .regular ⟨.polynomial 29,[626,
    625,
    47],⟨areaIndex (1,8,9),true,(36943/125000)⟩⟩,
    .regular ⟨.polynomial 30,[25,
    614,
    589],⟨areaIndex (2,4,8),true,(309029/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (2,4,8),true,(309029/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(36943/125000)⟩,
    ⟨areaIndex (1,7,9),true,(183937/500000)⟩,
    ⟨areaIndex (1,4,7),true,(211583/500000)⟩,
    ⟨areaIndex (1,3,9),true,(80387/250000)⟩,
    ⟨areaIndex (1,3,5),true,(101297/250000)⟩,
    ⟨areaIndex (1,3,4),true,(198071/500000)⟩,
    ⟨areaIndex (1,2,9),true,(63759/200000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.regular ⟨.polynomial 31,[26,
    17,
    585],⟨areaIndex (2,5,8),true,(46269/125000)⟩⟩,
    .regular ⟨.polynomial 32,[54,
    606,
    591],⟨areaIndex (3,4,8),true,(300961/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    58,
    587],⟨areaIndex (3,5,8),true,(157131/500000)⟩⟩,
    .regular ⟨.polynomial 34,[593,
    33,
    52],⟨areaIndex (4,6,8),true,(155693/500000)⟩⟩,
    .regular ⟨.polynomial 35,[589,
    19,
    53],⟨areaIndex (5,6,8),true,(70467/200000)⟩⟩,
    .regular ⟨.polynomial 36,[590,
    19,
    53],⟨areaIndex (5,7,8),true,(375781/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[641,
    596,
    7],⟨areaIndex (1,4,9),false,(25241/50000)⟩⟩,
    .regular ⟨.polynomial 3,[638,
    592,
    8],⟨areaIndex (1,5,9),false,(9554/15625)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (1,5,9),false,(9554/15625)⟩,
    ⟨areaIndex (1,4,9),false,(25241/50000)⟩,
    ⟨areaIndex (5,7,8),true,(375781/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(70467/200000)⟩,
    ⟨areaIndex (4,6,8),true,(155693/500000)⟩,
    ⟨areaIndex (3,5,8),true,(157131/500000)⟩,
    ⟨areaIndex (3,4,8),true,(300961/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(46269/125000)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.polynomial 37,[19,
    603,
    28,
    613,
    33],⟨areaIndex (0,4,9),true,(76147/500000)⟩⟩,
    .regular ⟨.polynomial 38,[655,
    56,
    12,
    630,
    650],⟨areaIndex (2,4,7),true,(3237/31250)⟩⟩,
    .regular ⟨.polynomial 5,[656,
    34,
    12,
    631,
    619],⟨areaIndex (1,3,7),true,(813/8000)⟩⟩,
    .regular ⟨.polynomial 7,[15,
    606,
    30,
    616,
    4],⟨areaIndex (3,5,9),true,(3323/31250)⟩⟩,
    .regular ⟨.polynomial 9,[648,
    611,
    54,
    10,
    604],⟨areaIndex (1,3,8),true,(148619/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[19,
    603,
    649,
    618,
    619],⟨areaIndex (1,4,9),true,(48563/250000)⟩⟩,
    .regular ⟨.polynomial 48,[1,
    604,
    15,
    12,
    649],⟨areaIndex (3,8,9),true,(23007/200000)⟩⟩,
    .regular ⟨.polynomial 49,[653,
    606,
    18,
    610,
    8],⟨areaIndex (4,5,7),true,(9509/100000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (4,5,7),true,(9509/100000)⟩,
    ⟨areaIndex (3,8,9),true,(23007/200000)⟩,
    ⟨areaIndex (1,4,9),true,(48563/250000)⟩,
    ⟨areaIndex (1,3,8),true,(148619/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(3323/31250)⟩,
    ⟨areaIndex (1,3,7),true,(813/8000)⟩,
    ⟨areaIndex (2,4,7),true,(3237/31250)⟩,
    ⟨areaIndex (0,4,9),true,(76147/500000)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step := [.regular ⟨.polynomial 11,[652,
    643,
    2,
    644,
    34],⟨areaIndex (1,4,6),true,(18813/125000)⟩⟩,
    .regular ⟨.polynomial 12,[649,
    644,
    36,
    645,
    35],⟨areaIndex (1,5,6),true,(40231/250000)⟩⟩,
    .regular ⟨.polynomial 13,[646,
    33,
    645,
    13,
    651],⟨areaIndex (6,8,9),true,(109587/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[21,
    604,
    20,
    33,
    11],⟨areaIndex (7,8,9),true,(64961/500000)⟩⟩,
    .regular ⟨.polynomial 15,[60,
    619,
    641,
    18,
    639],⟨areaIndex (3,4,7),true,(133957/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[59,
    620,
    642,
    18,
    640],⟨areaIndex (3,5,7),true,(140089/1000000)⟩⟩,
    .support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [55,
    641] ⟨areaIndex (2,6,8),true,(53541/500000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [30,
    662] ⟨areaIndex (1,2,3),true,(6921/62500)⟩]
def state75 : List Endpoint := [⟨areaIndex (1,2,3),true,(6921/62500)⟩,
    ⟨areaIndex (2,6,8),true,(53541/500000)⟩,
    ⟨areaIndex (3,5,7),true,(140089/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(133957/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(64961/500000)⟩,
    ⟨areaIndex (6,8,9),true,(109587/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(40231/250000)⟩,
    ⟨areaIndex (1,4,6),true,(18813/125000)⟩] ++ state74
theorem checked75 : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step := [.support 50 ⟨areaIndex (1,2,9),areaIndex (1,8,9),areaIndex (1,2,8),(1023/1000)⟩ [31,
    42] ⟨areaIndex (1,2,8),true,(147973/1000000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    43] ⟨areaIndex (1,7,8),true,(85377/500000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    632] ⟨areaIndex (3,4,6),true,(15269/100000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    633] ⟨areaIndex (2,3,4),true,(75767/500000)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    630] ⟨areaIndex (3,5,6),true,(18917/125000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    631] ⟨areaIndex (2,3,5),true,(158989/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[698,
    644,
    51,
    697,
    41,
    59,
    18],⟨areaIndex (3,6,9),true,(67797/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[699,
    645,
    52,
    698,
    39,
    642,
    25],⟨areaIndex (6,7,8),true,(80863/500000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (6,7,8),true,(80863/500000)⟩,
    ⟨areaIndex (3,6,9),true,(67797/500000)⟩,
    ⟨areaIndex (2,3,5),true,(158989/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(18917/125000)⟩,
    ⟨areaIndex (2,3,4),true,(75767/500000)⟩,
    ⟨areaIndex (3,4,6),true,(15269/100000)⟩,
    ⟨areaIndex (1,7,8),true,(85377/500000)⟩,
    ⟨areaIndex (1,2,8),true,(147973/1000000)⟩] ++ state75
theorem checked76 : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[694,
    1,
    683,
    697,
    704,
    8,
    39],⟨areaIndex (1,2,6),true,(128097/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[695,
    2,
    684,
    698,
    702,
    22,
    35],⟨areaIndex (1,6,7),true,(133857/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[694,
    66,
    687,
    56,
    46,
    32,
    633],⟨areaIndex (3,6,8),true,(30917/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[683,
    649,
    17,
    2,
    38,
    25,
    19],⟨areaIndex (4,6,7),true,(34731/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[684,
    650,
    18,
    3,
    38,
    64,
    50],⟨areaIndex (6,7,9),true,(35287/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[680,
    8,
    19,
    679,
    23,
    642,
    632],⟨areaIndex (4,6,9),true,(2177/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[673,
    628,
    39,
    24,
    14,
    10,
    658],⟨areaIndex (2,3,9),true,(11421/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[674,
    629,
    40,
    25,
    685,
    29,
    650],⟨areaIndex (2,7,9),true,(96501/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (2,7,9),true,(96501/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(11421/100000)⟩,
    ⟨areaIndex (4,6,9),true,(2177/20000)⟩,
    ⟨areaIndex (6,7,9),true,(35287/250000)⟩,
    ⟨areaIndex (4,6,7),true,(34731/250000)⟩,
    ⟨areaIndex (3,6,8),true,(30917/200000)⟩,
    ⟨areaIndex (1,6,7),true,(133857/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128097/1000000)⟩] ++ state76
theorem checked77 : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[671,
    35,
    668,
    22,
    16,
    10,
    660],⟨areaIndex (2,3,6),true,(21077/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,8,false⟩,[672,
    626,
    42,
    60,
    16,
    40],⟨areaIndex (2,8,9),true,(123157/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[673,
    627,
    43,
    61,
    47,
    644],⟨areaIndex (3,5,9),false,(159581/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[674,
    628,
    44,
    62,
    32,
    21,
    642],⟨areaIndex (3,7,9),true,(53859/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[670,
    7,
    671,
    10,
    682,
    28,
    639],⟨areaIndex (4,5,6),true,(18651/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    26,
    672,
    673,
    716,
    55,
    36],⟨areaIndex (0,4,6),true,(72331/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    27,
    673,
    674,
    716,
    55,
    66],⟨areaIndex (0,5,6),true,(161267/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[653,
    637,
    32,
    652,
    60,
    708,
    56],⟨areaIndex (0,5,9),true,(201223/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (0,5,9),true,(201223/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(161267/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(72331/500000)⟩,
    ⟨areaIndex (4,5,6),true,(18651/200000)⟩,
    ⟨areaIndex (3,7,9),true,(53859/500000)⟩,
    ⟨areaIndex (3,5,9),false,(159581/500000)⟩,
    ⟨areaIndex (2,8,9),true,(123157/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(21077/200000)⟩] ++ state77
theorem checked78 : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[654,
    638,
    33,
    653,
    53,
    686,
    680],⟨areaIndex (1,5,9),true,(255687/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[655,
    639,
    34,
    654,
    36,
    684],⟨areaIndex (1,8,9),false,(548141/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[656,
    640,
    35,
    655,
    20,
    667,
    49],⟨areaIndex (2,5,9),true,(4819/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[657,
    641,
    36,
    656,
    10,
    667,
    28],⟨areaIndex (2,6,9),true,(97721/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[658,
    642,
    37,
    657,
    23,
    7,
    47],⟨areaIndex (5,6,9),true,(149829/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[659,
    643,
    38,
    658,
    31,
    37,
    47],⟨areaIndex (5,7,9),true,(30637/200000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    719,
    25],⟨areaIndex (0,3,5),true,(405603/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[720,
    707,
    20],⟨areaIndex (0,3,8),true,(68117/200000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (0,3,8),true,(68117/200000)⟩,
    ⟨areaIndex (0,3,5),true,(405603/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(30637/200000)⟩,
    ⟨areaIndex (5,6,9),true,(149829/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(97721/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(4819/31250)⟩,
    ⟨areaIndex (1,8,9),false,(548141/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(255687/1000000)⟩] ++ state78
theorem checked79 : replayFast facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step := [.regular ⟨.polynomial 22,[721,
    707,
    25],⟨areaIndex (0,3,9),true,(160797/500000)⟩⟩,
    .regular ⟨.polynomial 45,[706,
    48,
    647],⟨areaIndex (0,4,8),true,(169147/500000)⟩⟩,
    .regular ⟨.polynomial 46,[707,
    10,
    643],⟨areaIndex (0,5,8),true,(387223/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[712,
    711,
    27],⟨areaIndex (0,7,8),true,(173863/500000)⟩⟩,
    .regular ⟨.polynomial 23,[27,
    687,
    8],⟨areaIndex (1,2,9),true,(159409/500000)⟩⟩,
    .regular ⟨.polynomial 24,[44,
    703,
    34],⟨areaIndex (1,3,4),true,(198097/500000)⟩⟩,
    .regular ⟨.polynomial 25,[44,
    704,
    33],⟨areaIndex (1,3,5),true,(20263/50000)⟩⟩,
    .regular ⟨.polynomial 26,[705,
    690,
    32],⟨areaIndex (1,3,9),true,(160797/500000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (1,3,9),true,(160797/500000)⟩,
    ⟨areaIndex (1,3,5),true,(20263/50000)⟩,
    ⟨areaIndex (1,3,4),true,(198097/500000)⟩,
    ⟨areaIndex (1,2,9),true,(159409/500000)⟩,
    ⟨areaIndex (0,7,8),true,(173863/500000)⟩,
    ⟨areaIndex (0,5,8),true,(387223/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(169147/500000)⟩,
    ⟨areaIndex (0,3,9),true,(160797/500000)⟩] ++ state79
theorem checked80 : replayFast facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step := [.regular ⟨.polynomial 27,[47,
    30,
    28],⟨areaIndex (1,4,7),true,(84657/200000)⟩⟩,
    .regular ⟨.polynomial 28,[31,
    692,
    28],⟨areaIndex (1,7,9),true,(73601/200000)⟩⟩,
    .regular ⟨.polynomial 29,[694,
    693,
    47],⟨areaIndex (1,8,9),true,(295587/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[25,
    682,
    657],⟨areaIndex (2,4,8),true,(309157/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[26,
    17,
    653],⟨areaIndex (2,5,8),true,(74073/200000)⟩⟩,
    .regular ⟨.polynomial 32,[54,
    674,
    659],⟨areaIndex (3,4,8),true,(60207/200000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    58,
    655],⟨areaIndex (3,5,8),true,(314371/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[661,
    33,
    52],⟨areaIndex (4,6,8),true,(311437/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (4,6,8),true,(311437/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(314371/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(60207/200000)⟩,
    ⟨areaIndex (2,5,8),true,(74073/200000)⟩,
    ⟨areaIndex (2,4,8),true,(309157/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(295587/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(73601/200000)⟩,
    ⟨areaIndex (1,4,7),true,(84657/200000)⟩] ++ state80
theorem checked81 : replayFast facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step := [.regular ⟨.polynomial 35,[657,
    19,
    53],⟨areaIndex (5,6,8),true,(11013/31250)⟩⟩,
    .regular ⟨.polynomial 36,[658,
    19,
    53],⟨areaIndex (5,7,8),true,(376107/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[709,
    664,
    7],⟨areaIndex (1,4,9),false,(504777/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[706,
    660,
    8],⟨areaIndex (1,5,9),false,(611413/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[19,
    671,
    28,
    681,
    33],⟨areaIndex (0,4,9),true,(76171/500000)⟩⟩,
    .regular ⟨.polynomial 38,[723,
    56,
    12,
    698,
    718],⟨areaIndex (2,4,7),true,(103621/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[724,
    34,
    12,
    699,
    687],⟨areaIndex (1,3,7),true,(50831/500000)⟩⟩,
    .regular ⟨.polynomial 7,[15,
    674,
    30,
    684,
    4],⟨areaIndex (3,5,9),true,(53179/500000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (3,5,9),true,(53179/500000)⟩,
    ⟨areaIndex (1,3,7),true,(50831/500000)⟩,
    ⟨areaIndex (2,4,7),true,(103621/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(76171/500000)⟩,
    ⟨areaIndex (1,5,9),false,(611413/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(504777/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(376107/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(11013/31250)⟩] ++ state81
theorem checked82 : replayFast facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step := [.regular ⟨.polynomial 9,[716,
    679,
    54,
    10,
    672],⟨areaIndex (1,3,8),true,(148677/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[19,
    671,
    717,
    686,
    687],⟨areaIndex (1,4,9),true,(194261/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[1,
    672,
    15,
    12,
    717],⟨areaIndex (3,8,9),true,(2877/25000)⟩⟩,
    .regular ⟨.polynomial 49,[721,
    674,
    18,
    678,
    8],⟨areaIndex (4,5,7),true,(1189/12500)⟩⟩,
    .regular ⟨.polynomial 11,[720,
    711,
    2,
    712,
    34],⟨areaIndex (1,4,6),true,(150511/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[717,
    712,
    36,
    713,
    35],⟨areaIndex (1,5,6),true,(40233/250000)⟩⟩,
    .regular ⟨.polynomial 13,[714,
    33,
    713,
    13,
    719],⟨areaIndex (6,8,9),true,(109613/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[21,
    672,
    20,
    33,
    11],⟨areaIndex (7,8,9),true,(130033/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (7,8,9),true,(130033/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(109613/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(40233/250000)⟩,
    ⟨areaIndex (1,4,6),true,(150511/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(1189/12500)⟩,
    ⟨areaIndex (3,8,9),true,(2877/25000)⟩,
    ⟨areaIndex (1,4,9),true,(194261/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(148677/1000000)⟩] ++ state82
theorem checked83 : replayFast facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step := [.regular ⟨.polynomial 15,[60,
    687,
    709,
    18,
    707],⟨areaIndex (3,4,7),true,(16751/125000)⟩⟩,
    .regular ⟨.polynomial 16,[59,
    688,
    710,
    18,
    708],⟨areaIndex (3,5,7),true,(35041/250000)⟩⟩,
    .support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [55,
    709] ⟨areaIndex (2,6,8),true,(857/8000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [30,
    730] ⟨areaIndex (1,2,3),true,(13843/125000)⟩,
    .support 50 ⟨areaIndex (1,2,9),areaIndex (1,8,9),areaIndex (1,2,8),(1023/1000)⟩ [31,
    42] ⟨areaIndex (1,2,8),true,(147989/1000000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    43] ⟨areaIndex (1,7,8),true,(170821/1000000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    700] ⟨areaIndex (3,4,6),true,(30543/200000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    701] ⟨areaIndex (2,3,4),true,(151597/1000000)⟩]
def state84 : List Endpoint := [⟨areaIndex (2,3,4),true,(151597/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(30543/200000)⟩,
    ⟨areaIndex (1,7,8),true,(170821/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(147989/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(13843/125000)⟩,
    ⟨areaIndex (2,6,8),true,(857/8000)⟩,
    ⟨areaIndex (3,5,7),true,(35041/250000)⟩,
    ⟨areaIndex (3,4,7),true,(16751/125000)⟩] ++ state83
theorem checked84 : replayFast facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step := [.support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    698] ⟨areaIndex (3,5,6),true,(151371/1000000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    699] ⟨areaIndex (2,3,5),true,(3977/25000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[766,
    712,
    51,
    765,
    41,
    59,
    18],⟨areaIndex (3,6,9),true,(135623/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[767,
    713,
    52,
    766,
    39,
    710,
    25],⟨areaIndex (6,7,8),true,(80889/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[762,
    1,
    751,
    765,
    772,
    8,
    39],⟨areaIndex (1,2,6),true,(64051/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[763,
    2,
    752,
    766,
    770,
    22,
    35],⟨areaIndex (1,6,7),true,(133881/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[762,
    66,
    755,
    56,
    46,
    32,
    701],⟨areaIndex (3,6,8),true,(154623/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[751,
    717,
    17,
    2,
    38,
    25,
    19],⟨areaIndex (4,6,7),true,(138967/1000000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (4,6,7),true,(138967/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(154623/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(133881/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(64051/500000)⟩,
    ⟨areaIndex (6,7,8),true,(80889/500000)⟩,
    ⟨areaIndex (3,6,9),true,(135623/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(3977/25000)⟩,
    ⟨areaIndex (3,5,6),true,(151371/1000000)⟩] ++ state84
theorem checked85 : replayFast facts clauses state84 steps85 = some state85 := by decide +kernel

def steps86 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[752,
    718,
    18,
    3,
    38,
    64,
    50],⟨areaIndex (6,7,9),true,(28241/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[748,
    8,
    19,
    747,
    23,
    710,
    700],⟨areaIndex (4,6,9),true,(13607/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[741,
    696,
    39,
    24,
    14,
    10,
    726],⟨areaIndex (2,3,9),true,(22847/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[742,
    697,
    40,
    25,
    753,
    29,
    718],⟨areaIndex (2,7,9),true,(48257/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[739,
    35,
    736,
    22,
    16,
    10,
    728],⟨areaIndex (2,3,6),true,(52699/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,8,false⟩,[740,
    694,
    42,
    60,
    16,
    40],⟨areaIndex (2,8,9),true,(61619/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[741,
    695,
    43,
    61,
    47,
    712],⟨areaIndex (3,5,9),false,(31913/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[742,
    696,
    44,
    62,
    32,
    21,
    710],⟨areaIndex (3,7,9),true,(53873/500000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (3,7,9),true,(53873/500000)⟩,
    ⟨areaIndex (3,5,9),false,(31913/100000)⟩,
    ⟨areaIndex (2,8,9),true,(61619/500000)⟩,
    ⟨areaIndex (2,3,6),true,(52699/500000)⟩,
    ⟨areaIndex (2,7,9),true,(48257/500000)⟩,
    ⟨areaIndex (2,3,9),true,(22847/200000)⟩,
    ⟨areaIndex (4,6,9),true,(13607/125000)⟩,
    ⟨areaIndex (6,7,9),true,(28241/200000)⟩] ++ state85
theorem checked86 : replayFast facts clauses state85 steps86 = some state86 := by decide +kernel

def steps87 : List Step := [.regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[738,
    7,
    739,
    10,
    750,
    28,
    707],⟨areaIndex (4,5,6),true,(93259/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    26,
    740,
    741,
    784,
    55,
    36],⟨areaIndex (0,4,6),true,(28937/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    27,
    741,
    742,
    784,
    55,
    66],⟨areaIndex (0,5,6),true,(504/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[721,
    705,
    32,
    720,
    60,
    776,
    56],⟨areaIndex (0,5,9),true,(50311/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[722,
    706,
    33,
    721,
    53,
    754,
    748],⟨areaIndex (1,5,9),true,(2557/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[723,
    707,
    34,
    722,
    36,
    752],⟨areaIndex (1,8,9),false,(548131/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[724,
    708,
    35,
    723,
    20,
    735,
    49],⟨areaIndex (2,5,9),true,(154263/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[725,
    709,
    36,
    724,
    10,
    735,
    28],⟨areaIndex (2,6,9),true,(97731/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (2,6,9),true,(97731/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(154263/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(548131/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(2557/10000)⟩,
    ⟨areaIndex (0,5,9),true,(50311/250000)⟩,
    ⟨areaIndex (0,5,6),true,(504/3125)⟩,
    ⟨areaIndex (0,4,6),true,(28937/200000)⟩,
    ⟨areaIndex (4,5,6),true,(93259/1000000)⟩] ++ state86
theorem checked87 : replayFast facts clauses state86 steps87 = some state87 := by decide +kernel

def steps88 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[726,
    710,
    37,
    725,
    23,
    7,
    47],⟨areaIndex (5,6,9),true,(37463/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[727,
    711,
    38,
    726,
    31,
    37,
    47],⟨areaIndex (5,7,9),true,(38319/250000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    787,
    25],⟨areaIndex (0,3,5),true,(405651/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[788,
    775,
    20],⟨areaIndex (0,3,8),true,(340623/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[789,
    775,
    25],⟨areaIndex (0,3,9),true,(321623/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[774,
    48,
    715],⟨areaIndex (0,4,8),true,(169171/500000)⟩⟩,
    .regular ⟨.polynomial 46,[775,
    10,
    711],⟨areaIndex (0,5,8),true,(96811/250000)⟩⟩,
    .regular ⟨.polynomial 47,[780,
    779,
    27],⟨areaIndex (0,7,8),true,(173889/500000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (0,7,8),true,(173889/500000)⟩,
    ⟨areaIndex (0,5,8),true,(96811/250000)⟩,
    ⟨areaIndex (0,4,8),true,(169171/500000)⟩,
    ⟨areaIndex (0,3,9),true,(321623/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(340623/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(405651/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(38319/250000)⟩,
    ⟨areaIndex (5,6,9),true,(37463/250000)⟩] ++ state87
theorem checked88 : replayFast facts clauses state87 steps88 = some state88 := by decide +kernel

def steps89 : List Step := [.regular ⟨.polynomial 23,[27,
    755,
    8],⟨areaIndex (1,2,9),true,(318833/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[44,
    771,
    34],⟨areaIndex (1,3,4),true,(198113/500000)⟩⟩,
    .regular ⟨.polynomial 25,[44,
    772,
    33],⟨areaIndex (1,3,5),true,(405303/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[773,
    758,
    32],⟨areaIndex (1,3,9),true,(321623/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[47,
    30,
    28],⟨areaIndex (1,4,7),true,(423359/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[31,
    760,
    28],⟨areaIndex (1,7,9),true,(184043/500000)⟩⟩,
    .regular ⟨.polynomial 29,[762,
    761,
    47],⟨areaIndex (1,8,9),true,(295613/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[25,
    750,
    725],⟨areaIndex (2,4,8),true,(154619/500000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (2,4,8),true,(154619/500000)⟩,
    ⟨areaIndex (1,8,9),true,(295613/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(184043/500000)⟩,
    ⟨areaIndex (1,4,7),true,(423359/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(321623/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(405303/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(198113/500000)⟩,
    ⟨areaIndex (1,2,9),true,(318833/1000000)⟩] ++ state88
theorem checked89 : replayFast facts clauses state88 steps89 = some state89 := by decide +kernel

def steps90 : List Step := [.regular ⟨.polynomial 31,[26,
    17,
    721],⟨areaIndex (2,5,8),true,(370501/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[54,
    742,
    727],⟨areaIndex (3,4,8),true,(7527/25000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    58,
    723],⟨areaIndex (3,5,8),true,(157219/500000)⟩⟩,
    .regular ⟨.polynomial 34,[729,
    33,
    52],⟨areaIndex (4,6,8),true,(311469/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[725,
    19,
    53],⟨areaIndex (5,6,8),true,(70493/200000)⟩⟩,
    .regular ⟨.polynomial 36,[726,
    19,
    53],⟨areaIndex (5,7,8),true,(376309/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[777,
    732,
    7],⟨areaIndex (1,4,9),false,(504751/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[774,
    728,
    8],⟨areaIndex (1,5,9),false,(611387/1000000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (1,5,9),false,(611387/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(504751/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(376309/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(70493/200000)⟩,
    ⟨areaIndex (4,6,8),true,(311469/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(157219/500000)⟩,
    ⟨areaIndex (3,4,8),true,(7527/25000)⟩,
    ⟨areaIndex (2,5,8),true,(370501/1000000)⟩] ++ state89
theorem checked90 : replayFast facts clauses state89 steps90 = some state90 := by decide +kernel

def steps91 : List Step := [.regular ⟨.polynomial 37,[19,
    739,
    28,
    749,
    33],⟨areaIndex (0,4,9),true,(38093/250000)⟩⟩,
    .regular ⟨.polynomial 38,[791,
    56,
    12,
    766,
    786],⟨areaIndex (2,4,7),true,(20729/200000)⟩⟩,
    .regular ⟨.polynomial 5,[792,
    34,
    12,
    767,
    755],⟨areaIndex (1,3,7),true,(20337/200000)⟩⟩,
    .regular ⟨.polynomial 7,[15,
    742,
    30,
    752,
    4],⟨areaIndex (3,5,9),true,(106371/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[784,
    747,
    54,
    10,
    740],⟨areaIndex (1,3,8),true,(148713/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[19,
    739,
    785,
    754,
    755],⟨areaIndex (1,4,9),true,(194267/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[1,
    740,
    15,
    12,
    785],⟨areaIndex (3,8,9),true,(28777/250000)⟩⟩,
    .regular ⟨.polynomial 49,[789,
    742,
    18,
    746,
    8],⟨areaIndex (4,5,7),true,(47569/500000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (4,5,7),true,(47569/500000)⟩,
    ⟨areaIndex (3,8,9),true,(28777/250000)⟩,
    ⟨areaIndex (1,4,9),true,(194267/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(148713/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(106371/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(20337/200000)⟩,
    ⟨areaIndex (2,4,7),true,(20729/200000)⟩,
    ⟨areaIndex (0,4,9),true,(38093/250000)⟩] ++ state90
theorem checked91 : replayFast facts clauses state90 steps91 = some state91 := by decide +kernel

def steps92 : List Step := [.regular ⟨.polynomial 11,[788,
    779,
    2,
    780,
    34],⟨areaIndex (1,4,6),true,(75257/500000)⟩⟩,
    .regular ⟨.polynomial 12,[785,
    780,
    36,
    781,
    35],⟨areaIndex (1,5,6),true,(80469/500000)⟩⟩,
    .regular ⟨.polynomial 13,[782,
    33,
    781,
    13,
    787],⟨areaIndex (6,8,9),true,(109629/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[21,
    740,
    20,
    33,
    11],⟨areaIndex (7,8,9),true,(130101/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[60,
    755,
    777,
    18,
    775],⟨areaIndex (3,4,7),true,(3351/25000)⟩⟩,
    .regular ⟨.polynomial 16,[59,
    756,
    778,
    18,
    776],⟨areaIndex (3,5,7),true,(140211/1000000)⟩⟩,
    .support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [55,
    777] ⟨areaIndex (2,6,8),true,(107151/1000000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [30,
    798] ⟨areaIndex (1,2,3),true,(110749/1000000)⟩]
def state92 : List Endpoint := [⟨areaIndex (1,2,3),true,(110749/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(107151/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(140211/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(3351/25000)⟩,
    ⟨areaIndex (7,8,9),true,(130101/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(109629/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(80469/500000)⟩,
    ⟨areaIndex (1,4,6),true,(75257/500000)⟩] ++ state91
theorem checked92 : replayFast facts clauses state91 steps92 = some state92 := by decide +kernel

def steps93 : List Step := [.support 50 ⟨areaIndex (1,2,9),areaIndex (1,8,9),areaIndex (1,2,8),(1023/1000)⟩ [31,
    42] ⟨areaIndex (1,2,8),true,(147999/1000000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    43] ⟨areaIndex (1,7,8),true,(85431/500000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    768] ⟨areaIndex (3,4,6),true,(152731/1000000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    769] ⟨areaIndex (2,3,4),true,(151637/1000000)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    766] ⟨areaIndex (3,5,6),true,(4731/31250)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    767] ⟨areaIndex (2,3,5),true,(159139/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[834,
    780,
    51,
    833,
    41,
    59,
    18],⟨areaIndex (3,6,9),true,(135641/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[835,
    781,
    52,
    834,
    39,
    778,
    25],⟨areaIndex (6,7,8),true,(161811/1000000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (6,7,8),true,(161811/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(135641/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(159139/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(4731/31250)⟩,
    ⟨areaIndex (2,3,4),true,(151637/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(152731/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(85431/500000)⟩,
    ⟨areaIndex (1,2,8),true,(147999/1000000)⟩] ++ state92
theorem checked93 : replayFast facts clauses state92 steps93 = some state93 := by decide +kernel

def steps94 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[830,
    1,
    819,
    833,
    840,
    8,
    39],⟨areaIndex (1,2,6),true,(16013/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[831,
    2,
    820,
    834,
    838,
    22,
    35],⟨areaIndex (1,6,7),true,(16737/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[830,
    66,
    823,
    56,
    46,
    32,
    769],⟨areaIndex (3,6,8),true,(77323/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[819,
    785,
    17,
    2,
    38,
    25,
    19],⟨areaIndex (4,6,7),true,(138993/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[820,
    786,
    18,
    3,
    38,
    64,
    50],⟨areaIndex (6,7,9),true,(141241/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[816,
    8,
    19,
    815,
    23,
    778,
    768],⟨areaIndex (4,6,9),true,(108859/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[809,
    764,
    39,
    24,
    14,
    10,
    794],⟨areaIndex (2,3,9),true,(457/4000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[810,
    765,
    40,
    25,
    821,
    29,
    786],⟨areaIndex (2,7,9),true,(48261/500000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (2,7,9),true,(48261/500000)⟩,
    ⟨areaIndex (2,3,9),true,(457/4000)⟩,
    ⟨areaIndex (4,6,9),true,(108859/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(141241/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(138993/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(77323/500000)⟩,
    ⟨areaIndex (1,6,7),true,(16737/125000)⟩,
    ⟨areaIndex (1,2,6),true,(16013/125000)⟩] ++ state93
theorem checked94 : replayFast facts clauses state93 steps94 = some state94 := by decide +kernel

def steps95 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[807,
    35,
    804,
    22,
    16,
    10,
    796],⟨areaIndex (2,3,6),true,(52703/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,8,false⟩,[808,
    762,
    42,
    60,
    16,
    40],⟨areaIndex (2,8,9),true,(15411/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[809,
    763,
    43,
    61,
    47,
    780],⟨areaIndex (3,5,9),false,(319111/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[810,
    764,
    44,
    62,
    32,
    21,
    778],⟨areaIndex (3,7,9),true,(107763/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[806,
    7,
    807,
    10,
    818,
    28,
    775],⟨areaIndex (4,5,6),true,(93261/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    26,
    808,
    809,
    852,
    55,
    36],⟨areaIndex (0,4,6),true,(1447/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    27,
    809,
    810,
    852,
    55,
    66],⟨areaIndex (0,5,6),true,(161289/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[789,
    773,
    32,
    788,
    60,
    844,
    56],⟨areaIndex (0,5,9),true,(25157/125000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (0,5,9),true,(25157/125000)⟩,
    ⟨areaIndex (0,5,6),true,(161289/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(1447/10000)⟩,
    ⟨areaIndex (4,5,6),true,(93261/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(107763/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(319111/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(15411/125000)⟩,
    ⟨areaIndex (2,3,6),true,(52703/500000)⟩] ++ state94
theorem checked95 : replayFast facts clauses state94 steps95 = some state95 := by decide +kernel

def steps96 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[790,
    774,
    33,
    789,
    53,
    822,
    816],⟨areaIndex (1,5,9),true,(63927/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[791,
    775,
    34,
    790,
    36,
    820],⟨areaIndex (1,8,9),false,(137031/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[792,
    776,
    35,
    791,
    20,
    803,
    49],⟨areaIndex (2,5,9),true,(154297/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[793,
    777,
    36,
    792,
    10,
    803,
    28],⟨areaIndex (2,6,9),true,(97737/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[794,
    778,
    37,
    793,
    23,
    7,
    47],⟨areaIndex (5,6,9),true,(74933/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[795,
    779,
    38,
    794,
    31,
    37,
    47],⟨areaIndex (5,7,9),true,(38333/250000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    855,
    25],⟨areaIndex (0,3,5),true,(405681/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[856,
    843,
    20],⟨areaIndex (0,3,8),true,(170323/500000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (0,3,8),true,(170323/500000)⟩,
    ⟨areaIndex (0,3,5),true,(405681/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(38333/250000)⟩,
    ⟨areaIndex (5,6,9),true,(74933/500000)⟩,
    ⟨areaIndex (2,6,9),true,(97737/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(154297/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(137031/250000)⟩,
    ⟨areaIndex (1,5,9),true,(63927/250000)⟩] ++ state95
theorem checked96 : replayFast facts clauses state95 steps96 = some state96 := by decide +kernel

def steps97 : List Step := [.regular ⟨.polynomial 22,[857,
    843,
    25],⟨areaIndex (0,3,9),true,(321641/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[842,
    48,
    783],⟨areaIndex (0,4,8),true,(84593/250000)⟩⟩,
    .regular ⟨.polynomial 46,[843,
    10,
    779],⟨areaIndex (0,5,8),true,(48407/125000)⟩⟩,
    .regular ⟨.polynomial 47,[848,
    847,
    27],⟨areaIndex (0,7,8),true,(347811/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[27,
    823,
    8],⟨areaIndex (1,2,9),true,(318841/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[44,
    839,
    34],⟨areaIndex (1,3,4),true,(79249/200000)⟩⟩,
    .regular ⟨.polynomial 25,[44,
    840,
    33],⟨areaIndex (1,3,5),true,(40533/100000)⟩⟩,
    .regular ⟨.polynomial 26,[841,
    826,
    32],⟨areaIndex (1,3,9),true,(321641/1000000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (1,3,9),true,(321641/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(40533/100000)⟩,
    ⟨areaIndex (1,3,4),true,(79249/200000)⟩,
    ⟨areaIndex (1,2,9),true,(318841/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(347811/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(48407/125000)⟩,
    ⟨areaIndex (0,4,8),true,(84593/250000)⟩,
    ⟨areaIndex (0,3,9),true,(321641/1000000)⟩] ++ state96
theorem checked97 : replayFast facts clauses state96 steps97 = some state97 := by decide +kernel

def steps98 : List Step := [.regular ⟨.polynomial 27,[47,
    30,
    28],⟨areaIndex (1,4,7),true,(423403/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[31,
    828,
    28],⟨areaIndex (1,7,9),true,(368137/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[830,
    829,
    47],⟨areaIndex (1,8,9),true,(295629/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[25,
    818,
    793],⟨areaIndex (2,4,8),true,(38661/125000)⟩⟩,
    .regular ⟨.polynomial 31,[26,
    17,
    789],⟨areaIndex (2,5,8),true,(74117/200000)⟩⟩,
    .regular ⟨.polynomial 32,[54,
    810,
    795],⟨areaIndex (3,4,8),true,(75277/250000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    58,
    791],⟨areaIndex (3,5,8),true,(314479/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[797,
    33,
    52],⟨areaIndex (4,6,8),true,(4867/15625)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (4,6,8),true,(4867/15625)⟩,
    ⟨areaIndex (3,5,8),true,(314479/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(75277/250000)⟩,
    ⟨areaIndex (2,5,8),true,(74117/200000)⟩,
    ⟨areaIndex (2,4,8),true,(38661/125000)⟩,
    ⟨areaIndex (1,8,9),true,(295629/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(368137/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(423403/1000000)⟩] ++ state97
theorem checked98 : replayFast facts clauses state97 steps98 = some state98 := by decide +kernel

def steps99 : List Step := [.regular ⟨.polynomial 35,[793,
    19,
    53],⟨areaIndex (5,6,8),true,(70499/200000)⟩⟩,
    .regular ⟨.polynomial 36,[794,
    19,
    53],⟨areaIndex (5,7,8),true,(376433/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[845,
    800,
    7],⟨areaIndex (1,4,9),false,(100947/200000)⟩⟩,
    .regular ⟨.polynomial 3,[842,
    796,
    8],⟨areaIndex (1,5,9),false,(611371/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[19,
    807,
    28,
    817,
    33],⟨areaIndex (0,4,9),true,(15239/100000)⟩⟩,
    .regular ⟨.polynomial 38,[859,
    56,
    12,
    834,
    854],⟨areaIndex (2,4,7),true,(103659/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[860,
    34,
    12,
    835,
    823],⟨areaIndex (1,3,7),true,(1017/10000)⟩⟩,
    .regular ⟨.polynomial 7,[15,
    810,
    30,
    820,
    4],⟨areaIndex (3,5,9),true,(106379/1000000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (3,5,9),true,(106379/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(1017/10000)⟩,
    ⟨areaIndex (2,4,7),true,(103659/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(15239/100000)⟩,
    ⟨areaIndex (1,5,9),false,(611371/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(100947/200000)⟩,
    ⟨areaIndex (5,7,8),true,(376433/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(70499/200000)⟩] ++ state98
theorem checked99 : replayFast facts clauses state98 steps99 = some state99 := by decide +kernel

def steps100 : List Step := [.regular ⟨.polynomial 9,[852,
    815,
    54,
    10,
    808],⟨areaIndex (1,3,8),true,(29747/200000)⟩⟩,
    .regular ⟨.polynomial 39,[19,
    807,
    853,
    822,
    823],⟨areaIndex (1,4,9),true,(19427/100000)⟩⟩,
    .regular ⟨.polynomial 48,[1,
    808,
    15,
    12,
    853],⟨areaIndex (3,8,9),true,(921/8000)⟩⟩,
    .regular ⟨.polynomial 49,[857,
    810,
    18,
    814,
    8],⟨areaIndex (4,5,7),true,(95149/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[856,
    847,
    2,
    848,
    34],⟨areaIndex (1,4,6),true,(150517/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[853,
    848,
    36,
    849,
    35],⟨areaIndex (1,5,6),true,(160941/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[850,
    33,
    849,
    13,
    855],⟨areaIndex (6,8,9),true,(109639/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[21,
    808,
    20,
    33,
    11],⟨areaIndex (7,8,9),true,(130143/1000000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (7,8,9),true,(130143/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(109639/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(160941/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(150517/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(95149/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(921/8000)⟩,
    ⟨areaIndex (1,4,9),true,(19427/100000)⟩,
    ⟨areaIndex (1,3,8),true,(29747/200000)⟩] ++ state99
theorem checked100 : replayFast facts clauses state99 steps100 = some state100 := by decide +kernel

def steps101 : List Step := [.regular ⟨.polynomial 15,[60,
    823,
    845,
    18,
    843],⟨areaIndex (3,4,7),true,(6703/50000)⟩⟩,
    .regular ⟨.polynomial 16,[59,
    824,
    846,
    18,
    844],⟨areaIndex (3,5,7),true,(140241/1000000)⟩⟩,
    .support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [55,
    845] ⟨areaIndex (2,6,8),true,(107167/1000000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [30,
    866] ⟨areaIndex (1,2,3),true,(3461/31250)⟩,
    .support 50 ⟨areaIndex (1,2,9),areaIndex (1,8,9),areaIndex (1,2,8),(1023/1000)⟩ [31,
    42] ⟨areaIndex (1,2,8),true,(29601/200000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    43] ⟨areaIndex (1,7,8),true,(21361/125000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    836] ⟨areaIndex (3,4,6),true,(7637/50000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    837] ⟨areaIndex (2,3,4),true,(151661/1000000)⟩]
def state101 : List Endpoint := [⟨areaIndex (2,3,4),true,(151661/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(7637/50000)⟩,
    ⟨areaIndex (1,7,8),true,(21361/125000)⟩,
    ⟨areaIndex (1,2,8),true,(29601/200000)⟩,
    ⟨areaIndex (1,2,3),true,(3461/31250)⟩,
    ⟨areaIndex (2,6,8),true,(107167/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(140241/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(6703/50000)⟩] ++ state100
theorem checked101 : replayFast facts clauses state100 steps101 = some state101 := by decide +kernel

def steps102 : List Step := [.support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    834] ⟨areaIndex (3,5,6),true,(30281/200000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    835] ⟨areaIndex (2,3,5),true,(6367/40000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[902,
    848,
    51,
    901,
    41,
    59,
    18],⟨areaIndex (3,6,9),true,(33913/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[903,
    849,
    52,
    902,
    39,
    846,
    25],⟨areaIndex (6,7,8),true,(161831/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[898,
    1,
    887,
    901,
    908,
    8,
    39],⟨areaIndex (1,2,6),true,(64053/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[899,
    2,
    888,
    902,
    906,
    22,
    35],⟨areaIndex (1,6,7),true,(66953/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[898,
    66,
    891,
    56,
    46,
    32,
    837],⟨areaIndex (3,6,8),true,(7733/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[887,
    853,
    17,
    2,
    38,
    25,
    19],⟨areaIndex (4,6,7),true,(139009/1000000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (4,6,7),true,(139009/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(7733/50000)⟩,
    ⟨areaIndex (1,6,7),true,(66953/500000)⟩,
    ⟨areaIndex (1,2,6),true,(64053/500000)⟩,
    ⟨areaIndex (6,7,8),true,(161831/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(33913/250000)⟩,
    ⟨areaIndex (2,3,5),true,(6367/40000)⟩,
    ⟨areaIndex (3,5,6),true,(30281/200000)⟩] ++ state101
theorem checked102 : replayFast facts clauses state101 steps102 = some state102 := by decide +kernel

def steps103 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[888,
    854,
    18,
    3,
    38,
    64,
    50],⟨areaIndex (6,7,9),true,(141263/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[884,
    8,
    19,
    883,
    23,
    846,
    836],⟨areaIndex (4,6,9),true,(5443/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[877,
    832,
    39,
    24,
    14,
    10,
    862],⟨areaIndex (2,3,9),true,(114259/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[878,
    833,
    40,
    25,
    889,
    29,
    854],⟨areaIndex (2,7,9),true,(96527/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[875,
    35,
    872,
    22,
    16,
    10,
    864],⟨areaIndex (2,3,6),true,(105411/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,8,false⟩,[876,
    830,
    42,
    60,
    16,
    40],⟨areaIndex (2,8,9),true,(3083/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[877,
    831,
    43,
    61,
    47,
    848],⟨areaIndex (3,5,9),false,(319099/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[878,
    832,
    44,
    62,
    32,
    21,
    846],⟨areaIndex (3,7,9),true,(53887/500000)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (3,7,9),true,(53887/500000)⟩,
    ⟨areaIndex (3,5,9),false,(319099/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(3083/25000)⟩,
    ⟨areaIndex (2,3,6),true,(105411/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(96527/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(114259/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(5443/50000)⟩,
    ⟨areaIndex (6,7,9),true,(141263/1000000)⟩] ++ state102
theorem checked103 : replayFast facts clauses state102 steps103 = some state103 := by decide +kernel

def steps104 : List Step := [.regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[874,
    7,
    875,
    10,
    886,
    28,
    843],⟨areaIndex (4,5,6),true,(93263/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    26,
    876,
    877,
    920,
    55,
    36],⟨areaIndex (0,4,6),true,(36177/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    27,
    877,
    878,
    920,
    55,
    66],⟨areaIndex (0,5,6),true,(80647/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[857,
    841,
    32,
    856,
    60,
    912,
    56],⟨areaIndex (0,5,9),true,(12579/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[858,
    842,
    33,
    857,
    53,
    890,
    884],⟨areaIndex (1,5,9),true,(7991/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[859,
    843,
    34,
    858,
    36,
    888],⟨areaIndex (1,8,9),false,(13703/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[860,
    844,
    35,
    859,
    20,
    871,
    49],⟨areaIndex (2,5,9),true,(154319/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[861,
    845,
    36,
    860,
    10,
    871,
    28],⟨areaIndex (2,6,9),true,(4887/50000)⟩⟩]
def state104 : List Endpoint := [⟨areaIndex (2,6,9),true,(4887/50000)⟩,
    ⟨areaIndex (2,5,9),true,(154319/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(13703/25000)⟩,
    ⟨areaIndex (1,5,9),true,(7991/31250)⟩,
    ⟨areaIndex (0,5,9),true,(12579/62500)⟩,
    ⟨areaIndex (0,5,6),true,(80647/500000)⟩,
    ⟨areaIndex (0,4,6),true,(36177/250000)⟩,
    ⟨areaIndex (4,5,6),true,(93263/1000000)⟩] ++ state103
theorem checked104 : replayFast facts clauses state103 steps104 = some state104 := by decide +kernel

def steps105 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[862,
    846,
    37,
    861,
    23,
    7,
    47],⟨areaIndex (5,6,9),true,(1199/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[863,
    847,
    38,
    862,
    31,
    37,
    47],⟨areaIndex (5,7,9),true,(153367/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    923,
    25],⟨areaIndex (0,3,5),true,(405699/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[924,
    911,
    20],⟨areaIndex (0,3,8),true,(17033/50000)⟩⟩,
    .regular ⟨.polynomial 22,[925,
    911,
    25],⟨areaIndex (0,3,9),true,(80413/250000)⟩⟩,
    .regular ⟨.polynomial 45,[910,
    48,
    851],⟨areaIndex (0,4,8),true,(33839/100000)⟩⟩,
    .regular ⟨.polynomial 46,[911,
    10,
    847],⟨areaIndex (0,5,8),true,(6051/15625)⟩⟩,
    .regular ⟨.polynomial 47,[916,
    915,
    27],⟨areaIndex (0,7,8),true,(347831/1000000)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (0,7,8),true,(347831/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(6051/15625)⟩,
    ⟨areaIndex (0,4,8),true,(33839/100000)⟩,
    ⟨areaIndex (0,3,9),true,(80413/250000)⟩,
    ⟨areaIndex (0,3,8),true,(17033/50000)⟩,
    ⟨areaIndex (0,3,5),true,(405699/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(153367/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(1199/8000)⟩] ++ state104
theorem checked105 : replayFast facts clauses state104 steps105 = some state105 := by decide +kernel

def steps106 : List Step := [.regular ⟨.polynomial 23,[27,
    891,
    8],⟨areaIndex (1,2,9),true,(159423/500000)⟩⟩,
    .regular ⟨.polynomial 24,[44,
    907,
    34],⟨areaIndex (1,3,4),true,(396257/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[44,
    908,
    33],⟨areaIndex (1,3,5),true,(202673/500000)⟩⟩,
    .regular ⟨.polynomial 26,[909,
    894,
    32],⟨areaIndex (1,3,9),true,(80413/250000)⟩⟩,
    .regular ⟨.polynomial 27,[47,
    30,
    28],⟨areaIndex (1,4,7),true,(52929/125000)⟩⟩,
    .regular ⟨.polynomial 28,[31,
    896,
    28],⟨areaIndex (1,7,9),true,(368169/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[898,
    897,
    47],⟨areaIndex (1,8,9),true,(295639/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[25,
    886,
    861],⟨areaIndex (2,4,8),true,(7733/25000)⟩⟩]
def state106 : List Endpoint := [⟨areaIndex (2,4,8),true,(7733/25000)⟩,
    ⟨areaIndex (1,8,9),true,(295639/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(368169/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(52929/125000)⟩,
    ⟨areaIndex (1,3,9),true,(80413/250000)⟩,
    ⟨areaIndex (1,3,5),true,(202673/500000)⟩,
    ⟨areaIndex (1,3,4),true,(396257/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(159423/500000)⟩] ++ state105
theorem checked106 : replayFast facts clauses state105 steps106 = some state106 := by decide +kernel

def steps107 : List Step := [.regular ⟨.polynomial 31,[26,
    17,
    857],⟨areaIndex (2,5,8),true,(370639/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[54,
    878,
    863],⟨areaIndex (3,4,8),true,(2409/8000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    58,
    859],⟨areaIndex (3,5,8),true,(39313/125000)⟩⟩,
    .regular ⟨.polynomial 34,[865,
    33,
    52],⟨areaIndex (4,6,8),true,(311499/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[861,
    19,
    53],⟨areaIndex (5,6,8),true,(176257/500000)⟩⟩,
    .regular ⟨.polynomial 36,[862,
    19,
    53],⟨areaIndex (5,7,8),true,(37651/100000)⟩⟩,
    .regular ⟨.polynomial 2,[913,
    868,
    7],⟨areaIndex (1,4,9),false,(20189/40000)⟩⟩,
    .regular ⟨.polynomial 3,[910,
    864,
    8],⟨areaIndex (1,5,9),false,(611361/1000000)⟩⟩]
def state107 : List Endpoint := [⟨areaIndex (1,5,9),false,(611361/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(20189/40000)⟩,
    ⟨areaIndex (5,7,8),true,(37651/100000)⟩,
    ⟨areaIndex (5,6,8),true,(176257/500000)⟩,
    ⟨areaIndex (4,6,8),true,(311499/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(39313/125000)⟩,
    ⟨areaIndex (3,4,8),true,(2409/8000)⟩,
    ⟨areaIndex (2,5,8),true,(370639/1000000)⟩] ++ state106
theorem checked107 : replayFast facts clauses state106 steps107 = some state107 := by decide +kernel

def steps108 : List Step := [.regular ⟨.polynomial 37,[19,
    875,
    28,
    885,
    33],⟨areaIndex (0,4,9),true,(152401/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[927,
    56,
    12,
    902,
    922],⟨areaIndex (2,4,7),true,(25917/250000)⟩⟩,
    .regular ⟨.polynomial 5,[928,
    34,
    12,
    903,
    891],⟨areaIndex (1,3,7),true,(101709/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[15,
    878,
    30,
    888,
    4],⟨areaIndex (3,5,9),true,(6649/62500)⟩⟩,
    .regular ⟨.polynomial 9,[920,
    883,
    54,
    10,
    876],⟨areaIndex (1,3,8),true,(148749/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[19,
    875,
    921,
    890,
    891],⟨areaIndex (1,4,9),true,(6071/31250)⟩⟩,
    .regular ⟨.polynomial 48,[1,
    876,
    15,
    12,
    921],⟨areaIndex (3,8,9),true,(23027/200000)⟩⟩,
    .regular ⟨.polynomial 49,[925,
    878,
    18,
    882,
    8],⟨areaIndex (4,5,7),true,(95157/1000000)⟩⟩]
def state108 : List Endpoint := [⟨areaIndex (4,5,7),true,(95157/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(23027/200000)⟩,
    ⟨areaIndex (1,4,9),true,(6071/31250)⟩,
    ⟨areaIndex (1,3,8),true,(148749/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(6649/62500)⟩,
    ⟨areaIndex (1,3,7),true,(101709/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(25917/250000)⟩,
    ⟨areaIndex (0,4,9),true,(152401/1000000)⟩] ++ state107
theorem checked108 : replayFast facts clauses state107 steps108 = some state108 := by decide +kernel

def steps109 : List Step := [.regular ⟨.polynomial 11,[924,
    915,
    2,
    916,
    34],⟨areaIndex (1,4,6),true,(75259/500000)⟩⟩,
    .regular ⟨.polynomial 12,[921,
    916,
    36,
    917,
    35],⟨areaIndex (1,5,6),true,(160943/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[918,
    33,
    917,
    13,
    923],⟨areaIndex (6,8,9),true,(21929/200000)⟩⟩,
    .regular ⟨.polynomial 14,[21,
    876,
    20,
    33,
    11],⟨areaIndex (7,8,9),true,(13017/100000)⟩⟩,
    .regular ⟨.polynomial 15,[60,
    891,
    913,
    18,
    911],⟨areaIndex (3,4,7),true,(16759/125000)⟩⟩,
    .regular ⟨.polynomial 16,[59,
    892,
    914,
    18,
    912],⟨areaIndex (3,5,7),true,(140259/1000000)⟩⟩,
    .support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [55,
    913] ⟨areaIndex (2,6,8),true,(107177/1000000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [30,
    934] ⟨areaIndex (1,2,3),true,(110753/1000000)⟩]
def state109 : List Endpoint := [⟨areaIndex (1,2,3),true,(110753/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(107177/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(140259/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(16759/125000)⟩,
    ⟨areaIndex (7,8,9),true,(13017/100000)⟩,
    ⟨areaIndex (6,8,9),true,(21929/200000)⟩,
    ⟨areaIndex (1,5,6),true,(160943/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(75259/500000)⟩] ++ state108
theorem checked109 : replayFast facts clauses state108 steps109 = some state109 := by decide +kernel

def steps110 : List Step := [.support 50 ⟨areaIndex (1,2,9),areaIndex (1,8,9),areaIndex (1,2,8),(1023/1000)⟩ [31,
    42] ⟨areaIndex (1,2,8),true,(148009/1000000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    43] ⟨areaIndex (1,7,8),true,(34181/200000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    904] ⟨areaIndex (3,4,6),true,(30549/200000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    905] ⟨areaIndex (2,3,4),true,(151677/1000000)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    902] ⟨areaIndex (3,5,6),true,(151413/1000000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    903] ⟨areaIndex (2,3,5),true,(79599/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[970,
    916,
    51,
    969,
    41,
    59,
    18],⟨areaIndex (3,6,9),true,(135659/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[971,
    917,
    52,
    970,
    39,
    914,
    25],⟨areaIndex (6,7,8),true,(161843/1000000)⟩⟩]
def state110 : List Endpoint := [⟨areaIndex (6,7,8),true,(161843/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(135659/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(79599/500000)⟩,
    ⟨areaIndex (3,5,6),true,(151413/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(151677/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(30549/200000)⟩,
    ⟨areaIndex (1,7,8),true,(34181/200000)⟩,
    ⟨areaIndex (1,2,8),true,(148009/1000000)⟩] ++ state109
theorem checked110 : replayFast facts clauses state109 steps110 = some state110 := by decide +kernel

def steps111 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[966,
    1,
    955,
    969,
    976,
    8,
    39],⟨areaIndex (1,2,6),true,(128107/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[967,
    2,
    956,
    970,
    974,
    22,
    35],⟨areaIndex (1,6,7),true,(16739/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[966,
    66,
    959,
    56,
    46,
    32,
    905],⟨areaIndex (3,6,8),true,(38667/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[955,
    921,
    17,
    2,
    38,
    25,
    19],⟨areaIndex (4,6,7),true,(6951/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[956,
    922,
    18,
    3,
    38,
    64,
    50],⟨areaIndex (6,7,9),true,(141277/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[952,
    8,
    19,
    951,
    23,
    914,
    904],⟨areaIndex (4,6,9),true,(54431/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[945,
    900,
    39,
    24,
    14,
    10,
    930],⟨areaIndex (2,3,9),true,(22853/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[946,
    901,
    40,
    25,
    957,
    29,
    922],⟨areaIndex (2,7,9),true,(9653/100000)⟩⟩]
def state111 : List Endpoint := [⟨areaIndex (2,7,9),true,(9653/100000)⟩,
    ⟨areaIndex (2,3,9),true,(22853/200000)⟩,
    ⟨areaIndex (4,6,9),true,(54431/500000)⟩,
    ⟨areaIndex (6,7,9),true,(141277/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(6951/50000)⟩,
    ⟨areaIndex (3,6,8),true,(38667/250000)⟩,
    ⟨areaIndex (1,6,7),true,(16739/125000)⟩,
    ⟨areaIndex (1,2,6),true,(128107/1000000)⟩] ++ state110
theorem checked111 : replayFast facts clauses state110 steps111 = some state111 := by decide +kernel

def steps112 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[943,
    35,
    940,
    22,
    16,
    10,
    932],⟨areaIndex (2,3,6),true,(52707/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,8,false⟩,[944,
    898,
    42,
    60,
    16,
    40],⟨areaIndex (2,8,9),true,(6167/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[945,
    899,
    43,
    61,
    47,
    916],⟨areaIndex (3,5,9),false,(79773/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[946,
    900,
    44,
    62,
    32,
    21,
    914],⟨areaIndex (3,7,9),true,(107781/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[942,
    7,
    943,
    10,
    954,
    28,
    911],⟨areaIndex (4,5,6),true,(5829/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    26,
    944,
    945,
    988,
    55,
    36],⟨areaIndex (0,4,6),true,(72357/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    27,
    945,
    946,
    988,
    55,
    66],⟨areaIndex (0,5,6),true,(161297/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[925,
    909,
    32,
    924,
    60,
    980,
    56],⟨areaIndex (0,5,9),true,(50317/250000)⟩⟩]
def state112 : List Endpoint := [⟨areaIndex (0,5,9),true,(50317/250000)⟩,
    ⟨areaIndex (0,5,6),true,(161297/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(72357/500000)⟩,
    ⟨areaIndex (4,5,6),true,(5829/62500)⟩,
    ⟨areaIndex (3,7,9),true,(107781/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(79773/250000)⟩,
    ⟨areaIndex (2,8,9),true,(6167/50000)⟩,
    ⟨areaIndex (2,3,6),true,(52707/500000)⟩] ++ state111
theorem checked112 : replayFast facts clauses state111 steps112 = some state112 := by decide +kernel

def steps113 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[926,
    910,
    33,
    925,
    53,
    958,
    952],⟨areaIndex (1,5,9),true,(51143/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[927,
    911,
    34,
    926,
    36,
    956],⟨areaIndex (1,8,9),false,(274059/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[928,
    912,
    35,
    927,
    20,
    939,
    49],⟨areaIndex (2,5,9),true,(38583/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[929,
    913,
    36,
    928,
    10,
    939,
    28],⟨areaIndex (2,6,9),true,(97743/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[930,
    914,
    37,
    929,
    23,
    7,
    47],⟨areaIndex (5,6,9),true,(149881/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[931,
    915,
    38,
    930,
    31,
    37,
    47],⟨areaIndex (5,7,9),true,(153389/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    991,
    25],⟨areaIndex (0,3,5),true,(40571/100000)⟩⟩,
    .regular ⟨.polynomial 44,[992,
    979,
    20],⟨areaIndex (0,3,8),true,(85167/250000)⟩⟩]
def state113 : List Endpoint := [⟨areaIndex (0,3,8),true,(85167/250000)⟩,
    ⟨areaIndex (0,3,5),true,(40571/100000)⟩,
    ⟨areaIndex (5,7,9),true,(153389/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(149881/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(97743/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(38583/250000)⟩,
    ⟨areaIndex (1,8,9),false,(274059/500000)⟩,
    ⟨areaIndex (1,5,9),true,(51143/200000)⟩] ++ state112
theorem checked113 : replayFast facts clauses state112 steps113 = some state113 := by decide +kernel

def steps114 : List Step := [.regular ⟨.polynomial 22,[993,
    979,
    25],⟨areaIndex (0,3,9),true,(321659/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[978,
    48,
    919],⟨areaIndex (0,4,8),true,(338401/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[979,
    10,
    915],⟨areaIndex (0,5,8),true,(96817/250000)⟩⟩,
    .regular ⟨.polynomial 47,[984,
    983,
    27],⟨areaIndex (0,7,8),true,(347843/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[27,
    959,
    8],⟨areaIndex (1,2,9),true,(6377/20000)⟩⟩,
    .regular ⟨.polynomial 24,[44,
    975,
    34],⟨areaIndex (1,3,4),true,(396263/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[44,
    976,
    33],⟨areaIndex (1,3,5),true,(101339/250000)⟩⟩,
    .regular ⟨.polynomial 26,[977,
    962,
    32],⟨areaIndex (1,3,9),true,(321659/1000000)⟩⟩]
def state114 : List Endpoint := [⟨areaIndex (1,3,9),true,(321659/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(101339/250000)⟩,
    ⟨areaIndex (1,3,4),true,(396263/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(6377/20000)⟩,
    ⟨areaIndex (0,7,8),true,(347843/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(96817/250000)⟩,
    ⟨areaIndex (0,4,8),true,(338401/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(321659/1000000)⟩] ++ state113
theorem checked114 : replayFast facts clauses state113 steps114 = some state114 := by decide +kernel

def steps115 : List Step := [.regular ⟨.polynomial 27,[47,
    30,
    28],⟨areaIndex (1,4,7),true,(8469/20000)⟩⟩,
    .regular ⟨.polynomial 28,[31,
    964,
    28],⟨areaIndex (1,7,9),true,(368189/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[966,
    965,
    47],⟨areaIndex (1,8,9),true,(59129/200000)⟩⟩,
    .regular ⟨.polynomial 30,[25,
    954,
    929],⟨areaIndex (2,4,8),true,(15467/50000)⟩⟩,
    .regular ⟨.polynomial 31,[26,
    17,
    925],⟨areaIndex (2,5,8),true,(23167/62500)⟩⟩,
    .regular ⟨.polynomial 32,[54,
    946,
    931],⟨areaIndex (3,4,8),true,(60227/200000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    58,
    927],⟨areaIndex (3,5,8),true,(314519/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[933,
    33,
    52],⟨areaIndex (4,6,8),true,(311507/1000000)⟩⟩]
def state115 : List Endpoint := [⟨areaIndex (4,6,8),true,(311507/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(314519/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(60227/200000)⟩,
    ⟨areaIndex (2,5,8),true,(23167/62500)⟩,
    ⟨areaIndex (2,4,8),true,(15467/50000)⟩,
    ⟨areaIndex (1,8,9),true,(59129/200000)⟩,
    ⟨areaIndex (1,7,9),true,(368189/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(8469/20000)⟩] ++ state114
theorem checked115 : replayFast facts clauses state114 steps115 = some state115 := by decide +kernel

def steps116 : List Step := [.regular ⟨.polynomial 35,[929,
    19,
    53],⟨areaIndex (5,6,8),true,(176263/500000)⟩⟩,
    .regular ⟨.polynomial 36,[930,
    19,
    53],⟨areaIndex (5,7,8),true,(376559/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[981,
    936,
    7],⟨areaIndex (1,4,9),false,(504719/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[978,
    932,
    8],⟨areaIndex (1,5,9),false,(122271/200000)⟩⟩,
    .regular ⟨.polynomial 37,[19,
    943,
    28,
    953,
    33],⟨areaIndex (0,4,9),true,(19051/125000)⟩⟩,
    .regular ⟨.polynomial 38,[995,
    56,
    12,
    970,
    990],⟨areaIndex (2,4,7),true,(103673/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[996,
    34,
    12,
    971,
    959],⟨areaIndex (1,3,7),true,(20343/200000)⟩⟩,
    .regular ⟨.polynomial 51,[54,
    936,
    12,
    10,
    982],⟨areaIndex (2,8,9),true,(15419/125000)⟩⟩]
def state116 : List Endpoint := [⟨areaIndex (2,8,9),true,(15419/125000)⟩,
    ⟨areaIndex (1,3,7),true,(20343/200000)⟩,
    ⟨areaIndex (2,4,7),true,(103673/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(19051/125000)⟩,
    ⟨areaIndex (1,5,9),false,(122271/200000)⟩,
    ⟨areaIndex (1,4,9),false,(504719/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(376559/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(176263/500000)⟩] ++ state115
theorem checked116 : replayFast facts clauses state115 steps116 = some state116 := by decide +kernel

def steps117 : List Step := [.regular ⟨.polynomial 7,[16,
    947,
    31,
    957,
    5],⟨areaIndex (3,5,9),true,(106387/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[989,
    952,
    55,
    11,
    945],⟨areaIndex (1,3,8),true,(74379/500000)⟩⟩,
    .regular ⟨.polynomial 39,[20,
    944,
    990,
    959,
    960],⟨areaIndex (1,4,9),true,(194273/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[1,
    945,
    16,
    13,
    990],⟨areaIndex (3,8,9),true,(115141/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[994,
    947,
    19,
    951,
    9],⟨areaIndex (4,5,7),true,(95161/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[993,
    984,
    2,
    985,
    35],⟨areaIndex (1,4,6),true,(150519/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[990,
    985,
    37,
    986,
    36],⟨areaIndex (1,5,6),true,(10059/62500)⟩⟩,
    .regular ⟨.polynomial 13,[987,
    34,
    986,
    14,
    992],⟨areaIndex (6,8,9),true,(109649/1000000)⟩⟩]
def state117 : List Endpoint := [⟨areaIndex (6,8,9),true,(109649/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(10059/62500)⟩,
    ⟨areaIndex (1,4,6),true,(150519/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(95161/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(115141/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(194273/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(74379/500000)⟩,
    ⟨areaIndex (3,5,9),true,(106387/1000000)⟩] ++ state116
theorem checked117 : replayFast facts clauses state116 steps117 = some state117 := by decide +kernel

def steps118 : List Step := [.regular ⟨.polynomial 14,[22,
    945,
    21,
    34,
    12],⟨areaIndex (7,8,9),true,(65093/500000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    960,
    982,
    19,
    980],⟨areaIndex (3,4,7),true,(419/3125)⟩⟩,
    .regular ⟨.polynomial 16,[60,
    961,
    983,
    19,
    981],⟨areaIndex (3,5,7),true,(14027/100000)⟩⟩,
    .support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [56,
    982] ⟨areaIndex (2,6,8),true,(53591/500000)⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    1003] ⟨areaIndex (1,2,3),true,(22151/200000)⟩,
    .support 50 ⟨areaIndex (1,2,9),areaIndex (1,8,9),areaIndex (1,2,8),(1023/1000)⟩ [32,
    43] ⟨areaIndex (1,2,8),true,(148011/1000000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    44] ⟨areaIndex (1,7,8),true,(34183/200000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    973] ⟨areaIndex (3,4,6),true,(152749/1000000)⟩]
def state118 : List Endpoint := [⟨areaIndex (3,4,6),true,(152749/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(34183/200000)⟩,
    ⟨areaIndex (1,2,8),true,(148011/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(22151/200000)⟩,
    ⟨areaIndex (2,6,8),true,(53591/500000)⟩,
    ⟨areaIndex (3,5,7),true,(14027/100000)⟩,
    ⟨areaIndex (3,4,7),true,(419/3125)⟩,
    ⟨areaIndex (7,8,9),true,(65093/500000)⟩] ++ state117
theorem checked118 : replayFast facts clauses state117 steps118 = some state118 := by decide +kernel

def steps119 : List Step := [.support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    974] ⟨areaIndex (2,3,4),true,(151687/1000000)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    971] ⟨areaIndex (3,5,6),true,(75709/500000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    972] ⟨areaIndex (2,3,5),true,(39803/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[1039,
    985,
    52,
    1038,
    42,
    60,
    18],⟨areaIndex (3,6,9),true,(135663/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1040,
    986,
    53,
    1039,
    40,
    983,
    26],⟨areaIndex (6,7,8),true,(161851/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[1035,
    1,
    1024,
    1038,
    1045,
    8,
    40],⟨areaIndex (1,2,6),true,(32027/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[1036,
    2,
    1025,
    1039,
    1043,
    23,
    36],⟨areaIndex (1,6,7),true,(33479/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[1035,
    67,
    1028,
    57,
    47,
    33,
    974],⟨areaIndex (3,6,8),true,(77337/500000)⟩⟩]
def state119 : List Endpoint := [⟨areaIndex (3,6,8),true,(77337/500000)⟩,
    ⟨areaIndex (1,6,7),true,(33479/250000)⟩,
    ⟨areaIndex (1,2,6),true,(32027/250000)⟩,
    ⟨areaIndex (6,7,8),true,(161851/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(135663/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(39803/250000)⟩,
    ⟨areaIndex (3,5,6),true,(75709/500000)⟩,
    ⟨areaIndex (2,3,4),true,(151687/1000000)⟩] ++ state118
theorem checked119 : replayFast facts clauses state118 steps119 = some state119 := by decide +kernel

def steps120 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[1024,
    990,
    17,
    2,
    39,
    26,
    19],⟨areaIndex (4,6,7),true,(69513/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[1025,
    991,
    18,
    3,
    39,
    65,
    51],⟨areaIndex (6,7,9),true,(70643/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[1013,
    968,
    39,
    23,
    13,
    9,
    998],⟨areaIndex (2,3,9),true,(114269/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[1014,
    969,
    40,
    24,
    1025,
    29,
    990],⟨areaIndex (2,7,9),true,(24133/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[1011,
    35,
    1008,
    21,
    15,
    9,
    1000],⟨areaIndex (2,3,6),true,(13177/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[1012,
    966,
    42,
    60,
    46,
    983],⟨areaIndex (3,5,9),false,(319087/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[1013,
    967,
    43,
    61,
    31,
    19,
    981],⟨areaIndex (3,7,9),true,(21557/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[61,
    23,
    1010,
    1011,
    1054,
    53,
    34],⟨areaIndex (0,4,6),true,(144717/1000000)⟩⟩]
def state120 : List Endpoint := [⟨areaIndex (0,4,6),true,(144717/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(21557/200000)⟩,
    ⟨areaIndex (3,5,9),false,(319087/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(13177/125000)⟩,
    ⟨areaIndex (2,7,9),true,(24133/250000)⟩,
    ⟨areaIndex (2,3,9),true,(114269/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(70643/500000)⟩,
    ⟨areaIndex (4,6,7),true,(69513/500000)⟩] ++ state119
theorem checked120 : replayFast facts clauses state119 steps120 = some state120 := by decide +kernel

def steps121 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[62,
    24,
    1011,
    1012,
    1054,
    53,
    64],⟨areaIndex (0,5,6),true,(80649/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[991,
    975,
    29,
    990,
    58,
    1046,
    54],⟨areaIndex (0,5,9),true,(201271/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[992,
    976,
    30,
    991,
    51,
    1024,
    1018],⟨areaIndex (1,5,9),true,(255717/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[993,
    977,
    31,
    992,
    33,
    1022],⟨areaIndex (1,8,9),false,(137029/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[994,
    978,
    32,
    993,
    17,
    1005,
    47],⟨areaIndex (2,5,9),true,(154341/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[995,
    979,
    33,
    994,
    8,
    1005,
    25],⟨areaIndex (2,6,9),true,(6109/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[996,
    980,
    34,
    995,
    20,
    73,
    45],⟨areaIndex (5,6,9),true,(37471/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[997,
    981,
    35,
    996,
    28,
    34,
    45],⟨areaIndex (5,7,9),true,(76701/500000)⟩⟩]
def state121 : List Endpoint := [⟨areaIndex (5,7,9),true,(76701/500000)⟩,
    ⟨areaIndex (5,6,9),true,(37471/250000)⟩,
    ⟨areaIndex (2,6,9),true,(6109/62500)⟩,
    ⟨areaIndex (2,5,9),true,(154341/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(137029/250000)⟩,
    ⟨areaIndex (1,5,9),true,(255717/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(201271/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(80649/500000)⟩] ++ state120
theorem checked121 : replayFast facts clauses state120 steps121 = some state121 := by decide +kernel

def steps122 : List Step := [.regular ⟨.polynomial 21,[7,
    1057,
    22],⟨areaIndex (0,3,5),true,(101429/250000)⟩⟩,
    .regular ⟨.polynomial 44,[1058,
    1045,
    17],⟨areaIndex (0,3,8),true,(170337/500000)⟩⟩,
    .regular ⟨.polynomial 22,[1059,
    1045,
    22],⟨areaIndex (0,3,9),true,(321663/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[1044,
    46,
    985],⟨areaIndex (0,4,8),true,(42301/125000)⟩⟩,
    .regular ⟨.polynomial 46,[1045,
    10,
    981],⟨areaIndex (0,5,8),true,(387271/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[1050,
    1049,
    24],⟨areaIndex (0,7,8),true,(347851/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[24,
    1025,
    8],⟨areaIndex (1,2,9),true,(79713/250000)⟩⟩,
    .regular ⟨.polynomial 24,[41,
    1041,
    31],⟨areaIndex (1,3,4),true,(99067/250000)⟩⟩]
def state122 : List Endpoint := [⟨areaIndex (1,3,4),true,(99067/250000)⟩,
    ⟨areaIndex (1,2,9),true,(79713/250000)⟩,
    ⟨areaIndex (0,7,8),true,(347851/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(387271/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(42301/125000)⟩,
    ⟨areaIndex (0,3,9),true,(321663/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(170337/500000)⟩,
    ⟨areaIndex (0,3,5),true,(101429/250000)⟩] ++ state121
theorem checked122 : replayFast facts clauses state121 steps122 = some state122 := by decide +kernel

def steps123 : List Step := [.regular ⟨.polynomial 25,[41,
    1042,
    30],⟨areaIndex (1,3,5),true,(202681/500000)⟩⟩,
    .regular ⟨.polynomial 26,[1043,
    1028,
    29],⟨areaIndex (1,3,9),true,(321663/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[44,
    27,
    25],⟨areaIndex (1,4,7),true,(423461/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[28,
    1030,
    25],⟨areaIndex (1,7,9),true,(184101/500000)⟩⟩,
    .regular ⟨.polynomial 29,[1032,
    1031,
    44],⟨areaIndex (1,8,9),true,(295649/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[53,
    1020,
    995],⟨areaIndex (2,4,8),true,(38669/125000)⟩⟩,
    .regular ⟨.polynomial 31,[54,
    17,
    991],⟨areaIndex (2,5,8),true,(370693/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[51,
    1012,
    997],⟨areaIndex (3,4,8),true,(301141/1000000)⟩⟩]
def state123 : List Endpoint := [⟨areaIndex (3,4,8),true,(301141/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(370693/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(38669/125000)⟩,
    ⟨areaIndex (1,8,9),true,(295649/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(184101/500000)⟩,
    ⟨areaIndex (1,4,7),true,(423461/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(321663/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(202681/500000)⟩] ++ state122
theorem checked123 : replayFast facts clauses state122 steps123 = some state123 := by decide +kernel

def steps124 : List Step := [.regular ⟨.polynomial 33,[52,
    55,
    993],⟨areaIndex (3,5,8),true,(9829/31250)⟩⟩,
    .regular ⟨.polynomial 34,[999,
    99,
    49],⟨areaIndex (4,6,8),true,(311511/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[995,
    19,
    50],⟨areaIndex (5,6,8),true,(352533/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[996,
    19,
    50],⟨areaIndex (5,7,8),true,(94147/250000)⟩⟩,
    .regular ⟨.polynomial 2,[1047,
    1002,
    7],⟨areaIndex (1,4,9),false,(100943/200000)⟩⟩,
    .regular ⟨.polynomial 3,[1044,
    998,
    8],⟨areaIndex (1,5,9),false,(611351/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[19,
    1009,
    28,
    1019,
    32],⟨areaIndex (0,4,9),true,(38103/250000)⟩⟩,
    .regular ⟨.polynomial 38,[1061,
    53,
    12,
    1036,
    1056],⟨areaIndex (2,4,7),true,(103677/1000000)⟩⟩]
def state124 : List Endpoint := [⟨areaIndex (2,4,7),true,(103677/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(38103/250000)⟩,
    ⟨areaIndex (1,5,9),false,(611351/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(100943/200000)⟩,
    ⟨areaIndex (5,7,8),true,(94147/250000)⟩,
    ⟨areaIndex (5,6,8),true,(352533/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(311511/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(9829/31250)⟩] ++ state123
theorem checked124 : replayFast facts clauses state123 steps124 = some state124 := by decide +kernel

def steps125 : List Step := [.regular ⟨.polynomial 5,[1062,
    33,
    12,
    1037,
    1025],⟨areaIndex (1,3,7),true,(50859/500000)⟩⟩,
    .regular ⟨.polynomial 51,[51,
    1002,
    12,
    10,
    1048],⟨areaIndex (2,8,9),true,(771/6250)⟩⟩,
    .regular ⟨.polynomial 7,[16,
    1013,
    31,
    1023,
    5],⟨areaIndex (3,5,9),true,(106389/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1055,
    1018,
    52,
    11,
    1011],⟨areaIndex (1,3,8),true,(148763/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[20,
    1010,
    1056,
    1025,
    1026],⟨areaIndex (1,4,9),true,(97137/500000)⟩⟩,
    .regular ⟨.polynomial 48,[1,
    1011,
    16,
    13,
    1056],⟨areaIndex (3,8,9),true,(23029/200000)⟩⟩,
    .regular ⟨.polynomial 49,[1060,
    1013,
    19,
    1017,
    9],⟨areaIndex (4,5,7),true,(23791/250000)⟩⟩,
    .regular ⟨.polynomial 11,[1059,
    1050,
    2,
    1051,
    35],⟨areaIndex (1,4,6),true,(3763/25000)⟩⟩]
def state125 : List Endpoint := [⟨areaIndex (1,4,6),true,(3763/25000)⟩,
    ⟨areaIndex (4,5,7),true,(23791/250000)⟩,
    ⟨areaIndex (3,8,9),true,(23029/200000)⟩,
    ⟨areaIndex (1,4,9),true,(97137/500000)⟩,
    ⟨areaIndex (1,3,8),true,(148763/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(106389/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(771/6250)⟩,
    ⟨areaIndex (1,3,7),true,(50859/500000)⟩] ++ state124
theorem checked125 : replayFast facts clauses state124 steps125 = some state125 := by decide +kernel

def steps126 : List Step := [.regular ⟨.polynomial 12,[1056,
    1051,
    37,
    1052,
    36],⟨areaIndex (1,5,6),true,(32189/200000)⟩⟩,
    .regular ⟨.polynomial 13,[1053,
    34,
    1052,
    14,
    1058],⟨areaIndex (6,8,9),true,(109651/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[22,
    1011,
    21,
    34,
    12],⟨areaIndex (7,8,9),true,(32549/250000)⟩⟩,
    .regular ⟨.polynomial 15,[58,
    1026,
    1048,
    19,
    1046],⟨areaIndex (3,4,7),true,(26817/200000)⟩⟩,
    .regular ⟨.polynomial 16,[57,
    1027,
    1049,
    19,
    1047],⟨areaIndex (3,5,7),true,(140277/1000000)⟩⟩,
    .support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [53,
    1048] ⟨areaIndex (2,6,8),true,(53593/500000)⟩,
    .support 50 ⟨areaIndex (1,2,9),areaIndex (1,8,9),areaIndex (1,2,8),(1023/1000)⟩ [31,
    42] ⟨areaIndex (1,2,8),true,(148013/1000000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    43] ⟨areaIndex (1,7,8),true,(85461/500000)⟩]
def state126 : List Endpoint := [⟨areaIndex (1,7,8),true,(85461/500000)⟩,
    ⟨areaIndex (1,2,8),true,(148013/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(53593/500000)⟩,
    ⟨areaIndex (3,5,7),true,(140277/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(26817/200000)⟩,
    ⟨areaIndex (7,8,9),true,(32549/250000)⟩,
    ⟨areaIndex (6,8,9),true,(109651/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(32189/200000)⟩] ++ state125
theorem checked126 : replayFast facts clauses state125 steps126 = some state126 := by decide +kernel

def steps127 : List Step := [.support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    1038] ⟨areaIndex (3,4,6),true,(152751/1000000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    1039] ⟨areaIndex (2,3,4),true,(37923/250000)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    1036] ⟨areaIndex (3,5,6),true,(151421/1000000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    1037] ⟨areaIndex (2,3,5),true,(159221/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[1104,
    1050,
    51,
    1103,
    41,
    57,
    17],⟨areaIndex (3,6,9),true,(67833/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1105,
    1051,
    52,
    1104,
    39,
    1048,
    25],⟨areaIndex (6,7,8),true,(2529/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[1100,
    1,
    1089,
    1103,
    1107,
    21,
    34],⟨areaIndex (1,6,7),true,(66959/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[1099,
    62,
    1092,
    55,
    45,
    31,
    1038],⟨areaIndex (3,6,8),true,(154677/1000000)⟩⟩]
def state127 : List Endpoint := [⟨areaIndex (3,6,8),true,(154677/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(66959/500000)⟩,
    ⟨areaIndex (6,7,8),true,(2529/15625)⟩,
    ⟨areaIndex (3,6,9),true,(67833/500000)⟩,
    ⟨areaIndex (2,3,5),true,(159221/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(151421/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(37923/250000)⟩,
    ⟨areaIndex (3,4,6),true,(152751/1000000)⟩] ++ state126
theorem checked127 : replayFast facts clauses state126 steps127 = some state127 := by decide +kernel

def steps128 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[1088,
    1054,
    15,
    66,
    37,
    24,
    17],⟨areaIndex (4,6,7),true,(13903/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[1089,
    1055,
    16,
    67,
    37,
    61,
    49],⟨areaIndex (6,7,9),true,(141291/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[1085,
    7,
    17,
    1084,
    21,
    1047,
    1037],⟨areaIndex (4,6,9),true,(108863/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[1078,
    1033,
    38,
    22,
    78,
    9,
    1063],⟨areaIndex (2,3,9),true,(114271/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[1079,
    1034,
    39,
    23,
    1090,
    28,
    1055],⟨areaIndex (2,7,9),true,(96533/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[1076,
    34,
    1073,
    20,
    80,
    9,
    1065],⟨areaIndex (2,3,6),true,(105417/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[1077,
    1031,
    41,
    59,
    45,
    1048],⟨areaIndex (3,5,9),false,(79771/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[1078,
    1032,
    42,
    60,
    30,
    18,
    1046],⟨areaIndex (3,7,9),true,(26947/250000)⟩⟩]
def state128 : List Endpoint := [⟨areaIndex (3,7,9),true,(26947/250000)⟩,
    ⟨areaIndex (3,5,9),false,(79771/250000)⟩,
    ⟨areaIndex (2,3,6),true,(105417/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(96533/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(114271/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(108863/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(141291/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(13903/100000)⟩] ++ state127
theorem checked128 : replayFast facts clauses state127 steps128 = some state128 := by decide +kernel

def steps129 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[60,
    22,
    1075,
    1076,
    1119,
    52,
    33],⟨areaIndex (0,4,6),true,(144719/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[61,
    23,
    1076,
    1077,
    1119,
    52,
    63],⟨areaIndex (0,5,6),true,(1613/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[1056,
    1040,
    28,
    1055,
    57,
    1111,
    53],⟨areaIndex (0,5,9),true,(201273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1057,
    1041,
    29,
    1056,
    50,
    1089,
    1083],⟨areaIndex (1,5,9),true,(127859/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[1058,
    1042,
    30,
    1057,
    32,
    1087],⟨areaIndex (1,8,9),false,(109623/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1059,
    1043,
    31,
    1058,
    17,
    1070,
    46],⟨areaIndex (2,5,9),true,(77173/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1060,
    1044,
    32,
    1059,
    8,
    1070,
    24],⟨areaIndex (2,6,9),true,(19549/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1061,
    1045,
    33,
    1060,
    20,
    138,
    44],⟨areaIndex (5,6,9),true,(29977/200000)⟩⟩]
def state129 : List Endpoint := [⟨areaIndex (5,6,9),true,(29977/200000)⟩,
    ⟨areaIndex (2,6,9),true,(19549/200000)⟩,
    ⟨areaIndex (2,5,9),true,(77173/500000)⟩,
    ⟨areaIndex (1,8,9),false,(109623/200000)⟩,
    ⟨areaIndex (1,5,9),true,(127859/500000)⟩,
    ⟨areaIndex (0,5,9),true,(201273/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(1613/10000)⟩,
    ⟨areaIndex (0,4,6),true,(144719/1000000)⟩] ++ state128
theorem checked129 : replayFast facts clauses state128 steps129 = some state129 := by decide +kernel

def steps130 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1062,
    1046,
    34,
    1061,
    27,
    33,
    44],⟨areaIndex (5,7,9),true,(153411/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    1122,
    22],⟨areaIndex (0,3,5),true,(405721/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[1123,
    1110,
    18],⟨areaIndex (0,3,8),true,(340677/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[1124,
    1110,
    22],⟨areaIndex (0,3,9),true,(160833/500000)⟩⟩,
    .regular ⟨.polynomial 45,[1109,
    45,
    1050],⟨areaIndex (0,4,8),true,(84603/250000)⟩⟩,
    .regular ⟨.polynomial 46,[1110,
    10,
    1046],⟨areaIndex (0,5,8),true,(387273/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[1115,
    1114,
    24],⟨areaIndex (0,7,8),true,(21741/62500)⟩⟩,
    .regular ⟨.polynomial 23,[89,
    1090,
    8],⟨areaIndex (1,2,9),true,(318853/1000000)⟩⟩]
def state130 : List Endpoint := [⟨areaIndex (1,2,9),true,(318853/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(21741/62500)⟩,
    ⟨areaIndex (0,5,8),true,(387273/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(84603/250000)⟩,
    ⟨areaIndex (0,3,9),true,(160833/500000)⟩,
    ⟨areaIndex (0,3,8),true,(340677/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(405721/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(153411/1000000)⟩] ++ state129
theorem checked130 : replayFast facts clauses state129 steps130 = some state130 := by decide +kernel

def steps131 : List Step := [.regular ⟨.polynomial 24,[40,
    1106,
    31],⟨areaIndex (1,3,4),true,(396271/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[40,
    1107,
    30],⟨areaIndex (1,3,5),true,(202683/500000)⟩⟩,
    .regular ⟨.polynomial 26,[1108,
    1093,
    29],⟨areaIndex (1,3,9),true,(160833/500000)⟩⟩,
    .regular ⟨.polynomial 27,[43,
    28,
    26],⟨areaIndex (1,4,7),true,(105867/250000)⟩⟩,
    .regular ⟨.polynomial 28,[29,
    1095,
    26],⟨areaIndex (1,7,9),true,(368209/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[1097,
    1096,
    43],⟨areaIndex (1,8,9),true,(295651/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[52,
    1085,
    1060],⟨areaIndex (2,4,8),true,(3867/12500)⟩⟩,
    .regular ⟨.polynomial 31,[53,
    17,
    1056],⟨areaIndex (2,5,8),true,(185353/500000)⟩⟩]
def state131 : List Endpoint := [⟨areaIndex (2,5,8),true,(185353/500000)⟩,
    ⟨areaIndex (2,4,8),true,(3867/12500)⟩,
    ⟨areaIndex (1,8,9),true,(295651/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(368209/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(105867/250000)⟩,
    ⟨areaIndex (1,3,9),true,(160833/500000)⟩,
    ⟨areaIndex (1,3,5),true,(202683/500000)⟩,
    ⟨areaIndex (1,3,4),true,(396271/1000000)⟩] ++ state130
theorem checked131 : replayFast facts clauses state130 steps131 = some state131 := by decide +kernel

def steps132 : List Step := [.regular ⟨.polynomial 32,[50,
    1077,
    1062],⟨areaIndex (3,4,8),true,(60229/200000)⟩⟩,
    .regular ⟨.polynomial 33,[51,
    54,
    1058],⟨areaIndex (3,5,8),true,(157267/500000)⟩⟩,
    .regular ⟨.polynomial 35,[1059,
    18,
    48],⟨areaIndex (5,6,8),true,(44067/125000)⟩⟩,
    .regular ⟨.polynomial 36,[1060,
    18,
    48],⟨areaIndex (5,7,8),true,(376607/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[1111,
    1066,
    6],⟨areaIndex (1,4,9),false,(504713/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[1108,
    1062,
    7],⟨areaIndex (1,5,9),false,(611349/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[18,
    1073,
    27,
    1083,
    31],⟨areaIndex (0,4,9),true,(30483/200000)⟩⟩,
    .regular ⟨.polynomial 38,[1125,
    51,
    11,
    1100,
    1120],⟨areaIndex (2,4,7),true,(103679/1000000)⟩⟩]
def state132 : List Endpoint := [⟨areaIndex (2,4,7),true,(103679/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(30483/200000)⟩,
    ⟨areaIndex (1,5,9),false,(611349/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(504713/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(376607/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(44067/125000)⟩,
    ⟨areaIndex (3,5,8),true,(157267/500000)⟩,
    ⟨areaIndex (3,4,8),true,(60229/200000)⟩] ++ state131
theorem checked132 : replayFast facts clauses state131 steps132 = some state132 := by decide +kernel

def steps133 : List Step := [.regular ⟨.polynomial 5,[1126,
    32,
    11,
    1101,
    1089],⟨areaIndex (1,3,7),true,(101721/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[50,
    1066,
    11,
    9,
    1112],⟨areaIndex (2,8,9),true,(30841/250000)⟩⟩,
    .regular ⟨.polynomial 7,[15,
    1077,
    30,
    1087,
    5],⟨areaIndex (3,5,9),true,(10639/100000)⟩⟩,
    .regular ⟨.polynomial 9,[1119,
    1082,
    51,
    10,
    1075],⟨areaIndex (1,3,8),true,(74383/500000)⟩⟩,
    .regular ⟨.polynomial 39,[19,
    1074,
    1120,
    1089,
    1090],⟨areaIndex (1,4,9),true,(7771/40000)⟩⟩,
    .regular ⟨.polynomial 48,[1,
    1075,
    15,
    12,
    1120],⟨areaIndex (3,8,9),true,(115147/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[1124,
    1077,
    18,
    1081,
    9],⟨areaIndex (4,5,7),true,(47583/500000)⟩⟩,
    .regular ⟨.polynomial 13,[1115,
    31,
    1114,
    12,
    1120],⟨areaIndex (6,8,9),true,(27413/250000)⟩⟩]
def state133 : List Endpoint := [⟨areaIndex (6,8,9),true,(27413/250000)⟩,
    ⟨areaIndex (4,5,7),true,(47583/500000)⟩,
    ⟨areaIndex (3,8,9),true,(115147/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(7771/40000)⟩,
    ⟨areaIndex (1,3,8),true,(74383/500000)⟩,
    ⟨areaIndex (3,5,9),true,(10639/100000)⟩,
    ⟨areaIndex (2,8,9),true,(30841/250000)⟩,
    ⟨areaIndex (1,3,7),true,(101721/1000000)⟩] ++ state132
theorem checked133 : replayFast facts clauses state132 steps133 = some state133 := by decide +kernel

def steps134 : List Step := [.regular ⟨.polynomial 14,[19,
    1073,
    18,
    31,
    10],⟨areaIndex (7,8,9),true,(130203/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[55,
    1088,
    1110,
    16,
    1108],⟨areaIndex (3,4,7),true,(134087/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[54,
    1089,
    1111,
    16,
    1109],⟨areaIndex (3,5,7),true,(140281/1000000)⟩⟩,
    .support 18 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [27,
    1130] ⟨areaIndex (1,2,3),true,(27689/250000)⟩,
    .support 50 ⟨areaIndex (1,2,9),areaIndex (1,8,9),areaIndex (1,2,8),(1023/1000)⟩ [28,
    39] ⟨areaIndex (1,2,8),true,(74007/500000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [24,
    40] ⟨areaIndex (1,7,8),true,(6837/40000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [23,
    1100] ⟨areaIndex (2,3,4),true,(9481/62500)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [20,
    1097] ⟨areaIndex (3,5,6),true,(75711/500000)⟩]
def state134 : List Endpoint := [⟨areaIndex (3,5,6),true,(75711/500000)⟩,
    ⟨areaIndex (2,3,4),true,(9481/62500)⟩,
    ⟨areaIndex (1,7,8),true,(6837/40000)⟩,
    ⟨areaIndex (1,2,8),true,(74007/500000)⟩,
    ⟨areaIndex (1,2,3),true,(27689/250000)⟩,
    ⟨areaIndex (3,5,7),true,(140281/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(134087/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(130203/1000000)⟩] ++ state133
theorem checked134 : replayFast facts clauses state133 steps134 = some state134 := by decide +kernel

def steps135 : List Step := [.support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [24,
    1098] ⟨areaIndex (2,3,5),true,(159227/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[1165,
    1111,
    47,
    1164,
    37,
    53,
    14],⟨areaIndex (3,6,9),true,(135667/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1166,
    1112,
    48,
    1165,
    35,
    1109,
    22],⟨areaIndex (6,7,8),true,(161859/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[1161,
    1,
    1150,
    1164,
    1168,
    18,
    30],⟨areaIndex (1,6,7),true,(133919/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[1160,
    59,
    1153,
    51,
    41,
    27,
    1099],⟨areaIndex (3,6,8),true,(154679/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[1149,
    1115,
    76,
    127,
    33,
    21,
    14],⟨areaIndex (4,6,7),true,(139033/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[1150,
    1116,
    77,
    128,
    33,
    57,
    45],⟨areaIndex (6,7,9),true,(70647/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[1138,
    1093,
    33,
    18,
    11,
    8,
    1123],⟨areaIndex (2,3,9),true,(114273/1000000)⟩⟩]
def state135 : List Endpoint := [⟨areaIndex (2,3,9),true,(114273/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(70647/500000)⟩,
    ⟨areaIndex (4,6,7),true,(139033/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(154679/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(133919/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(161859/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(135667/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(159227/1000000)⟩] ++ state134
theorem checked135 : replayFast facts clauses state134 steps135 = some state135 := by decide +kernel

def steps136 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[1139,
    1094,
    34,
    19,
    1150,
    24,
    1115],⟨areaIndex (2,7,9),true,(48267/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[1136,
    1090,
    35,
    53,
    39,
    1107],⟨areaIndex (3,5,9),false,(319083/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[1137,
    1091,
    36,
    54,
    25,
    15,
    1105],⟨areaIndex (3,7,9),true,(107789/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[1133,
    4,
    1134,
    7,
    1145,
    20,
    1102],⟨areaIndex (4,5,6),true,(18653/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[55,
    20,
    1135,
    1136,
    1179,
    47,
    29],⟨areaIndex (0,4,6),true,(1809/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[1115,
    1099,
    23,
    1114,
    51,
    1170,
    47],⟨areaIndex (0,5,9),true,(100637/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1116,
    1100,
    24,
    1115,
    44,
    1148,
    1142],⟨areaIndex (1,5,9),true,(255719/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1117,
    1101,
    25,
    1116,
    14,
    1128,
    39],⟨areaIndex (2,5,9),true,(3087/20000)⟩⟩]
def state136 : List Endpoint := [⟨areaIndex (2,5,9),true,(3087/20000)⟩,
    ⟨areaIndex (1,5,9),true,(255719/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(100637/500000)⟩,
    ⟨areaIndex (0,4,6),true,(1809/12500)⟩,
    ⟨areaIndex (4,5,6),true,(18653/200000)⟩,
    ⟨areaIndex (3,7,9),true,(107789/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(319083/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(48267/500000)⟩] ++ state135
theorem checked136 : replayFast facts clauses state135 steps136 = some state136 := by decide +kernel

def steps137 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1118,
    1102,
    26,
    1117,
    16,
    4,
    37],⟨areaIndex (5,6,9),true,(149887/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1119,
    1103,
    27,
    1118,
    22,
    26,
    37],⟨areaIndex (5,7,9),true,(19177/125000)⟩⟩,
    .regular ⟨.polynomial 44,[1179,
    1166,
    13],⟨areaIndex (0,3,8),true,(340679/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[1180,
    1166,
    17],⟨areaIndex (0,3,9),true,(321667/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[1165,
    37,
    1106],⟨areaIndex (0,4,8),true,(67683/200000)⟩⟩,
    .regular ⟨.polynomial 46,[1166,
    7,
    1102],⟨areaIndex (0,5,8),true,(193637/500000)⟩⟩,
    .regular ⟨.polynomial 47,[1171,
    1170,
    19],⟨areaIndex (0,7,8),true,(347859/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[94,
    1161,
    23],⟨areaIndex (1,3,5),true,(405367/1000000)⟩⟩]
def state137 : List Endpoint := [⟨areaIndex (1,3,5),true,(405367/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(347859/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(193637/500000)⟩,
    ⟨areaIndex (0,4,8),true,(67683/200000)⟩,
    ⟨areaIndex (0,3,9),true,(321667/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(340679/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(19177/125000)⟩,
    ⟨areaIndex (5,6,9),true,(149887/1000000)⟩] ++ state136
theorem checked137 : replayFast facts clauses state136 steps137 = some state137 := by decide +kernel

def steps138 : List Step := [.regular ⟨.polynomial 26,[1162,
    1147,
    22],⟨areaIndex (1,3,9),true,(321667/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[97,
    21,
    19],⟨areaIndex (1,4,7),true,(26467/62500)⟩⟩,
    .regular ⟨.polynomial 28,[22,
    1149,
    19],⟨areaIndex (1,7,9),true,(368213/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[1151,
    1150,
    35],⟨areaIndex (1,8,9),true,(73913/250000)⟩⟩,
    .regular ⟨.polynomial 30,[42,
    1139,
    1114],⟨areaIndex (2,4,8),true,(77341/250000)⟩⟩,
    .regular ⟨.polynomial 31,[43,
    13,
    1110],⟨areaIndex (2,5,8),true,(185357/500000)⟩⟩,
    .regular ⟨.polynomial 32,[40,
    1131,
    1116],⟨areaIndex (3,4,8),true,(301147/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[41,
    44,
    1112],⟨areaIndex (3,5,8),true,(314537/1000000)⟩⟩]
def state138 : List Endpoint := [⟨areaIndex (3,5,8),true,(314537/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(301147/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(185357/500000)⟩,
    ⟨areaIndex (2,4,8),true,(77341/250000)⟩,
    ⟨areaIndex (1,8,9),true,(73913/250000)⟩,
    ⟨areaIndex (1,7,9),true,(368213/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(26467/62500)⟩,
    ⟨areaIndex (1,3,9),true,(321667/1000000)⟩] ++ state137
theorem checked138 : replayFast facts clauses state137 steps138 = some state138 := by decide +kernel

def steps139 : List Step := [.regular ⟨.polynomial 35,[1113,
    15,
    40],⟨areaIndex (5,6,8),true,(352539/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[1114,
    15,
    40],⟨areaIndex (5,7,8),true,(376619/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[1165,
    1120,
    6],⟨areaIndex (1,4,9),false,(63089/125000)⟩⟩,
    .regular ⟨.polynomial 3,[1162,
    1116,
    7],⟨areaIndex (1,5,9),false,(152837/250000)⟩⟩,
    .regular ⟨.polynomial 37,[16,
    1127,
    22,
    1137,
    26],⟨areaIndex (0,4,9),true,(4763/31250)⟩⟩,
    .regular ⟨.polynomial 38,[1179,
    43,
    11,
    1154,
    1174],⟨areaIndex (2,4,7),true,(324/3125)⟩⟩,
    .regular ⟨.polynomial 5,[1180,
    27,
    11,
    1155,
    1143],⟨areaIndex (1,3,7),true,(50861/500000)⟩⟩,
    .regular ⟨.polynomial 51,[42,
    1120,
    11,
    9,
    1166],⟨areaIndex (2,8,9),true,(123367/1000000)⟩⟩]
def state139 : List Endpoint := [⟨areaIndex (2,8,9),true,(123367/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(50861/500000)⟩,
    ⟨areaIndex (2,4,7),true,(324/3125)⟩,
    ⟨areaIndex (0,4,9),true,(4763/31250)⟩,
    ⟨areaIndex (1,5,9),false,(152837/250000)⟩,
    ⟨areaIndex (1,4,9),false,(63089/125000)⟩,
    ⟨areaIndex (5,7,8),true,(376619/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(352539/1000000)⟩] ++ state138
theorem checked139 : replayFast facts clauses state138 steps139 = some state139 := by decide +kernel

def steps140 : List Step := [.regular ⟨.polynomial 7,[15,
    1131,
    25,
    1141,
    5],⟨areaIndex (3,5,9),true,(106391/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1173,
    1136,
    43,
    10,
    1129],⟨areaIndex (1,3,8),true,(4649/31250)⟩⟩,
    .regular ⟨.polynomial 48,[0,
    1128,
    14,
    11,
    1173],⟨areaIndex (3,8,9),true,(115149/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[1171,
    1166,
    28,
    1167,
    86],⟨areaIndex (1,5,6),true,(80473/500000)⟩⟩,
    .regular ⟨.polynomial 13,[1168,
    27,
    1167,
    11,
    1173],⟨areaIndex (6,8,9),true,(109653/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[18,
    1126,
    17,
    27,
    9],⟨areaIndex (7,8,9),true,(65103/500000)⟩⟩,
    .regular ⟨.polynomial 15,[47,
    1141,
    1163,
    15,
    1161],⟨areaIndex (3,4,7),true,(134089/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[46,
    1142,
    1164,
    15,
    1162],⟨areaIndex (3,5,7),true,(35071/250000)⟩⟩]
def state140 : List Endpoint := [⟨areaIndex (3,5,7),true,(35071/250000)⟩,
    ⟨areaIndex (3,4,7),true,(134089/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(65103/500000)⟩,
    ⟨areaIndex (6,8,9),true,(109653/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(80473/500000)⟩,
    ⟨areaIndex (3,8,9),true,(115149/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(4649/31250)⟩,
    ⟨areaIndex (3,5,9),true,(106391/1000000)⟩] ++ state139
theorem checked140 : replayFast facts clauses state139 steps140 = some state140 := by decide +kernel

def steps141 : List Step := [.support 17 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [43,
    1163] ⟨areaIndex (2,6,8),true,(10719/100000)⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [22,
    92] ⟨areaIndex (1,7,8),true,(170927/1000000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [21,
    1152] ⟨areaIndex (2,3,4),true,(75849/500000)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [18,
    1149] ⟨areaIndex (3,5,6),true,(151423/1000000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [22,
    1150] ⟨areaIndex (2,3,5),true,(15923/100000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[1217,
    1163,
    99,
    1216,
    33,
    45,
    12],⟨areaIndex (3,6,9),true,(33917/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1218,
    1164,
    100,
    1217,
    31,
    1161,
    20],⟨areaIndex (6,7,8),true,(161861/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[1213,
    1,
    1202,
    1216,
    1220,
    16,
    28],⟨areaIndex (1,6,7),true,(837/6250)⟩⟩]
def state141 : List Endpoint := [⟨areaIndex (1,6,7),true,(837/6250)⟩,
    ⟨areaIndex (6,7,8),true,(161861/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(33917/250000)⟩,
    ⟨areaIndex (2,3,5),true,(15923/100000)⟩,
    ⟨areaIndex (3,5,6),true,(151423/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(75849/500000)⟩,
    ⟨areaIndex (1,7,8),true,(170927/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(10719/100000)⟩] ++ state140
theorem checked141 : replayFast facts clauses state140 steps141 = some state141 := by decide +kernel

def steps142 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[1212,
    50,
    1205,
    43,
    37,
    25,
    1151],⟨areaIndex (3,6,8),true,(3867/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[1201,
    1167,
    13,
    179,
    31,
    19,
    66],⟨areaIndex (4,6,7),true,(69517/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[1202,
    1168,
    14,
    180,
    31,
    49,
    40],⟨areaIndex (6,7,9),true,(8831/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[1190,
    1145,
    31,
    70,
    63,
    8,
    1175],⟨areaIndex (2,3,9),true,(57137/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[1187,
    27,
    1184,
    16,
    64,
    7,
    1176],⟨areaIndex (2,3,6),true,(105419/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[1188,
    1142,
    33,
    46,
    37,
    1159],⟨areaIndex (3,5,9),false,(159541/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[105,
    17,
    1185,
    1186,
    1229,
    41,
    25],⟨areaIndex (0,4,6),true,(144721/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[106,
    18,
    1186,
    1187,
    1229,
    41,
    49],⟨areaIndex (0,5,6),true,(161301/1000000)⟩⟩]
def state142 : List Endpoint := [⟨areaIndex (0,5,6),true,(161301/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(144721/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(159541/500000)⟩,
    ⟨areaIndex (2,3,6),true,(105419/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(57137/500000)⟩,
    ⟨areaIndex (6,7,9),true,(8831/62500)⟩,
    ⟨areaIndex (4,6,7),true,(69517/500000)⟩,
    ⟨areaIndex (3,6,8),true,(3867/25000)⟩] ++ state141
theorem checked142 : replayFast facts clauses state141 steps142 = some state142 := by decide +kernel

def steps143 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[1166,
    1150,
    21,
    1165,
    22,
    1195],⟨areaIndex (1,8,9),false,(274057/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1167,
    1151,
    22,
    1166,
    12,
    1178,
    35],⟨areaIndex (2,5,9),true,(9647/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1168,
    1152,
    23,
    1167,
    5,
    1178,
    17],⟨areaIndex (2,6,9),true,(48873/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1169,
    1153,
    24,
    1168,
    19,
    76,
    33],⟨areaIndex (5,7,9),true,(153419/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[4,
    1229,
    16],⟨areaIndex (0,3,5),true,(101431/250000)⟩⟩,
    .regular ⟨.polynomial 44,[1230,
    1217,
    12],⟨areaIndex (0,3,8),true,(8517/25000)⟩⟩,
    .regular ⟨.polynomial 22,[1231,
    1217,
    16],⟨areaIndex (0,3,9),true,(80417/250000)⟩⟩,
    .regular ⟨.polynomial 47,[1220,
    1219,
    16],⟨areaIndex (0,7,8),true,(347861/1000000)⟩⟩]
def state143 : List Endpoint := [⟨areaIndex (0,7,8),true,(347861/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(80417/250000)⟩,
    ⟨areaIndex (0,3,8),true,(8517/25000)⟩,
    ⟨areaIndex (0,3,5),true,(101431/250000)⟩,
    ⟨areaIndex (5,7,9),true,(153419/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(48873/500000)⟩,
    ⟨areaIndex (2,5,9),true,(9647/62500)⟩,
    ⟨areaIndex (1,8,9),false,(274057/500000)⟩] ++ state142
theorem checked143 : replayFast facts clauses state142 steps143 = some state143 := by decide +kernel

def steps144 : List Step := [.regular ⟨.polynomial 23,[194,
    1195,
    5],⟨areaIndex (1,2,9),true,(159427/500000)⟩⟩,
    .regular ⟨.polynomial 25,[29,
    1211,
    21],⟨areaIndex (1,3,5),true,(405369/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[146,
    18,
    16],⟨areaIndex (1,4,7),true,(211737/500000)⟩⟩,
    .regular ⟨.polynomial 28,[19,
    1198,
    16],⟨areaIndex (1,7,9),true,(46027/125000)⟩⟩,
    .regular ⟨.polynomial 29,[1200,
    1199,
    31],⟨areaIndex (1,8,9),true,(295653/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[37,
    11,
    1158],⟨areaIndex (2,5,8),true,(370719/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[35,
    1179,
    1164],⟨areaIndex (3,4,8),true,(301149/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[36,
    38,
    1160],⟨areaIndex (3,5,8),true,(15727/50000)⟩⟩]
def state144 : List Endpoint := [⟨areaIndex (3,5,8),true,(15727/50000)⟩,
    ⟨areaIndex (3,4,8),true,(301149/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(370719/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(295653/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(46027/125000)⟩,
    ⟨areaIndex (1,4,7),true,(211737/500000)⟩,
    ⟨areaIndex (1,3,5),true,(405369/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(159427/500000)⟩] ++ state143
theorem checked144 : replayFast facts clauses state143 steps144 = some state144 := by decide +kernel

def steps145 : List Step := [.regular ⟨.polynomial 34,[1166,
    133,
    35],⟨areaIndex (4,6,8),true,(77879/250000)⟩⟩,
    .regular ⟨.polynomial 35,[1162,
    64,
    36],⟨areaIndex (5,6,8),true,(17627/50000)⟩⟩,
    .regular ⟨.polynomial 36,[1163,
    14,
    36],⟨areaIndex (5,7,8),true,(3013/8000)⟩⟩,
    .regular ⟨.polynomial 2,[1214,
    1169,
    6],⟨areaIndex (1,4,9),false,(504711/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[1211,
    1165,
    7],⟨areaIndex (1,5,9),false,(611347/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[14,
    1176,
    71,
    1186,
    23],⟨areaIndex (0,4,9),true,(152417/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[1228,
    39,
    11,
    1203,
    1223],⟨areaIndex (2,4,7),true,(103681/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[90,
    1168,
    10,
    9,
    1214],⟨areaIndex (2,8,9),true,(123369/1000000)⟩⟩]
def state145 : List Endpoint := [⟨areaIndex (2,8,9),true,(123369/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(103681/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(152417/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(611347/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(504711/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(3013/8000)⟩,
    ⟨areaIndex (5,6,8),true,(17627/50000)⟩,
    ⟨areaIndex (4,6,8),true,(77879/250000)⟩] ++ state144
theorem checked145 : replayFast facts clauses state144 steps145 = some state145 := by decide +kernel

def steps146 : List Step := [.regular ⟨.polynomial 9,[1220,
    1183,
    38,
    9,
    1176],⟨areaIndex (1,3,8),true,(148769/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[0,
    1175,
    12,
    10,
    1220],⟨areaIndex (3,8,9),true,(2303/20000)⟩⟩,
    .regular ⟨.polynomial 49,[1224,
    1177,
    15,
    1181,
    6],⟨areaIndex (4,5,7),true,(95167/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[15,
    1172,
    14,
    23,
    6],⟨areaIndex (7,8,9),true,(4069/31250)⟩⟩,
    .regular ⟨.polynomial 15,[41,
    1187,
    1209,
    13,
    1207],⟨areaIndex (3,4,7),true,(13409/100000)⟩⟩,
    .regular ⟨.polynomial 16,[40,
    1188,
    1210,
    13,
    1208],⟨areaIndex (3,5,7),true,(70143/500000)⟩⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [13,
    1196] ⟨areaIndex (3,4,6),true,(76377/500000)⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [13,
    1193] ⟨areaIndex (3,5,6),true,(2366/15625)⟩]
def state146 : List Endpoint := [⟨areaIndex (3,5,6),true,(2366/15625)⟩,
    ⟨areaIndex (3,4,6),true,(76377/500000)⟩,
    ⟨areaIndex (3,5,7),true,(70143/500000)⟩,
    ⟨areaIndex (3,4,7),true,(13409/100000)⟩,
    ⟨areaIndex (7,8,9),true,(4069/31250)⟩,
    ⟨areaIndex (4,5,7),true,(95167/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(2303/20000)⟩,
    ⟨areaIndex (1,3,8),true,(148769/1000000)⟩] ++ state145
theorem checked146 : replayFast facts clauses state145 steps146 = some state146 := by decide +kernel

def steps147 : List Step := [.support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [18,
    1194] ⟨areaIndex (2,3,5),true,(2488/15625)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[1261,
    1207,
    33,
    1260,
    26,
    37,
    56],⟨areaIndex (3,6,9),true,(135669/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1262,
    1208,
    34,
    1261,
    26,
    1205,
    15],⟨areaIndex (6,7,8),true,(80931/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[1257,
    1,
    1246,
    1260,
    1264,
    60,
    23],⟨areaIndex (1,6,7),true,(133921/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[1256,
    42,
    1249,
    37,
    30,
    21,
    1195],⟨areaIndex (3,6,8),true,(154681/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[1245,
    1211,
    57,
    223,
    26,
    14,
    10],⟨areaIndex (4,6,7),true,(27807/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[1246,
    1212,
    58,
    224,
    26,
    93,
    34],⟨areaIndex (6,7,9),true,(141297/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[1230,
    1184,
    26,
    88,
    29,
    1201],⟨areaIndex (3,5,9),false,(319081/1000000)⟩⟩]
def state147 : List Endpoint := [⟨areaIndex (3,5,9),false,(319081/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(141297/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(27807/200000)⟩,
    ⟨areaIndex (3,6,8),true,(154681/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(133921/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(80931/500000)⟩,
    ⟨areaIndex (3,6,9),true,(135669/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(2488/15625)⟩] ++ state146
theorem checked147 : replayFast facts clauses state146 steps147 = some state147 := by decide +kernel

def steps148 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[1231,
    1185,
    27,
    89,
    65,
    10,
    1199],⟨areaIndex (3,7,9),true,(107791/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[1207,
    1191,
    15,
    1206,
    36,
    1262,
    83],⟨areaIndex (0,5,9),true,(8051/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1208,
    1192,
    16,
    1207,
    9,
    1219,
    28],⟨areaIndex (2,5,9),true,(154353/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1209,
    1193,
    17,
    1208,
    11,
    95,
    25],⟨areaIndex (5,6,9),true,(2342/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1210,
    1194,
    18,
    1209,
    14,
    17,
    25],⟨areaIndex (5,7,9),true,(153421/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[1270,
    1257,
    8],⟨areaIndex (0,3,8),true,(340681/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[1271,
    1257,
    12],⟨areaIndex (0,3,9),true,(321669/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[1256,
    25,
    1197],⟨areaIndex (0,4,8),true,(338417/1000000)⟩⟩]
def state148 : List Endpoint := [⟨areaIndex (0,4,8),true,(338417/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(321669/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(340681/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(153421/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(2342/15625)⟩,
    ⟨areaIndex (2,5,9),true,(154353/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(8051/40000)⟩,
    ⟨areaIndex (3,7,9),true,(107791/1000000)⟩] ++ state147
theorem checked148 : replayFast facts clauses state147 steps148 = some state148 := by decide +kernel

def steps149 : List Step := [.regular ⟨.polynomial 46,[1257,
    6,
    1193],⟨areaIndex (0,5,8),true,(15491/40000)⟩⟩,
    .regular ⟨.polynomial 47,[1262,
    1261,
    14],⟨areaIndex (0,7,8),true,(173931/500000)⟩⟩,
    .regular ⟨.polynomial 24,[186,
    1252,
    19],⟨areaIndex (1,3,4),true,(198137/500000)⟩⟩,
    .regular ⟨.polynomial 25,[71,
    1253,
    19],⟨areaIndex (1,3,5),true,(40537/100000)⟩⟩,
    .regular ⟨.polynomial 26,[1254,
    1239,
    18],⟨areaIndex (1,3,9),true,(321669/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[189,
    17,
    15],⟨areaIndex (1,4,7),true,(105869/250000)⟩⟩,
    .regular ⟨.polynomial 28,[18,
    1241,
    15],⟨areaIndex (1,7,9),true,(184109/500000)⟩⟩,
    .regular ⟨.polynomial 30,[31,
    1230,
    1205],⟨areaIndex (2,4,8),true,(309369/1000000)⟩⟩]
def state149 : List Endpoint := [⟨areaIndex (2,4,8),true,(309369/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(184109/500000)⟩,
    ⟨areaIndex (1,4,7),true,(105869/250000)⟩,
    ⟨areaIndex (1,3,9),true,(321669/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(40537/100000)⟩,
    ⟨areaIndex (1,3,4),true,(198137/500000)⟩,
    ⟨areaIndex (0,7,8),true,(173931/500000)⟩,
    ⟨areaIndex (0,5,8),true,(15491/40000)⟩] ++ state148
theorem checked149 : replayFast facts clauses state148 steps149 = some state149 := by decide +kernel

def steps150 : List Step := [.regular ⟨.polynomial 31,[32,
    13,
    1201],⟨areaIndex (2,5,8),true,(185361/500000)⟩⟩,
    .regular ⟨.polynomial 32,[31,
    1222,
    1207],⟨areaIndex (3,4,8),true,(6023/20000)⟩⟩,
    .regular ⟨.polynomial 33,[32,
    81,
    1203],⟨areaIndex (3,5,8),true,(314541/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[1204,
    15,
    78],⟨areaIndex (5,6,8),true,(352541/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[1205,
    15,
    32],⟨areaIndex (5,7,8),true,(376629/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[14,
    1216,
    19,
    1226,
    21],⟨areaIndex (0,4,9),true,(76209/500000)⟩⟩,
    .regular ⟨.polynomial 38,[1268,
    33,
    8,
    1243,
    1263],⟨areaIndex (2,4,7),true,(51841/500000)⟩⟩,
    .regular ⟨.polynomial 51,[130,
    1208,
    50,
    6,
    1254],⟨areaIndex (2,8,9),true,(12337/100000)⟩⟩]
def state150 : List Endpoint := [⟨areaIndex (2,8,9),true,(12337/100000)⟩,
    ⟨areaIndex (2,4,7),true,(51841/500000)⟩,
    ⟨areaIndex (0,4,9),true,(76209/500000)⟩,
    ⟨areaIndex (5,7,8),true,(376629/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(352541/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(314541/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(6023/20000)⟩,
    ⟨areaIndex (2,5,8),true,(185361/500000)⟩] ++ state149
theorem checked150 : replayFast facts clauses state149 steps150 = some state150 := by decide +kernel

def steps151 : List Step := [.regular ⟨.polynomial 13,[1252,
    20,
    1251,
    4,
    1257],⟨areaIndex (6,8,9),true,(54827/500000)⟩⟩,
    .regular ⟨.polynomial 14,[10,
    1210,
    52,
    20,
    44],⟨areaIndex (7,8,9),true,(13021/100000)⟩⟩,
    .regular ⟨.polynomial 16,[33,
    1225,
    1247,
    7,
    1245],⟨areaIndex (3,5,7),true,(140287/1000000)⟩⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [12,
    66] ⟨areaIndex (1,7,8),true,(17093/100000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [12,
    1234] ⟨areaIndex (2,3,4),true,(151701/1000000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    1231] ⟨areaIndex (2,3,5),true,(159233/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[1290,
    32,
    1283,
    71,
    24,
    12,
    1229],⟨areaIndex (3,6,8),true,(77341/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[1279,
    1245,
    91,
    257,
    16,
    126,
    26],⟨areaIndex (6,7,9),true,(70649/500000)⟩⟩]
def state151 : List Endpoint := [⟨areaIndex (6,7,9),true,(70649/500000)⟩,
    ⟨areaIndex (3,6,8),true,(77341/500000)⟩,
    ⟨areaIndex (2,3,5),true,(159233/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(151701/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(17093/100000)⟩,
    ⟨areaIndex (3,5,7),true,(140287/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(13021/100000)⟩,
    ⟨areaIndex (6,8,9),true,(54827/500000)⟩] ++ state150
theorem checked151 : replayFast facts clauses state150 steps151 = some state151 := by decide +kernel

def steps152 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[1267,
    1222,
    59,
    147,
    140,
    3,
    1252],⟨areaIndex (2,3,9),true,(4571/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[1268,
    1223,
    60,
    148,
    1279,
    10,
    1244],⟨areaIndex (2,7,9),true,(19307/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[73,
    9,
    1261,
    1262,
    1305,
    26,
    12],⟨areaIndex (0,4,6),true,(72361/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1241,
    1225,
    49,
    1240,
    23,
    1273,
    1267],⟨areaIndex (1,5,9),true,(6393/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1242,
    1226,
    50,
    1241,
    6,
    1253,
    19],⟨areaIndex (2,5,9),true,(77177/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1243,
    1227,
    51,
    1242,
    10,
    50,
    16],⟨areaIndex (5,7,9),true,(76711/500000)⟩⟩,
    .regular ⟨.polynomial 44,[1303,
    1290,
    7],⟨areaIndex (0,3,8),true,(170341/500000)⟩⟩,
    .regular ⟨.polynomial 45,[1288,
    17,
    1229],⟨areaIndex (0,4,8),true,(169209/500000)⟩⟩]
def state152 : List Endpoint := [⟨areaIndex (0,4,8),true,(169209/500000)⟩,
    ⟨areaIndex (0,3,8),true,(170341/500000)⟩,
    ⟨areaIndex (5,7,9),true,(76711/500000)⟩,
    ⟨areaIndex (2,5,9),true,(77177/500000)⟩,
    ⟨areaIndex (1,5,9),true,(6393/25000)⟩,
    ⟨areaIndex (0,4,6),true,(72361/500000)⟩,
    ⟨areaIndex (2,7,9),true,(19307/200000)⟩,
    ⟨areaIndex (2,3,9),true,(4571/40000)⟩] ++ state151
theorem checked152 : replayFast facts clauses state151 steps152 = some state152 := by decide +kernel

def steps153 : List Step := [.regular ⟨.polynomial 28,[44,
    1267,
    8],⟨areaIndex (1,7,9),true,(368219/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[1269,
    1268,
    16],⟨areaIndex (1,8,9),true,(147827/500000)⟩⟩,
    .regular ⟨.polynomial 31,[18,
    5,
    1227],⟨areaIndex (2,5,8),true,(92681/250000)⟩⟩,
    .regular ⟨.polynomial 34,[1233,
    200,
    18],⟨areaIndex (4,6,8),true,(311517/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[1229,
    40,
    19],⟨areaIndex (5,6,8),true,(176271/500000)⟩⟩,
    .regular ⟨.polynomial 36,[1230,
    7,
    19],⟨areaIndex (5,7,8),true,(47079/125000)⟩⟩,
    .regular ⟨.polynomial 2,[1281,
    1236,
    4],⟨areaIndex (1,4,9),false,(50471/100000)⟩⟩,
    .regular ⟨.polynomial 3,[1278,
    1232,
    5],⟨areaIndex (1,5,9),false,(305673/500000)⟩⟩]
def state153 : List Endpoint := [⟨areaIndex (1,5,9),false,(305673/500000)⟩,
    ⟨areaIndex (1,4,9),false,(50471/100000)⟩,
    ⟨areaIndex (5,7,8),true,(47079/125000)⟩,
    ⟨areaIndex (5,6,8),true,(176271/500000)⟩,
    ⟨areaIndex (4,6,8),true,(311517/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(92681/250000)⟩,
    ⟨areaIndex (1,8,9),true,(147827/500000)⟩,
    ⟨areaIndex (1,7,9),true,(368219/1000000)⟩] ++ state152
theorem checked153 : replayFast facts clauses state152 steps153 = some state153 := by decide +kernel

def steps154 : List Step := [.regular ⟨.polynomial 51,[155,
    1233,
    6,
    5,
    1279],⟨areaIndex (2,8,9),true,(123371/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[36,
    1244,
    13,
    1254,
    2],⟨areaIndex (3,5,9),true,(13299/125000)⟩⟩,
    .regular ⟨.polynomial 9,[1286,
    1249,
    22,
    32,
    1242],⟨areaIndex (1,3,8),true,(148771/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[0,
    1241,
    9,
    33,
    1286],⟨areaIndex (3,8,9),true,(115151/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[1290,
    1243,
    38,
    1247,
    5],⟨areaIndex (4,5,7),true,(1487/15625)⟩⟩,
    .regular ⟨.polynomial 14,[12,
    1238,
    11,
    15,
    5],⟨areaIndex (7,8,9),true,(130211/1000000)⟩⟩,
    .support 42 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [9,
    1256] ⟨areaIndex (3,5,6),true,(6057/40000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    1257] ⟨areaIndex (2,3,5),true,(79617/500000)⟩]
def state154 : List Endpoint := [⟨areaIndex (2,3,5),true,(79617/500000)⟩,
    ⟨areaIndex (3,5,6),true,(6057/40000)⟩,
    ⟨areaIndex (7,8,9),true,(130211/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(1487/15625)⟩,
    ⟨areaIndex (3,8,9),true,(115151/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(148771/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(13299/125000)⟩,
    ⟨areaIndex (2,8,9),true,(123371/1000000)⟩] ++ state153
theorem checked154 : replayFast facts clauses state153 steps154 = some state154 := by decide +kernel

def steps155 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[1324,
    1270,
    96,
    1323,
    49,
    23,
    6],⟨areaIndex (3,6,9),true,(13567/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1325,
    1271,
    97,
    1324,
    47,
    1268,
    11],⟨areaIndex (6,7,8),true,(161863/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[1306,
    1272,
    118,
    284,
    44,
    35,
    5],⟨areaIndex (4,6,7),true,(34759/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[1307,
    1273,
    119,
    285,
    18,
    25,
    21],⟨areaIndex (6,7,9),true,(141299/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1266,
    1250,
    8,
    1265,
    33,
    7,
    14],⟨areaIndex (5,7,9),true,(153423/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[101,
    1326,
    6],⟨areaIndex (0,3,5),true,(202863/500000)⟩⟩,
    .regular ⟨.polynomial 22,[1327,
    1313,
    5],⟨areaIndex (0,3,9),true,(32167/100000)⟩⟩,
    .regular ⟨.polynomial 47,[1316,
    1315,
    5],⟨areaIndex (0,7,8),true,(347863/1000000)⟩⟩]
def state155 : List Endpoint := [⟨areaIndex (0,7,8),true,(347863/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(32167/100000)⟩,
    ⟨areaIndex (0,3,5),true,(202863/500000)⟩,
    ⟨areaIndex (5,7,9),true,(153423/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(141299/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(34759/250000)⟩,
    ⟨areaIndex (6,7,8),true,(161863/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(13567/100000)⟩] ++ state154
theorem checked155 : replayFast facts clauses state154 steps155 = some state155 := by decide +kernel

def steps156 : List Step := [.regular ⟨.polynomial 25,[124,
    1306,
    9],⟨areaIndex (1,3,5),true,(405371/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[1307,
    1292,
    8],⟨areaIndex (1,3,9),true,(32167/100000)⟩⟩,
    .regular ⟨.polynomial 27,[242,
    70,
    7],⟨areaIndex (1,4,7),true,(423477/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[71,
    1294,
    7],⟨areaIndex (1,7,9),true,(18411/50000)⟩⟩,
    .regular ⟨.polynomial 30,[19,
    1283,
    1258],⟨areaIndex (2,4,8),true,(309371/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[20,
    32,
    1254],⟨areaIndex (2,5,8),true,(14829/40000)⟩⟩,
    .regular ⟨.polynomial 32,[18,
    1275,
    1260],⟨areaIndex (3,4,8),true,(301151/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[19,
    21,
    1256],⟨areaIndex (3,5,8),true,(314543/1000000)⟩⟩]
def state156 : List Endpoint := [⟨areaIndex (3,5,8),true,(314543/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(301151/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(14829/40000)⟩,
    ⟨areaIndex (2,4,8),true,(309371/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(18411/50000)⟩,
    ⟨areaIndex (1,4,7),true,(423477/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(32167/100000)⟩,
    ⟨areaIndex (1,3,5),true,(405371/1000000)⟩] ++ state155
theorem checked156 : replayFast facts clauses state155 steps156 = some state156 := by decide +kernel

def steps157 : List Step := [.regular ⟨.polynomial 36,[1257,
    11,
    18],⟨areaIndex (5,7,8),true,(188317/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1319,
    72,
    5,
    1294,
    1282],⟨areaIndex (1,3,7),true,(25431/250000)⟩⟩,
    .regular ⟨.polynomial 15,[45,
    1273,
    1295,
    3,
    1293],⟨areaIndex (3,4,7),true,(33523/250000)⟩⟩,
    .regular ⟨.polynomial 16,[19,
    1274,
    1296,
    3,
    1294],⟨areaIndex (3,5,7),true,(2192/15625)⟩⟩,
    .support 19 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [8,
    115] ⟨areaIndex (1,7,8),true,(170931/1000000)⟩,
    .support 41 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [8,
    1283] ⟨areaIndex (2,3,4),true,(75851/500000)⟩,
    .support 43 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [8,
    1280] ⟨areaIndex (2,3,5),true,(31847/200000)⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[1310,
    1264,
    37,
    43,
    5,
    3,
    1278],⟨areaIndex (3,7,9),true,(6737/62500)⟩⟩]
def state157 : List Endpoint := [⟨areaIndex (3,7,9),true,(6737/62500)⟩,
    ⟨areaIndex (2,3,5),true,(31847/200000)⟩,
    ⟨areaIndex (2,3,4),true,(75851/500000)⟩,
    ⟨areaIndex (1,7,8),true,(170931/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(2192/15625)⟩,
    ⟨areaIndex (3,4,7),true,(33523/250000)⟩,
    ⟨areaIndex (1,3,7),true,(25431/250000)⟩,
    ⟨areaIndex (5,7,8),true,(188317/500000)⟩] ++ state156
theorem checked157 : replayFast facts clauses state156 steps157 = some state157 := by decide +kernel

def bounds : List Endpoint := state157

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage43Coordinates.final_holds S ht hg
  have hs := Context16.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed88 S ht hg hbox hs,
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
      clause49_holds S hs,
      clause50_holds S hs,
      clause51_holds S hs,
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
  have h87 := replayFast_sound hs S.domain.area_vars hc h86 checked86
  have h88 := replayFast_sound hs S.domain.area_vars hc h87 checked87
  have h89 := replayFast_sound hs S.domain.area_vars hc h88 checked88
  have h90 := replayFast_sound hs S.domain.area_vars hc h89 checked89
  have h91 := replayFast_sound hs S.domain.area_vars hc h90 checked90
  have h92 := replayFast_sound hs S.domain.area_vars hc h91 checked91
  have h93 := replayFast_sound hs S.domain.area_vars hc h92 checked92
  have h94 := replayFast_sound hs S.domain.area_vars hc h93 checked93
  have h95 := replayFast_sound hs S.domain.area_vars hc h94 checked94
  have h96 := replayFast_sound hs S.domain.area_vars hc h95 checked95
  have h97 := replayFast_sound hs S.domain.area_vars hc h96 checked96
  have h98 := replayFast_sound hs S.domain.area_vars hc h97 checked97
  have h99 := replayFast_sound hs S.domain.area_vars hc h98 checked98
  have h100 := replayFast_sound hs S.domain.area_vars hc h99 checked99
  have h101 := replayFast_sound hs S.domain.area_vars hc h100 checked100
  have h102 := replayFast_sound hs S.domain.area_vars hc h101 checked101
  have h103 := replayFast_sound hs S.domain.area_vars hc h102 checked102
  have h104 := replayFast_sound hs S.domain.area_vars hc h103 checked103
  have h105 := replayFast_sound hs S.domain.area_vars hc h104 checked104
  have h106 := replayFast_sound hs S.domain.area_vars hc h105 checked105
  have h107 := replayFast_sound hs S.domain.area_vars hc h106 checked106
  have h108 := replayFast_sound hs S.domain.area_vars hc h107 checked107
  have h109 := replayFast_sound hs S.domain.area_vars hc h108 checked108
  have h110 := replayFast_sound hs S.domain.area_vars hc h109 checked109
  have h111 := replayFast_sound hs S.domain.area_vars hc h110 checked110
  have h112 := replayFast_sound hs S.domain.area_vars hc h111 checked111
  have h113 := replayFast_sound hs S.domain.area_vars hc h112 checked112
  have h114 := replayFast_sound hs S.domain.area_vars hc h113 checked113
  have h115 := replayFast_sound hs S.domain.area_vars hc h114 checked114
  have h116 := replayFast_sound hs S.domain.area_vars hc h115 checked115
  have h117 := replayFast_sound hs S.domain.area_vars hc h116 checked116
  have h118 := replayFast_sound hs S.domain.area_vars hc h117 checked117
  have h119 := replayFast_sound hs S.domain.area_vars hc h118 checked118
  have h120 := replayFast_sound hs S.domain.area_vars hc h119 checked119
  have h121 := replayFast_sound hs S.domain.area_vars hc h120 checked120
  have h122 := replayFast_sound hs S.domain.area_vars hc h121 checked121
  have h123 := replayFast_sound hs S.domain.area_vars hc h122 checked122
  have h124 := replayFast_sound hs S.domain.area_vars hc h123 checked123
  have h125 := replayFast_sound hs S.domain.area_vars hc h124 checked124
  have h126 := replayFast_sound hs S.domain.area_vars hc h125 checked125
  have h127 := replayFast_sound hs S.domain.area_vars hc h126 checked126
  have h128 := replayFast_sound hs S.domain.area_vars hc h127 checked127
  have h129 := replayFast_sound hs S.domain.area_vars hc h128 checked128
  have h130 := replayFast_sound hs S.domain.area_vars hc h129 checked129
  have h131 := replayFast_sound hs S.domain.area_vars hc h130 checked130
  have h132 := replayFast_sound hs S.domain.area_vars hc h131 checked131
  have h133 := replayFast_sound hs S.domain.area_vars hc h132 checked132
  have h134 := replayFast_sound hs S.domain.area_vars hc h133 checked133
  have h135 := replayFast_sound hs S.domain.area_vars hc h134 checked134
  have h136 := replayFast_sound hs S.domain.area_vars hc h135 checked135
  have h137 := replayFast_sound hs S.domain.area_vars hc h136 checked136
  have h138 := replayFast_sound hs S.domain.area_vars hc h137 checked137
  have h139 := replayFast_sound hs S.domain.area_vars hc h138 checked138
  have h140 := replayFast_sound hs S.domain.area_vars hc h139 checked139
  have h141 := replayFast_sound hs S.domain.area_vars hc h140 checked140
  have h142 := replayFast_sound hs S.domain.area_vars hc h141 checked141
  have h143 := replayFast_sound hs S.domain.area_vars hc h142 checked142
  have h144 := replayFast_sound hs S.domain.area_vars hc h143 checked143
  have h145 := replayFast_sound hs S.domain.area_vars hc h144 checked144
  have h146 := replayFast_sound hs S.domain.area_vars hc h145 checked145
  have h147 := replayFast_sound hs S.domain.area_vars hc h146 checked146
  have h148 := replayFast_sound hs S.domain.area_vars hc h147 checked147
  have h149 := replayFast_sound hs S.domain.area_vars hc h148 checked148
  have h150 := replayFast_sound hs S.domain.area_vars hc h149 checked149
  have h151 := replayFast_sound hs S.domain.area_vars hc h150 checked150
  have h152 := replayFast_sound hs S.domain.area_vars hc h151 checked151
  have h153 := replayFast_sound hs S.domain.area_vars hc h152 checked152
  have h154 := replayFast_sound hs S.domain.area_vars hc h153 checked153
  have h155 := replayFast_sound hs S.domain.area_vars hc h154 checked154
  have h156 := replayFast_sound hs S.domain.area_vars hc h155 checked155
  have h157 := replayFast_sound hs S.domain.area_vars hc h156 checked156
  have h158 := replayFast_sound hs S.domain.area_vars hc h157 checked157
  exact h158

theorem bound2006 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,8),true,(74007/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2086 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,6),true,(80473/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2114 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,6),true,(161301/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2120 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),false,(274057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2140 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,9),true,(159427/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2199 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,9),true,(2342/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2208 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,8),true,(15491/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2211 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,4),true,(198137/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2239 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,6,8),true,(77341/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2241 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,9),true,(4571/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2242 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,7,9),true,(19307/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2243 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,6),true,(72361/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2244 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,9),true,(6393/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2250 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,8),true,(170341/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2252 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,8),true,(169209/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2255 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),true,(147827/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2258 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,6,8),true,(311517/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2260 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,8),true,(176271/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2276 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,6,7),true,(34759/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2289 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,9),true,(153423/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2292 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,5),true,(202863/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2293 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,9),true,(32167/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2295 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,7,8),true,(347863/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2297 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,5),true,(405371/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2298 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,9),true,(32167/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2299 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,7),true,(423477/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2300 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,9),true,(18411/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2301 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,4,8),true,(309371/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2302 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,5,8),true,(14829/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2303 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,8),true,(301151/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2304 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,5,8),true,(314543/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2306 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,8),true,(188317/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2308 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,7),true,(33523/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2311 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,8),true,(170931/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2312 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,4),true,(75851/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2313 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,5),true,(31847/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2314 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,7,9),true,(6737/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage43Areas
