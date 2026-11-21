module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage11Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage13Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 13 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage13Areas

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
local notation "facts" => Context7.facts

theorem previous11 (hg : AllHold (SFact.Holds W) Context7.given) :
    AllHold (SFact.Holds W) Context5.given := by
  have hn : Context5.given.all (Context7.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(288579/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (288579/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),false,(3454639413/6250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,7) true false [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8])] (3454639413/6250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(314727/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage11Areas.bound24 S ht (previous11 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(333667/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (333667/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),false,(50766102247/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,5) true false [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((1),[])] (50766102247/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(56223/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage11Areas.bound166 S ht (previous11 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),false,(91823817747/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,9) false false [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1),[]),
    ((-1),[3,12])] (91823817747/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(19391/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage11Areas.bound218 S ht (previous11 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given)
    (hbox : Box.Holds Stage13Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(94601/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage11Areas.bound226 S ht (previous11 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,8),true,(94601/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(19391/200000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),false,(91823817747/250000000000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(93/1000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,6),true,(56223/500000)⟩,
    ⟨areaIndex (3,4,5),false,(50766102247/125000000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,4),false,(333667/500000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,2,7),true,(314727/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(279/1000)⟩,
    ⟨areaIndex (0,1,7),false,(3454639413/6250000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(288579/500000)⟩]

def relation0 : Relation := .fan (1,3,4) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def terms1 : SignedPoly := [((1),[(1,3,4),
    (0,1,3)]),
    ((-1023/1000),[(1,3,4)]),
    ((1023/1000),[(0,3,4)])]
def clause1 : Clause := [(terms1.index facts).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation2 : Relation := .affine (0,2,5,6)
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .affine (1,3,4,6)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨4,1,3,5,9⟩
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨4,1,3,8,9⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2,
    clause3,
    clause4,
    clause5]

def steps0 : List Step := [.regular ⟨.polynomial 0,[16,
    9,
    14],⟨areaIndex (1,3,4),true,(149223/500000)⟩⟩,
    .support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [0,
    29] ⟨areaIndex (0,3,4),true,(32517/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[27,
    15,
    21,
    28,
    0,
    1,
    10],⟨areaIndex (3,4,6),true,(133803/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[21,
    15,
    17,
    20,
    30,
    27,
    24],⟨areaIndex (0,5,6),true,(118921/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[0,
    27,
    15],⟨areaIndex (0,2,5),true,(304921/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[19,
    21,
    2],⟨areaIndex (1,3,4),true,(319803/1000000)⟩⟩,
    .support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [0,
    34] ⟨areaIndex (0,3,4),true,(223/1600)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[32,
    20,
    26,
    33,
    0,
    1,
    15],⟨areaIndex (3,4,6),true,(69481/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,6),true,(69481/500000)⟩,
    ⟨areaIndex (0,3,4),true,(223/1600)⟩,
    ⟨areaIndex (1,3,4),true,(319803/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(304921/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(118921/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(133803/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(32517/250000)⟩,
    ⟨areaIndex (1,3,4),true,(149223/500000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[26,
    20,
    22,
    25,
    35,
    3,
    29],⟨areaIndex (0,5,6),true,(122533/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[0,
    32,
    20],⟨areaIndex (0,2,5),true,(308533/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[24,
    26,
    2],⟨areaIndex (1,3,4),true,(162481/500000)⟩⟩,
    .support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [0,
    39] ⟨areaIndex (0,3,4),true,(17703/125000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[37,
    25,
    31,
    38,
    0,
    1,
    20],⟨areaIndex (3,4,6),true,(140209/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[31,
    25,
    27,
    30,
    40,
    3,
    34],⟨areaIndex (0,5,6),true,(30759/250000)⟩⟩,
    .regular ⟨.polynomial 2,[0,
    37,
    25],⟨areaIndex (0,2,5),true,(77259/250000)⟩⟩,
    .regular ⟨.polynomial 3,[29,
    31,
    2],⟨areaIndex (1,3,4),true,(326209/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,3,4),true,(326209/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(77259/250000)⟩,
    ⟨areaIndex (0,5,6),true,(30759/250000)⟩,
    ⟨areaIndex (3,4,6),true,(140209/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(17703/125000)⟩,
    ⟨areaIndex (1,3,4),true,(162481/500000)⟩,
    ⟨areaIndex (0,2,5),true,(308533/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(122533/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [0,
    44] ⟨areaIndex (0,3,4),true,(142167/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[42,
    30,
    36,
    43,
    0,
    1,
    25],⟨areaIndex (3,4,6),true,(14051/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[36,
    30,
    32,
    35,
    45,
    3,
    39],⟨areaIndex (0,5,6),true,(61553/500000)⟩⟩,
    .regular ⟨.polynomial 2,[0,
    42,
    30],⟨areaIndex (0,2,5),true,(154553/500000)⟩⟩,
    .regular ⟨.polynomial 3,[34,
    36,
    2],⟨areaIndex (1,3,4),true,(32651/100000)⟩⟩,
    .support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [0,
    49] ⟨areaIndex (0,3,4),true,(71149/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[47,
    35,
    41,
    48,
    0,
    1,
    30],⟨areaIndex (3,4,6),true,(140583/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[41,
    35,
    37,
    40,
    50,
    3,
    44],⟨areaIndex (0,5,6),true,(30779/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,5,6),true,(30779/250000)⟩,
    ⟨areaIndex (3,4,6),true,(140583/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(71149/500000)⟩,
    ⟨areaIndex (1,3,4),true,(32651/100000)⟩,
    ⟨areaIndex (0,2,5),true,(154553/500000)⟩,
    ⟨areaIndex (0,5,6),true,(61553/500000)⟩,
    ⟨areaIndex (3,4,6),true,(14051/100000)⟩,
    ⟨areaIndex (0,3,4),true,(142167/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 2,[0,
    47,
    35],⟨areaIndex (0,2,5),true,(77279/250000)⟩⟩,
    .regular ⟨.polynomial 3,[39,
    41,
    2],⟨areaIndex (1,3,4),true,(326583/1000000)⟩⟩,
    .support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [0,
    54] ⟨areaIndex (0,3,4),true,(14233/100000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[52,
    40,
    46,
    53,
    0,
    1,
    35],⟨areaIndex (3,4,6),true,(703/5000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[46,
    40,
    42,
    45,
    55,
    3,
    49],⟨areaIndex (0,5,6),true,(61559/500000)⟩⟩,
    .regular ⟨.polynomial 2,[0,
    52,
    40],⟨areaIndex (0,2,5),true,(154559/500000)⟩⟩,
    .regular ⟨.polynomial 3,[44,
    46,
    2],⟨areaIndex (1,3,4),true,(1633/5000)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    35,
    46,
    37,
    41],⟨areaIndex (1,4,9),true,(24021/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,4,9),true,(24021/250000)⟩,
    ⟨areaIndex (1,3,4),true,(1633/5000)⟩,
    ⟨areaIndex (0,2,5),true,(154559/500000)⟩,
    ⟨areaIndex (0,5,6),true,(61559/500000)⟩,
    ⟨areaIndex (3,4,6),true,(703/5000)⟩,
    ⟨areaIndex (0,3,4),true,(14233/100000)⟩,
    ⟨areaIndex (1,3,4),true,(326583/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(77279/250000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 5,[1,
    34,
    0,
    39,
    37],⟨areaIndex (1,4,8),true,(6689/62500)⟩⟩,
    .support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [2,
    61] ⟨areaIndex (0,3,4),true,(71169/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[59,
    47,
    53,
    60,
    0,
    3,
    42],⟨areaIndex (3,4,6),true,(35151/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,8,true⟩,[60,
    48,
    54,
    61,
    55,
    2,
    38],⟨areaIndex (4,6,8),true,(95359/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[50,
    52,
    1],⟨areaIndex (1,3,4),true,(81651/250000)⟩⟩,
    .support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [0,
    65] ⟨areaIndex (0,3,4),true,(142339/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[63,
    51,
    57,
    64,
    0,
    1,
    46],⟨areaIndex (3,4,6),true,(28121/200000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    55,
    0],⟨areaIndex (1,3,4),true,(65321/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,3,4),true,(65321/200000)⟩,
    ⟨areaIndex (3,4,6),true,(28121/200000)⟩,
    ⟨areaIndex (0,3,4),true,(142339/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(81651/250000)⟩,
    ⟨areaIndex (4,6,8),true,(95359/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(35151/250000)⟩,
    ⟨areaIndex (0,3,4),true,(71169/500000)⟩,
    ⟨areaIndex (1,4,8),true,(6689/62500)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.support 1 ⟨areaIndex (1,3,4),areaIndex (0,1,3),areaIndex (0,3,4),(1023/1000)⟩ [0,
    68] ⟨areaIndex (0,3,4),true,(7117/50000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,4,false⟩,[66,
    54,
    60,
    67,
    0,
    1,
    49],⟨areaIndex (3,4,6),true,(70303/500000)⟩⟩,
    .regular ⟨.polynomial 3,[56,
    58,
    0],⟨areaIndex (1,3,4),true,(163303/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,3,4),true,(163303/500000)⟩,
    ⟨areaIndex (3,4,6),true,(70303/500000)⟩,
    ⟨areaIndex (0,3,4),true,(7117/50000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def bounds : List Endpoint := state5

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage13Coordinates.final_holds S ht hg
  have hs := Context7.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed28 S ht hg hbox hs,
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
      List.forall_mem_nil _⟩
  have h1 := replayFast_sound hs S.domain.area_vars hc h0 checked0
  have h2 := replayFast_sound hs S.domain.area_vars hc h1 checked1
  have h3 := replayFast_sound hs S.domain.area_vars hc h2 checked2
  have h4 := replayFast_sound hs S.domain.area_vars hc h3 checked3
  have h5 := replayFast_sound hs S.domain.area_vars hc h4 checked4
  have h6 := replayFast_sound hs S.domain.area_vars hc h5 checked5
  exact h6

theorem bound24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (0,2,7),true,(314727/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound220 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (5,6,9),true,(19391/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound228 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (6,7,8),true,(94601/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound359 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (0,2,5),true,(154559/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound374 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (4,6,8),true,(95359/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound399 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context7.given) :
    (⟨areaIndex (1,3,4),true,(163303/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage13Areas
