module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage100Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage101Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 101 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage101Areas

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
local notation "facts" => Context33.facts

theorem previous100 (hg : AllHold (SFact.Holds W) Context33.given) :
    AllHold (SFact.Holds W) Context32.given := by
  have hn : Context32.given.all (Context33.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound20 S ht (previous100 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (42777810527/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(108411/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound24 S ht (previous100 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,9)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound36 S ht (previous100 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(22363/50000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (22363/50000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound52 S ht (previous100 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound66 S ht (previous100 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(724653/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (724653/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound68 S ht (previous100 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),false,(2494528247/6250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,3) true false [((1),[2,3]),
    ((-1),[1,3])] (2494528247/6250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(14429/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound78 S ht (previous100 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(117796954281/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (117796954281/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(308327/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound86 S ht (previous100 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(19956226851/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (19956226851/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(612461448873/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (612461448873/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(892377/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (892377/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),false,(107922055227/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,9) true false [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9])] (107922055227/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93519/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound140 S ht (previous100 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(18721/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound186 S ht (previous100 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(95971/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound188 S ht (previous100 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(61177/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound204 S ht (previous100 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound228 S ht (previous100 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage101Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage100Areas.bound230 S ht (previous100 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,9),true,(61123/500000)⟩,
    ⟨areaIndex (6,7,8),true,(61123/500000)⟩,
    ⟨areaIndex (5,7,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),true,(93/1000)⟩,
    ⟨areaIndex (4,6,7),true,(61177/500000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(95971/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(18721/200000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,6,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93519/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),false,(107922055227/125000000000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,4,7),false,(892377/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,8),false,(612461448873/1000000000000)⟩,
    ⟨areaIndex (1,3,7),false,(19956226851/50000000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,4),true,(308327/1000000)⟩,
    ⟨areaIndex (1,2,8),false,(117796954281/200000000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(14429/125000)⟩,
    ⟨areaIndex (1,2,3),false,(2494528247/6250000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(154123/500000)⟩,
    ⟨areaIndex (0,7,8),false,(724653/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(154123/500000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(61123/500000)⟩,
    ⟨areaIndex (0,4,8),true,(93/1000)⟩,
    ⟨areaIndex (0,3,7),false,(22363/50000)⟩,
    ⟨areaIndex (0,3,7),true,(154123/500000)⟩,
    ⟨areaIndex (0,2,9),true,(279/1000)⟩,
    ⟨areaIndex (0,2,7),true,(108411/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩,
    ⟨areaIndex (0,2,5),true,(154123/500000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,1,9),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (1,2,8) 6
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

def relation5 : Relation := .plucker ⟨7,1,2,3,8⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨7,1,2,3,9⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def terms7 : SignedPoly := [((1),[(1,2,8),
    (1,3,8)]),
    ((-1023/1000),[(1,2,8)]),
    ((1023/1000),[(1,2,3)])]
def clause7 : Clause := [(terms7.index facts).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation8 : Relation := .affine (0,2,4,6)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .affine (0,2,5,6)
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .affine (0,2,6,9)
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .affine (0,4,6,7)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .affine (0,6,7,8)
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .affine (0,6,7,9)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (1,2,6,8)
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .affine (1,3,6,8)
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def relation16 : Relation := .affine (1,3,6,9)
def clause16 : Clause := [(relation16.index facts false).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel)

def relation17 : Relation := .affine (1,6,7,8)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (1,6,7,9)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .plucker ⟨3,1,2,4,7⟩
def clause19 : Clause := [(relation19.index facts false).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel)

def relation20 : Relation := .plucker ⟨3,1,2,7,8⟩
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (1,2,4,6)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .plucker ⟨7,0,2,3,9⟩
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .plucker ⟨2,1,3,4,7⟩
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .plucker ⟨2,1,3,7,8⟩
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .plucker ⟨7,0,2,3,4⟩
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (1,2,6,9)
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .affine (1,4,6,7)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .plucker ⟨3,1,2,7,9⟩
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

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
    clause28]

def steps0 : List Step := [.regular ⟨.polynomial 0,[31,
    14,
    21],⟨areaIndex (1,2,8),true,(37679/125000)⟩⟩,
    .regular ⟨.polynomial 1,[28,
    11,
    22],⟨areaIndex (1,3,8),true,(55921/200000)⟩⟩,
    .regular ⟨.polynomial 2,[29,
    11,
    22],⟨areaIndex (1,3,9),true,(281971/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[25,
    4,
    24],⟨areaIndex (1,7,8),true,(154123/500000)⟩⟩,
    .regular ⟨.polynomial 4,[26,
    4,
    24],⟨areaIndex (1,7,9),true,(154123/500000)⟩⟩,
    .regular ⟨.polynomial 5,[35,
    13,
    1,
    23,
    31],⟨areaIndex (2,7,8),true,(46747/500000)⟩⟩,
    .regular ⟨.polynomial 6,[36,
    13,
    1,
    24,
    32],⟨areaIndex (2,7,9),true,(46747/500000)⟩⟩,
    .support 7 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [6,
    32] ⟨areaIndex (1,2,3),true,(120967/1000000)⟩]
def state0 : List Endpoint := [⟨areaIndex (1,2,3),true,(120967/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(46747/500000)⟩,
    ⟨areaIndex (2,7,8),true,(46747/500000)⟩,
    ⟨areaIndex (1,7,9),true,(154123/500000)⟩,
    ⟨areaIndex (1,7,8),true,(154123/500000)⟩,
    ⟨areaIndex (1,3,9),true,(281971/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(55921/200000)⟩,
    ⟨areaIndex (1,2,8),true,(37679/125000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[55,
    23,
    48,
    54,
    44,
    2,
    11],⟨areaIndex (6,7,8),true,(24467/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[56,
    24,
    49,
    55,
    43,
    2,
    11],⟨areaIndex (6,7,9),true,(24467/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,1,2,false⟩,[45,
    1,
    47,
    48,
    63,
    40,
    9],⟨areaIndex (1,2,6),true,(119749/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[40,
    25,
    32,
    0,
    63,
    60,
    52],⟨areaIndex (0,4,6),true,(122369/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[41,
    26,
    33,
    1,
    63,
    60,
    51],⟨areaIndex (0,5,6),true,(126987/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,9,true⟩,[42,
    27,
    34,
    2,
    63,
    57,
    46],⟨areaIndex (0,6,9),true,(122369/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[37,
    18,
    36,
    38,
    11,
    25,
    21],⟨areaIndex (3,6,9),true,(118909/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,3,8,false⟩,[34,
    5,
    35,
    37,
    13,
    23,
    21],⟨areaIndex (3,6,8),true,(1493/12500)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,6,8),true,(1493/12500)⟩,
    ⟨areaIndex (3,6,9),true,(118909/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(122369/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(126987/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(122369/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(119749/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(24467/200000)⟩,
    ⟨areaIndex (6,7,8),true,(24467/200000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 8,[4,
    62,
    33],⟨areaIndex (0,2,4),true,(308369/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[4,
    63,
    32],⟨areaIndex (0,2,5),true,(312987/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[64,
    4,
    31],⟨areaIndex (0,2,9),true,(308369/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[7,
    57,
    23],⟨areaIndex (0,4,7),true,(337723/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[58,
    57,
    11],⟨areaIndex (0,7,8),true,(61667/200000)⟩⟩,
    .regular ⟨.polynomial 13,[59,
    7,
    11],⟨areaIndex (0,7,9),true,(42213/125000)⟩⟩,
    .regular ⟨.polynomial 14,[11,
    43,
    36],⟨areaIndex (1,2,8),true,(305749/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[50,
    44,
    7],⟨areaIndex (1,3,8),true,(1909/6250)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,3,8),true,(1909/6250)⟩,
    ⟨areaIndex (1,2,8),true,(305749/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(42213/125000)⟩,
    ⟨areaIndex (0,7,8),true,(61667/200000)⟩,
    ⟨areaIndex (0,4,7),true,(337723/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(308369/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(312987/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(308369/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 16,[51,
    44,
    9],⟨areaIndex (1,3,9),true,(304909/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[47,
    46,
    16],⟨areaIndex (1,7,8),true,(61667/200000)⟩⟩,
    .regular ⟨.polynomial 18,[48,
    46,
    16],⟨areaIndex (1,7,9),true,(61667/200000)⟩⟩,
    .regular ⟨.polynomial 19,[19,
    39,
    55,
    45,
    53],⟨areaIndex (2,3,4),true,(100029/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[20,
    36,
    4,
    46,
    54],⟨areaIndex (2,3,8),true,(99357/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[59,
    37,
    3,
    47,
    55],⟨areaIndex (2,7,8),true,(18703/200000)⟩⟩,
    .regular ⟨.polynomial 6,[60,
    37,
    3,
    48,
    56],⟨areaIndex (2,7,9),true,(18703/200000)⟩⟩,
    .support 7 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [8,
    56] ⟨areaIndex (1,2,3),true,(122699/1000000)⟩]
def state3 : List Endpoint := [⟨areaIndex (1,2,3),true,(122699/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(18703/200000)⟩,
    ⟨areaIndex (2,7,8),true,(18703/200000)⟩,
    ⟨areaIndex (2,3,8),true,(99357/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(100029/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(61667/200000)⟩,
    ⟨areaIndex (1,7,8),true,(61667/200000)⟩,
    ⟨areaIndex (1,3,9),true,(304909/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[79,
    47,
    19,
    78,
    12,
    48,
    37],⟨areaIndex (4,6,7),true,(31587/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[80,
    48,
    20,
    79,
    12,
    3,
    36],⟨areaIndex (6,7,8),true,(61177/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[81,
    49,
    21,
    80,
    12,
    3,
    36],⟨areaIndex (6,7,9),true,(25269/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,1,2,false⟩,[70,
    1,
    72,
    73,
    88,
    65,
    12],⟨areaIndex (1,2,6),true,(120303/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[65,
    50,
    57,
    0,
    88,
    19,
    77],⟨areaIndex (0,4,6),true,(63503/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[66,
    51,
    58,
    1,
    88,
    19,
    76],⟨areaIndex (0,5,6),true,(25547/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,9,true⟩,[67,
    52,
    59,
    2,
    88,
    19,
    71],⟨areaIndex (0,6,9),true,(63503/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[62,
    6,
    61,
    63,
    14,
    50,
    46],⟨areaIndex (3,6,9),true,(123003/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,6,9),true,(123003/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(63503/500000)⟩,
    ⟨areaIndex (0,5,6),true,(25547/200000)⟩,
    ⟨areaIndex (0,4,6),true,(63503/500000)⟩,
    ⟨areaIndex (1,2,6),true,(120303/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(25269/200000)⟩,
    ⟨areaIndex (6,7,8),true,(61177/500000)⟩,
    ⟨areaIndex (4,6,7),true,(31587/250000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(1,7,9),6,3,8,false⟩,[59,
    5,
    60,
    62,
    16,
    48,
    46],⟨areaIndex (3,6,8),true,(15511/125000)⟩⟩,
    .regular ⟨.polynomial 8,[4,
    87,
    58],⟨areaIndex (0,2,4),true,(156503/500000)⟩⟩,
    .regular ⟨.polynomial 9,[4,
    88,
    57],⟨areaIndex (0,2,5),true,(62747/200000)⟩⟩,
    .regular ⟨.polynomial 10,[89,
    4,
    56],⟨areaIndex (0,2,9),true,(156503/500000)⟩⟩,
    .regular ⟨.polynomial 11,[7,
    82,
    11],⟨areaIndex (0,4,7),true,(173177/500000)⟩⟩,
    .regular ⟨.polynomial 12,[83,
    82,
    11],⟨areaIndex (0,7,8),true,(154177/500000)⟩⟩,
    .regular ⟨.polynomial 13,[84,
    7,
    11],⟨areaIndex (0,7,9),true,(346351/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[71,
    11,
    64],⟨areaIndex (1,2,4),true,(306303/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,2,4),true,(306303/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(346351/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(154177/500000)⟩,
    ⟨areaIndex (0,4,7),true,(173177/500000)⟩,
    ⟨areaIndex (0,2,9),true,(156503/500000)⟩,
    ⟨areaIndex (0,2,5),true,(62747/200000)⟩,
    ⟨areaIndex (0,2,4),true,(156503/500000)⟩,
    ⟨areaIndex (3,6,8),true,(15511/125000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 14,[12,
    69,
    62],⟨areaIndex (1,2,8),true,(306303/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[76,
    70,
    8],⟨areaIndex (1,3,8),true,(38761/125000)⟩⟩,
    .regular ⟨.polynomial 16,[77,
    70,
    10],⟨areaIndex (1,3,9),true,(309003/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[96,
    58,
    4,
    69,
    93],⟨areaIndex (2,7,9),true,(94559/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[4,
    70,
    82,
    24,
    84],⟨areaIndex (2,4,7),true,(94679/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[83,
    24,
    4,
    71,
    85],⟨areaIndex (2,7,8),true,(47261/500000)⟩⟩,
    .regular ⟨.polynomial 20,[22,
    62,
    4,
    72,
    80],⟨areaIndex (2,3,8),true,(100843/1000000)⟩⟩,
    .support 7 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [6,
    80] ⟨areaIndex (1,2,3),true,(122921/1000000)⟩]
def state6 : List Endpoint := [⟨areaIndex (1,2,3),true,(122921/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(100843/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(47261/500000)⟩,
    ⟨areaIndex (2,4,7),true,(94679/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(94559/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(309003/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(38761/125000)⟩,
    ⟨areaIndex (1,2,8),true,(306303/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[103,
    71,
    18,
    102,
    11,
    3,
    61],⟨areaIndex (4,6,7),true,(63869/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[104,
    72,
    19,
    103,
    11,
    3,
    60],⟨areaIndex (6,7,8),true,(24509/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[105,
    73,
    20,
    104,
    11,
    6,
    60],⟨areaIndex (6,7,9),true,(25543/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,1,2,false⟩,[94,
    1,
    96,
    97,
    112,
    89,
    10],⟨areaIndex (1,2,6),true,(60187/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[89,
    74,
    81,
    0,
    112,
    18,
    101],⟨areaIndex (0,4,6),true,(63869/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[90,
    75,
    82,
    1,
    112,
    18,
    100],⟨areaIndex (0,5,6),true,(127853/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,9,true⟩,[91,
    76,
    83,
    2,
    112,
    18,
    95],⟨areaIndex (0,6,9),true,(63869/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[86,
    6,
    85,
    87,
    12,
    74,
    70],⟨areaIndex (3,6,9),true,(123919/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (3,6,9),true,(123919/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(63869/500000)⟩,
    ⟨areaIndex (0,5,6),true,(127853/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(63869/500000)⟩,
    ⟨areaIndex (1,2,6),true,(60187/500000)⟩,
    ⟨areaIndex (6,7,9),true,(25543/200000)⟩,
    ⟨areaIndex (6,7,8),true,(24509/200000)⟩,
    ⟨areaIndex (4,6,7),true,(63869/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(1,7,9),6,3,8,false⟩,[83,
    5,
    84,
    86,
    14,
    72,
    70],⟨areaIndex (3,6,8),true,(15639/125000)⟩⟩,
    .regular ⟨.polynomial 8,[4,
    111,
    82],⟨areaIndex (0,2,4),true,(156869/500000)⟩⟩,
    .regular ⟨.polynomial 9,[4,
    112,
    81],⟨areaIndex (0,2,5),true,(313853/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[113,
    4,
    80],⟨areaIndex (0,2,9),true,(156869/500000)⟩⟩,
    .regular ⟨.polynomial 11,[7,
    106,
    11],⟨areaIndex (0,4,7),true,(87119/250000)⟩⟩,
    .regular ⟨.polynomial 12,[107,
    106,
    11],⟨areaIndex (0,7,8),true,(61709/200000)⟩⟩,
    .regular ⟨.polynomial 13,[108,
    7,
    11],⟨areaIndex (0,7,9),true,(348453/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[11,
    92,
    85],⟨areaIndex (1,2,8),true,(153187/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,2,8),true,(153187/500000)⟩,
    ⟨areaIndex (0,7,9),true,(348453/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(61709/200000)⟩,
    ⟨areaIndex (0,4,7),true,(87119/250000)⟩,
    ⟨areaIndex (0,2,9),true,(156869/500000)⟩,
    ⟨areaIndex (0,2,5),true,(313853/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(156869/500000)⟩,
    ⟨areaIndex (3,6,8),true,(15639/125000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 15,[99,
    93,
    7],⟨areaIndex (1,3,8),true,(38889/125000)⟩⟩,
    .regular ⟨.polynomial 16,[100,
    93,
    9],⟨areaIndex (1,3,9),true,(309919/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[119,
    86,
    5,
    92,
    116],⟨areaIndex (2,4,7),true,(95001/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[120,
    82,
    4,
    93,
    117],⟨areaIndex (2,7,9),true,(23749/250000)⟩⟩,
    .regular ⟨.polynomial 24,[106,
    21,
    4,
    94,
    108],⟨areaIndex (2,7,8),true,(18977/200000)⟩⟩,
    .regular ⟨.polynomial 20,[21,
    85,
    4,
    95,
    103],⟨areaIndex (2,3,8),true,(50567/500000)⟩⟩,
    .support 7 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [6,
    103] ⟨areaIndex (1,2,3),true,(2459/20000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[126,
    94,
    17,
    125,
    10,
    4,
    84],⟨areaIndex (4,6,7),true,(64043/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (4,6,7),true,(64043/500000)⟩,
    ⟨areaIndex (1,2,3),true,(2459/20000)⟩,
    ⟨areaIndex (2,3,8),true,(50567/500000)⟩,
    ⟨areaIndex (2,7,8),true,(18977/200000)⟩,
    ⟨areaIndex (2,7,9),true,(23749/250000)⟩,
    ⟨areaIndex (2,4,7),true,(95001/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(309919/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(38889/125000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[127,
    95,
    18,
    126,
    10,
    3,
    83],⟨areaIndex (6,7,8),true,(122639/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[128,
    96,
    19,
    127,
    10,
    5,
    83],⟨areaIndex (6,7,9),true,(64041/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,1,2,false⟩,[117,
    1,
    119,
    120,
    135,
    112,
    10],⟨areaIndex (1,2,6),true,(120383/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[112,
    97,
    104,
    0,
    135,
    17,
    124],⟨areaIndex (0,4,6),true,(63927/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[113,
    98,
    105,
    1,
    135,
    17,
    123],⟨areaIndex (0,5,6),true,(1998/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,9,true⟩,[114,
    99,
    106,
    2,
    135,
    17,
    118],⟨areaIndex (0,6,9),true,(63927/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[109,
    6,
    108,
    110,
    12,
    97,
    93],⟨areaIndex (3,6,9),true,(24827/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,3,8,false⟩,[106,
    5,
    107,
    109,
    14,
    95,
    93],⟨areaIndex (3,6,8),true,(31339/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,6,8),true,(31339/250000)⟩,
    ⟨areaIndex (3,6,9),true,(24827/200000)⟩,
    ⟨areaIndex (0,6,9),true,(63927/500000)⟩,
    ⟨areaIndex (0,5,6),true,(1998/15625)⟩,
    ⟨areaIndex (0,4,6),true,(63927/500000)⟩,
    ⟨areaIndex (1,2,6),true,(120383/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(64041/500000)⟩,
    ⟨areaIndex (6,7,8),true,(122639/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 8,[4,
    134,
    105],⟨areaIndex (0,2,4),true,(156927/500000)⟩⟩,
    .regular ⟨.polynomial 9,[4,
    135,
    104],⟨areaIndex (0,2,5),true,(19617/62500)⟩⟩,
    .regular ⟨.polynomial 10,[136,
    4,
    103],⟨areaIndex (0,2,9),true,(156927/500000)⟩⟩,
    .regular ⟨.polynomial 11,[7,
    129,
    11],⟨areaIndex (0,4,7),true,(17447/50000)⟩⟩,
    .regular ⟨.polynomial 12,[130,
    129,
    11],⟨areaIndex (0,7,8),true,(308639/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[131,
    7,
    11],⟨areaIndex (0,7,9),true,(43617/125000)⟩⟩,
    .regular ⟨.polynomial 14,[11,
    115,
    108],⟨areaIndex (1,2,8),true,(306383/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[122,
    116,
    7],⟨areaIndex (1,3,8),true,(77839/250000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,3,8),true,(77839/250000)⟩,
    ⟨areaIndex (1,2,8),true,(306383/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(43617/125000)⟩,
    ⟨areaIndex (0,7,8),true,(308639/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(17447/50000)⟩,
    ⟨areaIndex (0,2,9),true,(156927/500000)⟩,
    ⟨areaIndex (0,2,5),true,(19617/62500)⟩,
    ⟨areaIndex (0,2,4),true,(156927/500000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 16,[123,
    116,
    9],⟨areaIndex (1,3,9),true,(62027/200000)⟩⟩,
    .regular ⟨.polynomial 25,[142,
    109,
    5,
    115,
    139],⟨areaIndex (2,4,7),true,(47549/500000)⟩⟩,
    .regular ⟨.polynomial 22,[143,
    105,
    4,
    116,
    140],⟨areaIndex (2,7,9),true,(95097/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[129,
    21,
    4,
    117,
    131],⟨areaIndex (2,7,8),true,(18991/200000)⟩⟩,
    .regular ⟨.polynomial 20,[21,
    108,
    4,
    118,
    126],⟨areaIndex (2,3,8),true,(101197/1000000)⟩⟩,
    .support 7 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [6,
    126] ⟨areaIndex (1,2,3),true,(61477/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[149,
    117,
    17,
    148,
    10,
    4,
    107],⟨areaIndex (4,6,7),true,(16021/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[150,
    118,
    18,
    149,
    10,
    3,
    106],⟨areaIndex (6,7,8),true,(24533/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (6,7,8),true,(24533/200000)⟩,
    ⟨areaIndex (4,6,7),true,(16021/125000)⟩,
    ⟨areaIndex (1,2,3),true,(61477/500000)⟩,
    ⟨areaIndex (2,3,8),true,(101197/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(18991/200000)⟩,
    ⟨areaIndex (2,7,9),true,(95097/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(47549/500000)⟩,
    ⟨areaIndex (1,3,9),true,(62027/200000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[151,
    119,
    19,
    150,
    10,
    5,
    106],⟨areaIndex (6,7,9),true,(128167/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,1,2,false⟩,[140,
    1,
    142,
    143,
    158,
    135,
    10],⟨areaIndex (1,2,6),true,(1881/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[135,
    120,
    127,
    0,
    158,
    17,
    147],⟨areaIndex (0,4,6),true,(1998/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[136,
    121,
    128,
    1,
    158,
    17,
    146],⟨areaIndex (0,5,6),true,(1023/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,9,true⟩,[137,
    122,
    129,
    2,
    158,
    17,
    141],⟨areaIndex (0,6,9),true,(1998/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[132,
    6,
    131,
    133,
    12,
    120,
    116],⟨areaIndex (3,6,9),true,(62093/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,3,8,false⟩,[129,
    5,
    130,
    132,
    14,
    118,
    116],⟨areaIndex (3,6,8),true,(62707/500000)⟩⟩,
    .regular ⟨.polynomial 8,[4,
    157,
    128],⟨areaIndex (0,2,4),true,(19617/62500)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,2,4),true,(19617/62500)⟩,
    ⟨areaIndex (3,6,8),true,(62707/500000)⟩,
    ⟨areaIndex (3,6,9),true,(62093/500000)⟩,
    ⟨areaIndex (0,6,9),true,(1998/15625)⟩,
    ⟨areaIndex (0,5,6),true,(1023/8000)⟩,
    ⟨areaIndex (0,4,6),true,(1998/15625)⟩,
    ⟨areaIndex (1,2,6),true,(1881/15625)⟩,
    ⟨areaIndex (6,7,9),true,(128167/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 9,[4,
    158,
    127],⟨areaIndex (0,2,5),true,(2511/8000)⟩⟩,
    .regular ⟨.polynomial 10,[159,
    4,
    126],⟨areaIndex (0,2,9),true,(19617/62500)⟩⟩,
    .regular ⟨.polynomial 11,[7,
    152,
    11],⟨areaIndex (0,4,7),true,(4363/12500)⟩⟩,
    .regular ⟨.polynomial 12,[153,
    152,
    11],⟨areaIndex (0,7,8),true,(61733/200000)⟩⟩,
    .regular ⟨.polynomial 13,[154,
    7,
    11],⟨areaIndex (0,7,9),true,(349039/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[11,
    138,
    131],⟨areaIndex (1,2,8),true,(19149/62500)⟩⟩,
    .regular ⟨.polynomial 15,[145,
    139,
    7],⟨areaIndex (1,3,8),true,(155707/500000)⟩⟩,
    .regular ⟨.polynomial 16,[146,
    139,
    9],⟨areaIndex (1,3,9),true,(155093/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,3,9),true,(155093/500000)⟩,
    ⟨areaIndex (1,3,8),true,(155707/500000)⟩,
    ⟨areaIndex (1,2,8),true,(19149/62500)⟩,
    ⟨areaIndex (0,7,9),true,(349039/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(61733/200000)⟩,
    ⟨areaIndex (0,4,7),true,(4363/12500)⟩,
    ⟨areaIndex (0,2,9),true,(19617/62500)⟩,
    ⟨areaIndex (0,2,5),true,(2511/8000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 25,[165,
    132,
    5,
    138,
    162],⟨areaIndex (2,4,7),true,(95119/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[166,
    128,
    4,
    139,
    163],⟨areaIndex (2,7,9),true,(47559/500000)⟩⟩,
    .regular ⟨.polynomial 24,[152,
    21,
    4,
    140,
    154],⟨areaIndex (2,7,8),true,(9497/100000)⟩⟩,
    .regular ⟨.polynomial 20,[21,
    131,
    4,
    141,
    149],⟨areaIndex (2,3,8),true,(25303/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[171,
    139,
    16,
    170,
    9,
    3,
    129],⟨areaIndex (4,6,7),true,(25637/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[172,
    140,
    17,
    171,
    9,
    2,
    128],⟨areaIndex (6,7,8),true,(122671/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[173,
    141,
    18,
    172,
    9,
    4,
    128],⟨areaIndex (6,7,9),true,(25637/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,1,2,false⟩,[162,
    1,
    164,
    165,
    180,
    157,
    9],⟨areaIndex (1,2,6),true,(24077/200000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,2,6),true,(24077/200000)⟩,
    ⟨areaIndex (6,7,9),true,(25637/200000)⟩,
    ⟨areaIndex (6,7,8),true,(122671/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(25637/200000)⟩,
    ⟨areaIndex (2,3,8),true,(25303/250000)⟩,
    ⟨areaIndex (2,7,8),true,(9497/100000)⟩,
    ⟨areaIndex (2,7,9),true,(47559/500000)⟩,
    ⟨areaIndex (2,4,7),true,(95119/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[157,
    142,
    149,
    0,
    180,
    16,
    169],⟨areaIndex (0,4,6),true,(1023/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,9,true⟩,[158,
    143,
    150,
    1,
    179,
    15,
    162],⟨areaIndex (0,6,9),true,(1023/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[153,
    5,
    152,
    154,
    10,
    141,
    137],⟨areaIndex (3,6,9),true,(124197/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,3,8,false⟩,[150,
    4,
    151,
    153,
    12,
    139,
    137],⟨areaIndex (3,6,8),true,(125427/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[178,
    2,
    145],⟨areaIndex (0,2,9),true,(2511/8000)⟩⟩,
    .regular ⟨.polynomial 11,[4,
    171,
    8],⟨areaIndex (0,4,7),true,(17453/50000)⟩⟩,
    .regular ⟨.polynomial 12,[172,
    171,
    8],⟨areaIndex (0,7,8),true,(308671/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[173,
    5,
    8],⟨areaIndex (0,7,9),true,(17453/50000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,7,9),true,(17453/50000)⟩,
    ⟨areaIndex (0,7,8),true,(308671/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(17453/50000)⟩,
    ⟨areaIndex (0,2,9),true,(2511/8000)⟩,
    ⟨areaIndex (3,6,8),true,(125427/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(124197/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(1023/8000)⟩,
    ⟨areaIndex (0,4,6),true,(1023/8000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 14,[8,
    157,
    150],⟨areaIndex (1,2,8),true,(61277/200000)⟩⟩,
    .regular ⟨.polynomial 26,[9,
    157,
    150],⟨areaIndex (1,2,9),true,(61277/200000)⟩⟩,
    .regular ⟨.polynomial 15,[165,
    159,
    6],⟨areaIndex (1,3,8),true,(311427/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[166,
    159,
    8],⟨areaIndex (1,3,9),true,(310197/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[185,
    152,
    6,
    158,
    182],⟨areaIndex (2,4,7),true,(95123/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[186,
    148,
    5,
    159,
    183],⟨areaIndex (2,7,9),true,(95123/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[172,
    18,
    5,
    160,
    174],⟨areaIndex (2,7,8),true,(47487/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[190,
    158,
    35,
    189,
    9,
    2,
    148],⟨areaIndex (4,6,7),true,(128189/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,6,7),true,(128189/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(47487/500000)⟩,
    ⟨areaIndex (2,7,9),true,(95123/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(95123/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(310197/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(311427/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(61277/200000)⟩,
    ⟨areaIndex (1,2,8),true,(61277/200000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[191,
    159,
    36,
    190,
    9,
    1,
    147],⟨areaIndex (6,7,8),true,(122673/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[192,
    160,
    37,
    191,
    9,
    3,
    147],⟨areaIndex (6,7,9),true,(128189/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[169,
    2,
    168,
    170,
    6,
    157,
    153],⟨areaIndex (3,6,9),true,(621/5000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,3,8,false⟩,[166,
    1,
    167,
    169,
    8,
    155,
    153],⟨areaIndex (3,6,8),true,(12543/100000)⟩⟩,
    .regular ⟨.polynomial 11,[19,
    186,
    4],⟨areaIndex (0,4,7),true,(43633/125000)⟩⟩,
    .regular ⟨.polynomial 12,[187,
    186,
    4],⟨areaIndex (0,7,8),true,(308673/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[188,
    20,
    4],⟨areaIndex (0,7,9),true,(43633/125000)⟩⟩,
    .regular ⟨.polynomial 15,[178,
    172,
    3],⟨areaIndex (1,3,8),true,(31143/100000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,3,8),true,(31143/100000)⟩,
    ⟨areaIndex (0,7,9),true,(43633/125000)⟩,
    ⟨areaIndex (0,7,8),true,(308673/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(43633/125000)⟩,
    ⟨areaIndex (3,6,8),true,(12543/100000)⟩,
    ⟨areaIndex (3,6,9),true,(621/5000)⟩,
    ⟨areaIndex (6,7,9),true,(128189/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(122673/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 16,[179,
    172,
    5],⟨areaIndex (1,3,9),true,(1551/5000)⟩⟩,
    .regular ⟨.polynomial 27,[177,
    175,
    9],⟨areaIndex (1,4,7),true,(314189/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[52,
    161,
    1,
    172,
    180],⟨areaIndex (2,3,9),true,(100929/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,3,8,false⟩,[174,
    9,
    175,
    177,
    3,
    163,
    161],⟨areaIndex (3,6,8),true,(125431/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[183,
    177,
    0],⟨areaIndex (1,3,8),true,(311431/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[55,
    165,
    0,
    175,
    183],⟨areaIndex (2,3,8),true,(3163/31250)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,3,8),true,(3163/31250)⟩,
    ⟨areaIndex (1,3,8),true,(311431/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(125431/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(100929/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(314189/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(1551/5000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def bounds : List Endpoint := state19

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage101Coordinates.final_holds S ht hg
  have hs := Context33.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed53 S ht hg hbox hs,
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
  exact h20

theorem bound36 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,3,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound468 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (1,2,3),true,(61477/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound481 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,5,6),true,(1023/8000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound488 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,2,5),true,(2511/8000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound532 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,2,9),true,(2511/8000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound538 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (1,2,8),true,(61277/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound539 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (1,2,9),true,(61277/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound566 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,4,7),true,(43633/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound567 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,7,8),true,(308673/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound568 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,7,9),true,(43633/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound570 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (1,3,9),true,(1551/5000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound571 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (1,4,7),true,(314189/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound576 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (2,3,9),true,(100929/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound581 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (1,3,8),true,(311431/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound582 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (2,3,8),true,(3163/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage101Areas
