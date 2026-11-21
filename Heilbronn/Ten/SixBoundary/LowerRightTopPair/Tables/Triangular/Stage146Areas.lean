module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage145Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage146Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 146 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage146Areas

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
local notation "facts" => Context54.facts

theorem previous145 (hg : AllHold (SFact.Holds W) Context54.given) :
    AllHold (SFact.Holds W) Context54.given := by
  have hn : Context54.given.all (Context54.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(148562447/250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (148562447/250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(62561/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3237 S ht (previous145 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(7928618589/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (7928618589/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(378419/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3360 S ht (previous145 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(362759064783/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (362759064783/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(462130685517/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (462130685517/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(163193/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3170 S ht (previous145 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(1749/3125)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (1749/3125)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(159559/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3368 S ht (previous145 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(694953005439/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (694953005439/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(5069/12500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3361 S ht (previous145 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(17649/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3212 S ht (previous145 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(14537/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3351 S ht (previous145 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(396271/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3362 S ht (previous145 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(16821/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3243 S ht (previous145 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(7521/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3233 S ht (previous145 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,7,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(872069406681/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (872069406681/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(40587/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3292 S ht (previous145 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(725518179579/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (725518179579/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(726951/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (726951/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(327443/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound2798 S ht (previous145 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(187361/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3342 S ht (previous145 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(91859/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3363 S ht (previous145 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(171419213559/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (171419213559/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(160509/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3302 S ht (previous145 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(10867/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3316 S ht (previous145 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(893117/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (893117/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(15259/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3318 S ht (previous145 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(121531/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3317 S ht (previous145 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(5946/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3304 S ht (previous145 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),false,(399581787/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,7) false false [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3])] (399581787/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(7651/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3348 S ht (previous145 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(101937/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3347 S ht (previous145 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,7),true,(98309/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound683 S ht (previous145 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(33159/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound592 S ht (previous145 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(512248148467/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (512248148467/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(573551/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (573551/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),true,(70193/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3130 S ht (previous145 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(45359/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3357 S ht (previous145 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(28207/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3272 S ht (previous145 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(72877/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3187 S ht (previous145 hg)

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(383241/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3370 S ht (previous145 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(778859649073/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (778859649073/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(30933/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3367 S ht (previous145 hg)

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(16557/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3319 S ht (previous145 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(20873/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3189 S ht (previous145 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(86603/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3255 S ht (previous145 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),false,(872069/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,7,8) true false [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10])] (872069/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(62903/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound2952 S ht (previous145 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(80171/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage145Areas.bound3294 S ht (previous145 hg)

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage146Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),true,(80171/500000)⟩,
    ⟨areaIndex (6,7,8),true,(62903/250000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),false,(872069/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(86603/200000)⟩,
    ⟨areaIndex (5,6,8),true,(20873/62500)⟩,
    ⟨areaIndex (5,6,7),true,(16557/125000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(30933/250000)⟩,
    ⟨areaIndex (4,7,8),false,(778859649073/1000000000000)⟩,
    ⟨areaIndex (4,7,8),true,(383241/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(72877/250000)⟩,
    ⟨areaIndex (4,6,7),true,(28207/200000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(45359/250000)⟩,
    ⟨areaIndex (3,6,7),true,(70193/500000)⟩,
    ⟨areaIndex (3,5,8),false,(573551/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(512248148467/1000000000000)⟩,
    ⟨areaIndex (2,7,8),true,(33159/250000)⟩,
    ⟨areaIndex (2,6,7),true,(98309/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(101937/250000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(7651/62500)⟩,
    ⟨areaIndex (2,3,7),false,(399581787/1562500000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,8),true,(5946/15625)⟩,
    ⟨areaIndex (1,5,6),true,(121531/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(15259/100000)⟩,
    ⟨areaIndex (1,4,7),false,(893117/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(10867/100000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),true,(160509/500000)⟩,
    ⟨areaIndex (1,3,8),false,(171419213559/250000000000)⟩,
    ⟨areaIndex (1,3,8),true,(91859/250000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(187361/500000)⟩,
    ⟨areaIndex (1,2,9),true,(327443/1000000)⟩,
    ⟨areaIndex (1,2,8),false,(726951/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(725518179579/1000000000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(40587/100000)⟩,
    ⟨areaIndex (0,7,8),false,(872069406681/1000000000000)⟩,
    ⟨areaIndex (0,7,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,6,9),true,(7521/50000)⟩,
    ⟨areaIndex (0,6,8),true,(16821/50000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(396271/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(14537/125000)⟩,
    ⟨areaIndex (0,4,8),true,(17649/125000)⟩,
    ⟨areaIndex (0,4,7),true,(5069/12500)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(694953005439/1000000000000)⟩,
    ⟨areaIndex (0,3,8),true,(159559/500000)⟩,
    ⟨areaIndex (0,3,7),false,(1749/3125)⟩,
    ⟨areaIndex (0,3,7),true,(163193/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),false,(462130685517/500000000000)⟩,
    ⟨areaIndex (0,2,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,2,5),false,(362759064783/500000000000)⟩,
    ⟨areaIndex (0,2,5),true,(378419/1000000)⟩,
    ⟨areaIndex (0,2,4),false,(7928618589/10000000000)⟩,
    ⟨areaIndex (0,2,3),true,(62561/200000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(148562447/250000000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,7,8) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨2,0,1,7,8⟩
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨2,0,3,5,8⟩
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨8,0,2,3,7⟩
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨0,2,4,5,8⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨0,2,6,7,8⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨0,3,5,7,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨7,0,3,5,8⟩
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨6,0,5,7,8⟩
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨7,2,4,6,8⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨6,3,5,7,8⟩
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def terms12 : SignedPoly := [((1),[(1,3,9),
    (0,1,3)]),
    ((-1023/1000),[(1,3,9)]),
    ((1023/1000),[(0,3,9)])]
def clause12 : Clause := [(terms12.index facts).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms13 : SignedPoly := [((1),[(4,6,8),
    (0,6,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((-1023/1000),[(0,4,8)])]
def clause13 : Clause := [(terms13.index facts).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 6) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((-1),[(3,6,7),
    (2,3,7)]),
    ((-1023/1000),[(3,6,7)]),
    ((1023/1000),[(2,3,6)])]
def clause14 : Clause := [(terms14.index facts).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 6) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation15 : Relation := .affine (0,2,3,6)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .affine (0,2,5,6)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .affine (0,3,6,7)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (0,3,8,9)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .affine (0,4,6,7)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (0,5,6,7)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (0,6,8,9)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (1,2,6,9)
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .affine (1,3,5,6)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (1,3,6,8)
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .affine (1,3,6,9)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (1,5,8,9)
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .affine (2,5,8,9)
def clause27 : Clause := [(relation27.index facts false).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel)

def relation28 : Relation := .affine (4,6,8,9)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .affine (4,7,8,9)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .affine (5,6,8,9)
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .affine (5,7,8,9)
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .plucker ⟨9,0,4,5,7⟩
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .plucker ⟨6,1,2,4,8⟩
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .plucker ⟨6,1,2,5,8⟩
def clause35 : Clause := [(relation35.index facts true).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel)

def relation36 : Relation := .plucker ⟨9,1,3,4,5⟩
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

def relation37 : Relation := .plucker ⟨6,2,5,7,8⟩
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def relation38 : Relation := .plucker ⟨2,0,5,6,8⟩
def clause38 : Clause := [(relation38.index facts true).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel)

def relation39 : Relation := .plucker ⟨8,0,2,6,9⟩
def clause39 : Clause := [(relation39.index facts true).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel)

def relation40 : Relation := .plucker ⟨8,0,6,7,9⟩
def clause40 : Clause := [(relation40.index facts false).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel)

def relation41 : Relation := .plucker ⟨0,4,6,7,8⟩
def clause41 : Clause := [(relation41.index facts false).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel)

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
    clause41]

def steps0 : List Step := [.regular ⟨.polynomial 0,[55,
    59,
    58],⟨areaIndex (6,7,8),false,(8853/20000)⟩⟩,
    .regular ⟨.polynomial 0,[56,
    60,
    3],⟨areaIndex (0,6,8),false,(263729/500000)⟩⟩,
    .regular ⟨.polynomial 1,[80,
    27,
    73,
    53,
    52],⟨areaIndex (0,2,7),true,(21121/200000)⟩⟩,
    .regular ⟨.polynomial 2,[78,
    30,
    76,
    34,
    73],⟨areaIndex (2,3,5),true,(188117/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[1,
    22,
    60,
    37,
    71],⟨areaIndex (2,7,8),true,(33169/250000)⟩⟩,
    .regular ⟨.polynomial 4,[76,
    23,
    71,
    0,
    60],⟨areaIndex (2,3,8),true,(122437/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[79,
    68,
    77,
    70,
    80],⟨areaIndex (0,5,8),true,(148657/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[4,
    65,
    78,
    66,
    62],⟨areaIndex (0,2,6),true,(57313/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,2,6),true,(57313/500000)⟩,
    ⟨areaIndex (0,5,8),true,(148657/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(122437/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(33169/250000)⟩,
    ⟨areaIndex (2,3,5),true,(188117/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(21121/200000)⟩,
    ⟨areaIndex (0,6,8),false,(263729/500000)⟩,
    ⟨areaIndex (6,7,8),false,(8853/20000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 7,[76,
    1,
    74,
    68,
    63],⟨areaIndex (0,3,5),true,(40129/200000)⟩⟩,
    .regular ⟨.polynomial 8,[77,
    14,
    69,
    27,
    64],⟨areaIndex (3,5,7),true,(102161/500000)⟩⟩,
    .regular ⟨.polynomial 9,[69,
    16,
    68,
    17,
    9],⟨areaIndex (0,5,6),true,(85417/500000)⟩⟩,
    .regular ⟨.polynomial 10,[37,
    22,
    6,
    24,
    10],⟨areaIndex (2,4,7),true,(127387/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[32,
    18,
    31,
    19,
    11],⟨areaIndex (3,5,6),true,(160209/1000000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [57,
    90] ⟨areaIndex (0,3,9),true,(67271/500000)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [26,
    12] ⟨areaIndex (0,4,8),true,(70603/500000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [35,
    47] ⟨areaIndex (2,3,6),true,(105291/1000000)⟩]
def state1 : List Endpoint := [⟨areaIndex (2,3,6),true,(105291/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(70603/500000)⟩,
    ⟨areaIndex (0,3,9),true,(67271/500000)⟩,
    ⟨areaIndex (3,5,6),true,(160209/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(127387/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(85417/500000)⟩,
    ⟨areaIndex (3,5,7),true,(102161/500000)⟩,
    ⟨areaIndex (0,3,5),true,(40129/200000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[93,
    63,
    85,
    92,
    77,
    56,
    39],⟨areaIndex (4,6,9),true,(105971/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[89,
    45,
    6,
    9,
    88,
    44],⟨areaIndex (2,6,8),true,(153233/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[90,
    46,
    7,
    10,
    86,
    51,
    8],⟨areaIndex (3,6,7),true,(17563/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[91,
    47,
    8,
    11,
    82,
    7,
    34],⟨areaIndex (4,6,7),true,(141157/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[92,
    48,
    9,
    12,
    76,
    15,
    25],⟨areaIndex (6,7,8),true,(62983/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[19,
    21,
    74,
    78,
    90,
    86],⟨areaIndex (0,3,9),false,(433491/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[20,
    22,
    75,
    79,
    93,
    4],⟨areaIndex (2,8,9),true,(149179/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[21,
    23,
    76,
    80,
    14,
    10,
    44],⟨areaIndex (3,5,9),false,(307673/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,5,9),false,(307673/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(149179/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(433491/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(62983/250000)⟩,
    ⟨areaIndex (4,6,7),true,(141157/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(17563/125000)⟩,
    ⟨areaIndex (2,6,8),true,(153233/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(105971/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[22,
    24,
    77,
    81,
    92,
    5,
    42],⟨areaIndex (3,7,9),true,(5701/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[23,
    25,
    78,
    82,
    85,
    32,
    29],⟨areaIndex (5,7,9),false,(117831/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[24,
    26,
    79,
    83,
    82,
    5],⟨areaIndex (7,8,9),true,(166581/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[82,
    6,
    85,
    86,
    90,
    12],⟨areaIndex (0,4,6),true,(21437/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[83,
    7,
    86,
    87,
    83],⟨areaIndex (0,6,8),false,(263569/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[84,
    8,
    87,
    88,
    99,
    24],⟨areaIndex (2,6,8),false,(417959/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[85,
    3,
    83,
    84,
    85],⟨areaIndex (0,7,9),false,(612489/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    32,
    88,
    90,
    109,
    82,
    80],⟨areaIndex (1,2,6),true,(128597/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,2,6),true,(128597/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(612489/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(417959/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(263569/500000)⟩,
    ⟨areaIndex (0,4,6),true,(21437/125000)⟩,
    ⟨areaIndex (7,8,9),true,(166581/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(117831/250000)⟩,
    ⟨areaIndex (3,7,9),true,(5701/40000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[84,
    60,
    71,
    0,
    78,
    26,
    54],⟨areaIndex (3,6,8),true,(22699/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,2,7,false⟩,[78,
    0,
    69,
    80,
    84,
    66,
    28],⟨areaIndex (2,6,7),true,(98381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[75,
    14,
    71,
    76,
    78,
    57,
    9],⟨areaIndex (3,6,9),true,(16883/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[59,
    43,
    52,
    58,
    104,
    7,
    93],⟨areaIndex (0,6,9),true,(37861/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[60,
    44,
    53,
    59,
    104,
    99,
    92],⟨areaIndex (0,7,9),true,(81457/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[61,
    45,
    54,
    60,
    85,
    80,
    75],⟨areaIndex (1,5,9),true,(196351/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[62,
    46,
    55,
    61,
    34,
    68,
    65],⟨areaIndex (2,5,9),true,(41853/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[63,
    47,
    56,
    62,
    23,
    68,
    21],⟨areaIndex (2,6,9),true,(53083/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,6,9),true,(53083/500000)⟩,
    ⟨areaIndex (2,5,9),true,(41853/250000)⟩,
    ⟨areaIndex (1,5,9),true,(196351/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(81457/200000)⟩,
    ⟨areaIndex (0,6,9),true,(37861/250000)⟩,
    ⟨areaIndex (3,6,9),true,(16883/125000)⟩,
    ⟨areaIndex (2,6,7),true,(98381/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(22699/125000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[64,
    48,
    57,
    63,
    27,
    56,
    46],⟨areaIndex (5,6,9),true,(2979/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[65,
    49,
    58,
    64,
    31,
    56,
    46],⟨areaIndex (5,7,9),true,(174941/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[66,
    50,
    59,
    65,
    23,
    22,
    21],⟨areaIndex (6,7,9),true,(40213/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[53,
    16,
    51,
    52,
    107,
    103,
    36],⟨areaIndex (0,5,9),true,(69027/500000)⟩⟩,
    .regular ⟨.polynomial 15,[113,
    36,
    28],⟨areaIndex (0,2,3),true,(312917/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[34,
    37,
    73],⟨areaIndex (0,2,5),true,(18923/50000)⟩⟩,
    .regular ⟨.polynomial 17,[115,
    105,
    27],⟨areaIndex (0,3,7),true,(40813/125000)⟩⟩,
    .regular ⟨.polynomial 18,[100,
    33,
    64],⟨areaIndex (0,3,8),true,(160271/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,3,8),true,(160271/500000)⟩,
    ⟨areaIndex (0,3,7),true,(40813/125000)⟩,
    ⟨areaIndex (0,2,5),true,(18923/50000)⟩,
    ⟨areaIndex (0,2,3),true,(312917/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(69027/500000)⟩,
    ⟨areaIndex (6,7,9),true,(40213/250000)⟩,
    ⟨areaIndex (5,7,9),true,(174941/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(2979/20000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 19,[20,
    107,
    28],⟨areaIndex (0,4,7),true,(405653/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[38,
    108,
    56],⟨areaIndex (0,5,7),true,(39629/100000)⟩⟩,
    .regular ⟨.polynomial 21,[103,
    14,
    50],⟨areaIndex (0,6,8),true,(84361/250000)⟩⟩,
    .regular ⟨.polynomial 22,[19,
    86,
    11],⟨areaIndex (1,2,9),true,(327763/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[91,
    99,
    39],⟨areaIndex (1,3,5),true,(18737/50000)⟩⟩,
    .regular ⟨.polynomial 24,[100,
    89,
    20],⟨areaIndex (1,3,8),true,(45949/125000)⟩⟩,
    .regular ⟨.polynomial 25,[101,
    89,
    19],⟨areaIndex (1,3,9),true,(40133/125000)⟩⟩,
    .regular ⟨.polynomial 26,[89,
    17,
    58],⟨areaIndex (1,5,8),true,(382351/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,5,8),true,(382351/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(40133/125000)⟩,
    ⟨areaIndex (1,3,8),true,(45949/125000)⟩,
    ⟨areaIndex (1,3,5),true,(18737/50000)⟩,
    ⟨areaIndex (1,2,9),true,(327763/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(84361/250000)⟩,
    ⟨areaIndex (0,5,7),true,(39629/100000)⟩,
    ⟨areaIndex (0,4,7),true,(405653/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 27,[33,
    17,
    59],⟨areaIndex (2,5,8),true,(409591/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[65,
    40,
    57],⟨areaIndex (4,6,8),true,(291971/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[66,
    67,
    31],⟨areaIndex (4,7,8),true,(383313/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[62,
    18,
    59],⟨areaIndex (5,6,8),true,(6699/20000)⟩⟩,
    .regular ⟨.polynomial 31,[63,
    18,
    33],⟨areaIndex (5,7,8),true,(217261/500000)⟩⟩,
    .regular ⟨.polynomial 0,[116,
    120,
    10],⟨areaIndex (6,7,8),false,(220813/500000)⟩⟩,
    .regular ⟨.polynomial 1,[140,
    57,
    133,
    113,
    112],⟨areaIndex (0,2,7),true,(10561/100000)⟩⟩,
    .regular ⟨.polynomial 2,[18,
    6,
    17,
    57,
    133],⟨areaIndex (2,3,5),true,(37761/200000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,5),true,(37761/200000)⟩,
    ⟨areaIndex (0,2,7),true,(10561/100000)⟩,
    ⟨areaIndex (6,7,8),false,(220813/500000)⟩,
    ⟨areaIndex (5,7,8),true,(217261/500000)⟩,
    ⟨areaIndex (5,6,8),true,(6699/20000)⟩,
    ⟨areaIndex (4,7,8),true,(383313/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(291971/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(409591/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 3,[1,
    82,
    120,
    97,
    131],⟨areaIndex (2,7,8),true,(132677/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[136,
    83,
    17,
    0,
    120],⟨areaIndex (2,3,8),true,(61327/500000)⟩⟩,
    .regular ⟨.polynomial 5,[20,
    51,
    137,
    130,
    140],⟨areaIndex (0,5,8),true,(148671/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[4,
    16,
    138,
    126,
    122],⟨areaIndex (0,2,6),true,(1793/15625)⟩⟩,
    .regular ⟨.polynomial 32,[129,
    43,
    31,
    91,
    46],⟨areaIndex (4,7,9),true,(62807/500000)⟩⟩,
    .regular ⟨.polynomial 7,[22,
    2,
    21,
    19,
    124],⟨areaIndex (0,3,5),true,(50331/250000)⟩⟩,
    .regular ⟨.polynomial 8,[23,
    9,
    20,
    88,
    125],⟨areaIndex (3,5,7),true,(204947/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[27,
    2,
    34,
    85,
    45],⟨areaIndex (0,4,9),true,(117157/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,4,9),true,(117157/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(204947/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(50331/250000)⟩,
    ⟨areaIndex (4,7,9),true,(62807/500000)⟩,
    ⟨areaIndex (0,2,6),true,(1793/15625)⟩,
    ⟨areaIndex (0,5,8),true,(148671/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(61327/500000)⟩,
    ⟨areaIndex (2,7,8),true,(132677/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 9,[131,
    12,
    21,
    79,
    10],⟨areaIndex (0,5,6),true,(5367/31250)⟩⟩,
    .regular ⟨.polynomial 34,[41,
    15,
    109,
    102,
    43],⟨areaIndex (1,4,6),true,(55263/500000)⟩⟩,
    .regular ⟨.polynomial 35,[42,
    14,
    110,
    102,
    44],⟨areaIndex (1,5,6),true,(99/800)⟩⟩,
    .regular ⟨.polynomial 36,[20,
    89,
    37,
    98,
    51],⟨areaIndex (1,4,9),true,(78199/500000)⟩⟩,
    .regular ⟨.polynomial 10,[42,
    17,
    11,
    56,
    14],⟨areaIndex (2,4,7),true,(63899/500000)⟩⟩,
    .regular ⟨.polynomial 37,[105,
    56,
    43,
    17,
    47],⟨areaIndex (5,6,7),true,(134899/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[59,
    18,
    45,
    0,
    16],⟨areaIndex (3,5,6),true,(162033/1000000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [24,
    156] ⟨areaIndex (0,3,9),true,(134561/1000000)⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,9),true,(134561/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(162033/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(134899/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(63899/500000)⟩,
    ⟨areaIndex (1,4,9),true,(78199/500000)⟩,
    ⟨areaIndex (1,5,6),true,(99/800)⟩,
    ⟨areaIndex (1,4,6),true,(55263/500000)⟩,
    ⟨areaIndex (0,5,6),true,(5367/31250)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    51] ⟨areaIndex (0,4,8),true,(70761/500000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [62,
    113] ⟨areaIndex (2,3,6),true,(5269/50000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[159,
    129,
    151,
    158,
    10,
    6,
    105],⟨areaIndex (4,6,9),true,(53351/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[155,
    111,
    10,
    15,
    154,
    26],⟨areaIndex (2,6,8),true,(30719/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[156,
    112,
    11,
    16,
    37,
    117,
    13],⟨areaIndex (3,6,7),true,(140637/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[157,
    113,
    12,
    17,
    36,
    8,
    100],⟨areaIndex (4,6,7),true,(70657/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[158,
    114,
    13,
    18,
    142,
    21,
    25],⟨areaIndex (6,7,8),true,(252223/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[58,
    87,
    140,
    51,
    156,
    152],⟨areaIndex (0,3,9),false,(433333/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,9),false,(433333/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(252223/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(70657/500000)⟩,
    ⟨areaIndex (3,6,7),true,(140637/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(30719/200000)⟩,
    ⟨areaIndex (4,6,9),true,(53351/500000)⟩,
    ⟨areaIndex (2,3,6),true,(5269/50000)⟩,
    ⟨areaIndex (0,4,8),true,(70761/500000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[59,
    88,
    141,
    52,
    159,
    4],⟨areaIndex (2,8,9),true,(149333/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[60,
    89,
    142,
    53,
    19,
    10,
    110],⟨areaIndex (3,5,9),false,(30707/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[61,
    90,
    143,
    54,
    43,
    5,
    108],⟨areaIndex (3,7,9),true,(713/5000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[62,
    91,
    144,
    55,
    41,
    13,
    95],⟨areaIndex (5,7,9),false,(235323/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[63,
    92,
    145,
    56,
    148,
    5],⟨areaIndex (7,8,9),true,(166733/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[148,
    6,
    42,
    152,
    44,
    12],⟨areaIndex (0,4,6),true,(86029/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[149,
    7,
    43,
    153,
    149],⟨areaIndex (0,6,8),false,(526847/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[150,
    8,
    44,
    154,
    165,
    30],⟨areaIndex (2,6,8),false,(208359/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,6,8),false,(208359/500000)⟩,
    ⟨areaIndex (0,6,8),false,(526847/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(86029/500000)⟩,
    ⟨areaIndex (7,8,9),true,(166733/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(235323/500000)⟩,
    ⟨areaIndex (3,7,9),true,(713/5000)⟩,
    ⟨areaIndex (3,5,9),false,(30707/100000)⟩,
    ⟨areaIndex (2,8,9),true,(149333/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[151,
    3,
    149,
    59,
    151],⟨areaIndex (0,7,9),false,(612337/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    54,
    61,
    156,
    175,
    148,
    45],⟨areaIndex (1,2,6),true,(25731/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[150,
    126,
    23,
    0,
    44,
    32,
    120],⟨areaIndex (3,6,8),true,(7271/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[140,
    13,
    136,
    25,
    44,
    122,
    8],⟨areaIndex (3,6,9),true,(135223/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[124,
    108,
    117,
    123,
    169,
    6,
    49],⟨areaIndex (0,6,9),true,(37933/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[125,
    109,
    118,
    124,
    54,
    52,
    157],⟨areaIndex (0,7,9),true,(50923/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[126,
    110,
    119,
    125,
    49,
    145,
    46],⟨areaIndex (1,5,9),true,(196683/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[127,
    111,
    120,
    126,
    39,
    133,
    46],⟨areaIndex (2,5,9),true,(167871/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,5,9),true,(167871/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(196683/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(50923/125000)⟩,
    ⟨areaIndex (0,6,9),true,(37933/250000)⟩,
    ⟨areaIndex (3,6,9),true,(135223/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(7271/40000)⟩,
    ⟨areaIndex (1,2,6),true,(25731/200000)⟩,
    ⟨areaIndex (0,7,9),false,(612337/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[128,
    112,
    121,
    127,
    22,
    133,
    20],⟨areaIndex (2,6,9),true,(13281/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[129,
    113,
    122,
    128,
    26,
    121,
    45],⟨areaIndex (5,6,9),true,(149459/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[130,
    114,
    123,
    129,
    35,
    121,
    45],⟨areaIndex (5,7,9),true,(5479/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[131,
    115,
    124,
    130,
    22,
    21,
    20],⟨areaIndex (6,7,9),true,(80509/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[118,
    15,
    116,
    39,
    172,
    58,
    41],⟨areaIndex (0,5,9),true,(138193/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[178,
    41,
    27],⟨areaIndex (0,2,3),true,(78283/250000)⟩⟩,
    .regular ⟨.polynomial 16,[37,
    42,
    138],⟨areaIndex (0,2,5),true,(47437/125000)⟩⟩,
    .regular ⟨.polynomial 17,[180,
    170,
    26],⟨areaIndex (0,3,7),true,(326637/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,7),true,(326637/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(47437/125000)⟩,
    ⟨areaIndex (0,2,3),true,(78283/250000)⟩,
    ⟨areaIndex (0,5,9),true,(138193/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(80509/500000)⟩,
    ⟨areaIndex (5,7,9),true,(5479/31250)⟩,
    ⟨areaIndex (5,6,9),true,(149459/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(13281/125000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 18,[165,
    32,
    129],⟨areaIndex (0,3,8),true,(320561/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[19,
    172,
    27],⟨areaIndex (0,4,7),true,(101593/250000)⟩⟩,
    .regular ⟨.polynomial 20,[41,
    173,
    36],⟨areaIndex (0,5,7),true,(399643/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[168,
    14,
    115],⟨areaIndex (0,6,8),true,(84433/250000)⟩⟩,
    .regular ⟨.polynomial 22,[18,
    151,
    11],⟨areaIndex (1,2,9),true,(327903/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[42,
    164,
    38],⟨areaIndex (1,3,5),true,(378783/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[165,
    154,
    19],⟨areaIndex (1,3,8),true,(14711/40000)⟩⟩,
    .regular ⟨.polynomial 25,[166,
    154,
    19],⟨areaIndex (1,3,9),true,(321223/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,3,9),true,(321223/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(14711/40000)⟩,
    ⟨areaIndex (1,3,5),true,(378783/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(327903/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(84433/250000)⟩,
    ⟨areaIndex (0,5,7),true,(399643/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(101593/250000)⟩,
    ⟨areaIndex (0,3,8),true,(320561/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 26,[154,
    17,
    123],⟨areaIndex (1,5,8),true,(382683/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[32,
    17,
    124],⟨areaIndex (2,5,8),true,(102551/250000)⟩⟩,
    .regular ⟨.polynomial 28,[130,
    39,
    122],⟨areaIndex (4,6,8),true,(146351/500000)⟩⟩,
    .regular ⟨.polynomial 29,[131,
    54,
    30],⟨areaIndex (4,7,8),true,(385347/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[127,
    18,
    124],⟨areaIndex (5,6,8),true,(335459/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[128,
    18,
    32],⟨areaIndex (5,7,8),true,(435061/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[181,
    185,
    10],⟨areaIndex (6,7,8),false,(220669/500000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    61,
    197],⟨areaIndex (2,3,5),true,(94667/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,3,5),true,(94667/500000)⟩,
    ⟨areaIndex (6,7,8),false,(220669/500000)⟩,
    ⟨areaIndex (5,7,8),true,(435061/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(335459/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(385347/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(146351/500000)⟩,
    ⟨areaIndex (2,5,8),true,(102551/250000)⟩,
    ⟨areaIndex (1,5,8),true,(382683/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 4,[199,
    146,
    15,
    63,
    183],⟨areaIndex (2,3,8),true,(122657/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    48,
    200,
    193,
    203],⟨areaIndex (0,5,8),true,(149007/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[67,
    14,
    201,
    189,
    185],⟨areaIndex (0,2,6),true,(114787/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[59,
    40,
    29,
    154,
    43],⟨areaIndex (4,7,9),true,(3937/31250)⟩⟩,
    .regular ⟨.polynomial 7,[20,
    2,
    19,
    17,
    187],⟨areaIndex (0,3,5),true,(101357/500000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    7,
    18,
    151,
    188],⟨areaIndex (3,5,7),true,(51393/250000)⟩⟩,
    .regular ⟨.polynomial 33,[25,
    2,
    32,
    148,
    42],⟨areaIndex (0,4,9),true,(117491/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[194,
    10,
    19,
    57,
    8],⟨areaIndex (0,5,6),true,(173919/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,5,6),true,(173919/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(117491/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(51393/250000)⟩,
    ⟨areaIndex (0,3,5),true,(101357/500000)⟩,
    ⟨areaIndex (4,7,9),true,(3937/31250)⟩,
    ⟨areaIndex (0,2,6),true,(114787/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(149007/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(122657/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 34,[38,
    13,
    172,
    165,
    40],⟨areaIndex (1,4,6),true,(55561/500000)⟩⟩,
    .regular ⟨.polynomial 35,[39,
    12,
    173,
    165,
    41],⟨areaIndex (1,5,6),true,(62161/500000)⟩⟩,
    .regular ⟨.polynomial 36,[18,
    152,
    35,
    161,
    48],⟨areaIndex (1,4,9),true,(78427/500000)⟩⟩,
    .regular ⟨.polynomial 10,[105,
    15,
    74,
    53,
    12],⟨areaIndex (2,4,7),true,(64191/500000)⟩⟩,
    .regular ⟨.polynomial 37,[168,
    53,
    106,
    15,
    44],⟨areaIndex (5,6,7),true,(67743/500000)⟩⟩,
    .regular ⟨.polynomial 11,[56,
    16,
    42,
    0,
    14],⟨areaIndex (3,5,6),true,(1627/10000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [22,
    219] ⟨areaIndex (0,3,9),true,(134627/1000000)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [20,
    48] ⟨areaIndex (0,4,8),true,(141959/1000000)⟩]
def state17 : List Endpoint := [⟨areaIndex (0,4,8),true,(141959/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(134627/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(1627/10000)⟩,
    ⟨areaIndex (5,6,7),true,(67743/500000)⟩,
    ⟨areaIndex (2,4,7),true,(64191/500000)⟩,
    ⟨areaIndex (1,4,9),true,(78427/500000)⟩,
    ⟨areaIndex (1,5,6),true,(62161/500000)⟩,
    ⟨areaIndex (1,4,6),true,(55561/500000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [59,
    176] ⟨areaIndex (2,3,6),true,(2637/25000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[222,
    192,
    214,
    221,
    10,
    6,
    168],⟨areaIndex (4,6,9),true,(4273/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[218,
    174,
    10,
    15,
    217,
    24],⟨areaIndex (2,6,8),true,(9607/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[219,
    175,
    11,
    16,
    35,
    180,
    13],⟨areaIndex (3,6,7),true,(140759/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[220,
    176,
    12,
    17,
    34,
    8,
    163],⟨areaIndex (4,6,7),true,(141651/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[221,
    177,
    13,
    18,
    205,
    84,
    23],⟨areaIndex (6,7,8),true,(252323/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[55,
    150,
    203,
    49,
    219,
    215],⟨areaIndex (0,3,9),false,(108297/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[56,
    151,
    204,
    50,
    222,
    4],⟨areaIndex (2,8,9),true,(37359/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (2,8,9),true,(37359/250000)⟩,
    ⟨areaIndex (0,3,9),false,(108297/250000)⟩,
    ⟨areaIndex (6,7,8),true,(252323/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(141651/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(140759/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(9607/62500)⟩,
    ⟨areaIndex (4,6,9),true,(4273/40000)⟩,
    ⟨areaIndex (2,3,6),true,(2637/25000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[57,
    152,
    205,
    51,
    19,
    10,
    173],⟨areaIndex (3,5,9),false,(306559/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[58,
    153,
    206,
    52,
    41,
    5,
    171],⟨areaIndex (3,7,9),true,(8917/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[59,
    154,
    207,
    53,
    39,
    13,
    158],⟨areaIndex (5,7,9),false,(469729/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[60,
    155,
    208,
    54,
    211,
    5],⟨areaIndex (7,8,9),true,(166843/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[211,
    6,
    40,
    215,
    42,
    12],⟨areaIndex (0,4,6),true,(172517/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[212,
    7,
    41,
    216,
    212],⟨areaIndex (0,6,8),false,(526747/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[213,
    8,
    42,
    217,
    228,
    93],⟨areaIndex (2,6,8),false,(416369/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[214,
    3,
    212,
    57,
    214],⟨areaIndex (0,7,9),false,(612227/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,7,9),false,(612227/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(416369/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(526747/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(172517/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(166843/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(469729/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(8917/62500)⟩,
    ⟨areaIndex (3,5,9),false,(306559/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    52,
    59,
    219,
    238,
    211,
    43],⟨areaIndex (1,2,6),true,(64341/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[213,
    189,
    23,
    0,
    42,
    32,
    183],⟨areaIndex (3,6,8),true,(181807/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[203,
    13,
    199,
    25,
    42,
    185,
    8],⟨areaIndex (3,6,9),true,(135377/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[187,
    171,
    180,
    186,
    232,
    6,
    47],⟨areaIndex (0,6,9),true,(37967/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[188,
    172,
    181,
    187,
    52,
    50,
    220],⟨areaIndex (0,7,9),true,(1019/2500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[189,
    173,
    182,
    188,
    47,
    208,
    44],⟨areaIndex (1,5,9),true,(197477/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[190,
    174,
    183,
    189,
    38,
    196,
    44],⟨areaIndex (2,5,9),true,(84039/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[191,
    175,
    184,
    190,
    22,
    196,
    20],⟨areaIndex (2,6,9),true,(6643/62500)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,6,9),true,(6643/62500)⟩,
    ⟨areaIndex (2,5,9),true,(84039/500000)⟩,
    ⟨areaIndex (1,5,9),true,(197477/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(1019/2500)⟩,
    ⟨areaIndex (0,6,9),true,(37967/250000)⟩,
    ⟨areaIndex (3,6,9),true,(135377/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(181807/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(64341/500000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[192,
    176,
    185,
    191,
    26,
    184,
    43],⟨areaIndex (5,6,9),true,(149673/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[193,
    177,
    186,
    192,
    35,
    184,
    43],⟨areaIndex (5,7,9),true,(175539/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[194,
    178,
    187,
    193,
    22,
    21,
    20],⟨areaIndex (6,7,9),true,(6447/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[181,
    15,
    179,
    39,
    235,
    56,
    41],⟨areaIndex (0,5,9),true,(69337/500000)⟩⟩,
    .regular ⟨.polynomial 15,[241,
    41,
    27],⟨areaIndex (0,2,3),true,(313267/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[37,
    42,
    201],⟨areaIndex (0,2,5),true,(190853/500000)⟩⟩,
    .regular ⟨.polynomial 17,[243,
    233,
    26],⟨areaIndex (0,3,7),true,(326759/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[228,
    32,
    192],⟨areaIndex (0,3,8),true,(320627/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,3,8),true,(320627/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(326759/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(190853/500000)⟩,
    ⟨areaIndex (0,2,3),true,(313267/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(69337/500000)⟩,
    ⟨areaIndex (6,7,9),true,(6447/40000)⟩,
    ⟨areaIndex (5,7,9),true,(175539/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(149673/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 19,[19,
    235,
    27],⟨areaIndex (0,4,7),true,(6362/15625)⟩⟩,
    .regular ⟨.polynomial 20,[41,
    236,
    36],⟨areaIndex (0,5,7),true,(80481/200000)⟩⟩,
    .regular ⟨.polynomial 21,[231,
    14,
    178],⟨areaIndex (0,6,8),true,(84467/250000)⟩⟩,
    .regular ⟨.polynomial 22,[18,
    214,
    11],⟨areaIndex (1,2,9),true,(32797/100000)⟩⟩,
    .regular ⟨.polynomial 23,[42,
    227,
    38],⟨areaIndex (1,3,5),true,(190011/500000)⟩⟩,
    .regular ⟨.polynomial 24,[228,
    217,
    19],⟨areaIndex (1,3,8),true,(367807/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[229,
    217,
    19],⟨areaIndex (1,3,9),true,(321377/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[217,
    17,
    186],⟨areaIndex (1,5,8),true,(383477/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,5,8),true,(383477/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(321377/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(367807/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(190011/500000)⟩,
    ⟨areaIndex (1,2,9),true,(32797/100000)⟩,
    ⟨areaIndex (0,6,8),true,(84467/250000)⟩,
    ⟨areaIndex (0,5,7),true,(80481/200000)⟩,
    ⟨areaIndex (0,4,7),true,(6362/15625)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 27,[32,
    17,
    187],⟨areaIndex (2,5,8),true,(205257/500000)⟩⟩,
    .regular ⟨.polynomial 28,[193,
    39,
    185],⟨areaIndex (4,6,8),true,(11713/40000)⟩⟩,
    .regular ⟨.polynomial 29,[194,
    54,
    30],⟨areaIndex (4,7,8),true,(385827/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[190,
    18,
    187],⟨areaIndex (5,6,8),true,(335673/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[191,
    18,
    32],⟨areaIndex (5,7,8),true,(217691/500000)⟩⟩,
    .regular ⟨.polynomial 0,[244,
    248,
    10],⟨areaIndex (6,7,8),false,(220601/500000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    61,
    260],⟨areaIndex (2,3,5),true,(94897/500000)⟩⟩,
    .regular ⟨.polynomial 4,[262,
    209,
    15,
    126,
    246],⟨areaIndex (2,3,8),true,(122667/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,3,8),true,(122667/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(94897/500000)⟩,
    ⟨areaIndex (6,7,8),false,(220601/500000)⟩,
    ⟨areaIndex (5,7,8),true,(217691/500000)⟩,
    ⟨areaIndex (5,6,8),true,(335673/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(385827/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(11713/40000)⟩,
    ⟨areaIndex (2,5,8),true,(205257/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 5,[18,
    48,
    263,
    256,
    266],⟨areaIndex (0,5,8),true,(37403/250000)⟩⟩,
    .regular ⟨.polynomial 6,[130,
    14,
    264,
    252,
    248],⟨areaIndex (0,2,6),true,(28701/250000)⟩⟩,
    .regular ⟨.polynomial 32,[59,
    40,
    29,
    217,
    43],⟨areaIndex (4,7,9),true,(63101/500000)⟩⟩,
    .regular ⟨.polynomial 7,[20,
    2,
    19,
    17,
    250],⟨areaIndex (0,3,5),true,(204007/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    7,
    18,
    214,
    251],⟨areaIndex (3,5,7),true,(6439/31250)⟩⟩,
    .regular ⟨.polynomial 33,[25,
    2,
    32,
    211,
    42],⟨areaIndex (0,4,9),true,(29489/250000)⟩⟩,
    .regular ⟨.polynomial 9,[257,
    10,
    19,
    57,
    8],⟨areaIndex (0,5,6),true,(174509/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[38,
    13,
    235,
    228,
    40],⟨areaIndex (1,4,6),true,(13909/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,4,6),true,(13909/125000)⟩,
    ⟨areaIndex (0,5,6),true,(174509/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(29489/250000)⟩,
    ⟨areaIndex (3,5,7),true,(6439/31250)⟩,
    ⟨areaIndex (0,3,5),true,(204007/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(63101/500000)⟩,
    ⟨areaIndex (0,2,6),true,(28701/250000)⟩,
    ⟨areaIndex (0,5,8),true,(37403/250000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 35,[39,
    12,
    236,
    228,
    41],⟨areaIndex (1,5,6),true,(62257/500000)⟩⟩,
    .regular ⟨.polynomial 36,[18,
    215,
    35,
    224,
    48],⟨areaIndex (1,4,9),true,(157403/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[168,
    15,
    137,
    53,
    12],⟨areaIndex (2,4,7),true,(12863/100000)⟩⟩,
    .regular ⟨.polynomial 37,[231,
    53,
    169,
    15,
    44],⟨areaIndex (5,6,7),true,(16959/125000)⟩⟩,
    .regular ⟨.polynomial 11,[56,
    16,
    42,
    0,
    14],⟨areaIndex (3,5,6),true,(81499/500000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [22,
    282] ⟨areaIndex (0,3,9),true,(33673/250000)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [20,
    48] ⟨areaIndex (0,4,8),true,(4439/31250)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [59,
    239] ⟨areaIndex (2,3,6),true,(105571/1000000)⟩]
def state25 : List Endpoint := [⟨areaIndex (2,3,6),true,(105571/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(4439/31250)⟩,
    ⟨areaIndex (0,3,9),true,(33673/250000)⟩,
    ⟨areaIndex (3,5,6),true,(81499/500000)⟩,
    ⟨areaIndex (5,6,7),true,(16959/125000)⟩,
    ⟨areaIndex (2,4,7),true,(12863/100000)⟩,
    ⟨areaIndex (1,4,9),true,(157403/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(62257/500000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[285,
    255,
    277,
    284,
    10,
    6,
    231],⟨areaIndex (4,6,9),true,(13373/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[281,
    237,
    10,
    15,
    280,
    24],⟨areaIndex (2,6,8),true,(153771/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[282,
    238,
    11,
    16,
    35,
    243,
    13],⟨areaIndex (3,6,7),true,(35213/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[283,
    239,
    12,
    17,
    34,
    8,
    226],⟨areaIndex (4,6,7),true,(141841/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[284,
    240,
    13,
    18,
    268,
    147,
    23],⟨areaIndex (6,7,8),true,(252381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[55,
    213,
    266,
    49,
    282,
    278],⟨areaIndex (0,3,9),false,(433139/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[56,
    214,
    267,
    50,
    285,
    4],⟨areaIndex (2,8,9),true,(5979/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[57,
    215,
    268,
    51,
    19,
    10,
    236],⟨areaIndex (3,5,9),false,(76557/250000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,5,9),false,(76557/250000)⟩,
    ⟨areaIndex (2,8,9),true,(5979/40000)⟩,
    ⟨areaIndex (0,3,9),false,(433139/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(252381/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(141841/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(35213/250000)⟩,
    ⟨areaIndex (2,6,8),true,(153771/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(13373/125000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[58,
    216,
    269,
    52,
    41,
    5,
    234],⟨areaIndex (3,7,9),true,(142719/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[59,
    217,
    270,
    53,
    39,
    13,
    221],⟨areaIndex (5,7,9),false,(117283/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[60,
    218,
    271,
    54,
    274,
    5],⟨areaIndex (7,8,9),true,(33377/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[274,
    6,
    40,
    278,
    42,
    12],⟨areaIndex (0,4,6),true,(86449/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[275,
    7,
    41,
    279,
    275],⟨areaIndex (0,6,8),false,(526689/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[276,
    8,
    42,
    280,
    291,
    156],⟨areaIndex (2,6,8),false,(104051/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[277,
    3,
    275,
    57,
    277],⟨areaIndex (0,7,9),false,(122437/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    52,
    59,
    282,
    301,
    274,
    43],⟨areaIndex (1,2,6),true,(25739/200000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (1,2,6),true,(25739/200000)⟩,
    ⟨areaIndex (0,7,9),false,(122437/200000)⟩,
    ⟨areaIndex (2,6,8),false,(104051/250000)⟩,
    ⟨areaIndex (0,6,8),false,(526689/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(86449/500000)⟩,
    ⟨areaIndex (7,8,9),true,(33377/200000)⟩,
    ⟨areaIndex (5,7,9),false,(117283/250000)⟩,
    ⟨areaIndex (3,7,9),true,(142719/1000000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[276,
    252,
    23,
    0,
    42,
    32,
    246],⟨areaIndex (3,6,8),true,(9091/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[266,
    13,
    262,
    25,
    42,
    248,
    8],⟨areaIndex (3,6,9),true,(16933/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[250,
    234,
    243,
    249,
    295,
    6,
    47],⟨areaIndex (0,6,9),true,(75981/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[251,
    235,
    244,
    250,
    52,
    50,
    283],⟨areaIndex (0,7,9),true,(203911/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[252,
    236,
    245,
    251,
    47,
    271,
    44],⟨areaIndex (1,5,9),true,(98923/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[253,
    237,
    246,
    252,
    38,
    259,
    44],⟨areaIndex (2,5,9),true,(84109/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[254,
    238,
    247,
    253,
    22,
    259,
    20],⟨areaIndex (2,6,9),true,(21263/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[255,
    239,
    248,
    254,
    26,
    247,
    43],⟨areaIndex (5,6,9),true,(74883/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (5,6,9),true,(74883/500000)⟩,
    ⟨areaIndex (2,6,9),true,(21263/200000)⟩,
    ⟨areaIndex (2,5,9),true,(84109/500000)⟩,
    ⟨areaIndex (1,5,9),true,(98923/500000)⟩,
    ⟨areaIndex (0,7,9),true,(203911/500000)⟩,
    ⟨areaIndex (0,6,9),true,(75981/500000)⟩,
    ⟨areaIndex (3,6,9),true,(16933/125000)⟩,
    ⟨areaIndex (3,6,8),true,(9091/50000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[256,
    240,
    249,
    255,
    35,
    247,
    43],⟨areaIndex (5,7,9),true,(43921/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[257,
    241,
    250,
    256,
    22,
    21,
    20],⟨areaIndex (6,7,9),true,(161279/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[244,
    15,
    242,
    39,
    298,
    56,
    41],⟨areaIndex (0,5,9),true,(139117/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[304,
    41,
    27],⟨areaIndex (0,2,3),true,(2507/8000)⟩⟩,
    .regular ⟨.polynomial 16,[37,
    42,
    264],⟨areaIndex (0,2,5),true,(382313/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[306,
    296,
    26],⟨areaIndex (0,3,7),true,(81713/250000)⟩⟩,
    .regular ⟨.polynomial 18,[291,
    32,
    255],⟨areaIndex (0,3,8),true,(80173/250000)⟩⟩,
    .regular ⟨.polynomial 19,[19,
    298,
    27],⟨areaIndex (0,4,7),true,(407739/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,4,7),true,(407739/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(80173/250000)⟩,
    ⟨areaIndex (0,3,7),true,(81713/250000)⟩,
    ⟨areaIndex (0,2,5),true,(382313/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(2507/8000)⟩,
    ⟨areaIndex (0,5,9),true,(139117/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(161279/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(43921/250000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 20,[41,
    299,
    36],⟨areaIndex (0,5,7),true,(403181/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[294,
    14,
    241],⟨areaIndex (0,6,8),true,(168981/500000)⟩⟩,
    .regular ⟨.polynomial 22,[18,
    277,
    11],⟨areaIndex (1,2,9),true,(32801/100000)⟩⟩,
    .regular ⟨.polynomial 23,[42,
    290,
    38],⟨areaIndex (1,3,5),true,(11891/31250)⟩⟩,
    .regular ⟨.polynomial 24,[291,
    280,
    19],⟨areaIndex (1,3,8),true,(18391/50000)⟩⟩,
    .regular ⟨.polynomial 25,[292,
    280,
    19],⟨areaIndex (1,3,9),true,(40183/125000)⟩⟩,
    .regular ⟨.polynomial 26,[280,
    17,
    249],⟨areaIndex (1,5,8),true,(191923/500000)⟩⟩,
    .regular ⟨.polynomial 27,[32,
    17,
    250],⟨areaIndex (2,5,8),true,(410693/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (2,5,8),true,(410693/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(191923/500000)⟩,
    ⟨areaIndex (1,3,9),true,(40183/125000)⟩,
    ⟨areaIndex (1,3,8),true,(18391/50000)⟩,
    ⟨areaIndex (1,3,5),true,(11891/31250)⟩,
    ⟨areaIndex (1,2,9),true,(32801/100000)⟩,
    ⟨areaIndex (0,6,8),true,(168981/500000)⟩,
    ⟨areaIndex (0,5,7),true,(403181/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 28,[256,
    39,
    248],⟨areaIndex (4,6,8),true,(36623/125000)⟩⟩,
    .regular ⟨.polynomial 29,[257,
    54,
    30],⟨areaIndex (4,7,8),true,(386087/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[253,
    18,
    250],⟨areaIndex (5,6,8),true,(167883/500000)⟩⟩,
    .regular ⟨.polynomial 31,[254,
    18,
    32],⟨areaIndex (5,7,8),true,(435569/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[307,
    311,
    10],⟨areaIndex (6,7,8),false,(110277/250000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    61,
    323],⟨areaIndex (2,3,5),true,(189987/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[325,
    272,
    15,
    189,
    309],⟨areaIndex (2,3,8),true,(122677/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    48,
    326,
    319,
    329],⟨areaIndex (0,5,8),true,(149763/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (0,5,8),true,(149763/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(122677/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(189987/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(110277/250000)⟩,
    ⟨areaIndex (5,7,8),true,(435569/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(167883/500000)⟩,
    ⟨areaIndex (4,7,8),true,(386087/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(36623/125000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 6,[193,
    14,
    327,
    315,
    311],⟨areaIndex (0,2,6),true,(22963/200000)⟩⟩,
    .regular ⟨.polynomial 32,[59,
    40,
    29,
    280,
    43],⟨areaIndex (4,7,9),true,(12643/100000)⟩⟩,
    .regular ⟨.polynomial 7,[20,
    2,
    19,
    17,
    313],⟨areaIndex (0,3,5),true,(40879/200000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    7,
    18,
    277,
    314],⟨areaIndex (3,5,7),true,(206247/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[25,
    2,
    32,
    274,
    42],⟨areaIndex (0,4,9),true,(118337/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[320,
    10,
    19,
    57,
    8],⟨areaIndex (0,5,6),true,(174737/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[38,
    13,
    298,
    291,
    40],⟨areaIndex (1,4,6),true,(55687/500000)⟩⟩,
    .regular ⟨.polynomial 35,[39,
    12,
    299,
    291,
    41],⟨areaIndex (1,5,6),true,(124603/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (1,5,6),true,(124603/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(55687/500000)⟩,
    ⟨areaIndex (0,5,6),true,(174737/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(118337/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(206247/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(40879/200000)⟩,
    ⟨areaIndex (4,7,9),true,(12643/100000)⟩,
    ⟨areaIndex (0,2,6),true,(22963/200000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 36,[18,
    278,
    35,
    287,
    48],⟨areaIndex (1,4,9),true,(157711/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[231,
    15,
    200,
    53,
    12],⟨areaIndex (2,4,7),true,(32193/250000)⟩⟩,
    .regular ⟨.polynomial 37,[294,
    53,
    232,
    15,
    44],⟨areaIndex (5,6,7),true,(135761/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[56,
    16,
    42,
    0,
    14],⟨areaIndex (3,5,6),true,(81587/500000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [22,
    345] ⟨areaIndex (0,3,9),true,(16841/125000)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [20,
    48] ⟨areaIndex (0,4,8),true,(142141/1000000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [59,
    302] ⟨areaIndex (2,3,6),true,(105641/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[348,
    318,
    340,
    347,
    10,
    6,
    294],⟨areaIndex (4,6,9),true,(26773/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (4,6,9),true,(26773/250000)⟩,
    ⟨areaIndex (2,3,6),true,(105641/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(142141/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(16841/125000)⟩,
    ⟨areaIndex (3,5,6),true,(81587/500000)⟩,
    ⟨areaIndex (5,6,7),true,(135761/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(32193/250000)⟩,
    ⟨areaIndex (1,4,9),true,(157711/1000000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[344,
    300,
    10,
    15,
    343,
    24],⟨areaIndex (2,6,8),true,(30761/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[345,
    301,
    11,
    16,
    35,
    306,
    13],⟨areaIndex (3,6,7),true,(140897/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[346,
    302,
    12,
    17,
    34,
    8,
    289],⟨areaIndex (4,6,7),true,(3549/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[347,
    303,
    13,
    18,
    331,
    210,
    23],⟨areaIndex (6,7,8),true,(50483/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[55,
    276,
    329,
    49,
    345,
    341],⟨areaIndex (0,3,9),false,(43311/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[56,
    277,
    330,
    50,
    348,
    4],⟨areaIndex (2,8,9),true,(149497/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[57,
    278,
    331,
    51,
    19,
    10,
    299],⟨areaIndex (3,5,9),false,(306099/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[58,
    279,
    332,
    52,
    41,
    5,
    297],⟨areaIndex (3,7,9),true,(142749/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,7,9),true,(142749/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(306099/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(149497/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(43311/100000)⟩,
    ⟨areaIndex (6,7,8),true,(50483/200000)⟩,
    ⟨areaIndex (4,6,7),true,(3549/25000)⟩,
    ⟨areaIndex (3,6,7),true,(140897/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(30761/200000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[59,
    280,
    333,
    53,
    40,
    5,
    290],⟨areaIndex (4,7,9),false,(406743/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[60,
    281,
    334,
    54,
    40,
    14,
    285],⟨areaIndex (5,7,9),false,(93787/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[61,
    282,
    335,
    55,
    338,
    6],⟨areaIndex (7,8,9),true,(166909/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[338,
    7,
    41,
    342,
    43,
    13],⟨areaIndex (0,4,6),true,(173173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[339,
    8,
    42,
    343,
    339],⟨areaIndex (0,6,8),false,(105331/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[340,
    9,
    43,
    344,
    355,
    220],⟨areaIndex (2,6,8),false,(41609/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[341,
    3,
    339,
    58,
    341],⟨areaIndex (0,7,9),false,(612161/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    53,
    60,
    346,
    365,
    338,
    44],⟨areaIndex (1,2,6),true,(64351/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (1,2,6),true,(64351/500000)⟩,
    ⟨areaIndex (0,7,9),false,(612161/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(41609/100000)⟩,
    ⟨areaIndex (0,6,8),false,(105331/200000)⟩,
    ⟨areaIndex (0,4,6),true,(173173/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(166909/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(93787/200000)⟩,
    ⟨areaIndex (4,7,9),false,(406743/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[340,
    316,
    24,
    0,
    43,
    33,
    310],⟨areaIndex (3,6,8),true,(181831/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[330,
    14,
    326,
    26,
    43,
    312,
    9],⟨areaIndex (3,6,9),true,(135517/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[314,
    298,
    307,
    313,
    359,
    6,
    48],⟨areaIndex (0,6,9),true,(152029/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[315,
    299,
    308,
    314,
    53,
    51,
    347],⟨areaIndex (0,7,9),true,(81597/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[316,
    300,
    309,
    315,
    48,
    335,
    45],⟨areaIndex (1,5,9),true,(99001/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[317,
    301,
    310,
    316,
    39,
    323,
    45],⟨areaIndex (2,5,9),true,(84143/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[318,
    302,
    311,
    317,
    23,
    323,
    21],⟨areaIndex (2,6,9),true,(53167/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[319,
    303,
    312,
    318,
    27,
    311,
    44],⟨areaIndex (5,6,9),true,(29963/200000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,6,9),true,(29963/200000)⟩,
    ⟨areaIndex (2,6,9),true,(53167/500000)⟩,
    ⟨areaIndex (2,5,9),true,(84143/500000)⟩,
    ⟨areaIndex (1,5,9),true,(99001/500000)⟩,
    ⟨areaIndex (0,7,9),true,(81597/200000)⟩,
    ⟨areaIndex (0,6,9),true,(152029/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(135517/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(181831/1000000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[320,
    304,
    313,
    319,
    36,
    311,
    44],⟨areaIndex (5,7,9),true,(87877/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[321,
    305,
    314,
    320,
    23,
    22,
    21],⟨areaIndex (6,7,9),true,(20167/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[308,
    15,
    306,
    40,
    362,
    57,
    42],⟨areaIndex (0,5,9),true,(139251/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[368,
    42,
    28],⟨areaIndex (0,2,3),true,(19591/62500)⟩⟩,
    .regular ⟨.polynomial 16,[38,
    43,
    328],⟨areaIndex (0,2,5),true,(47819/125000)⟩⟩,
    .regular ⟨.polynomial 17,[370,
    360,
    27],⟨areaIndex (0,3,7),true,(326897/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[355,
    33,
    319],⟨areaIndex (0,3,8),true,(40091/125000)⟩⟩,
    .regular ⟨.polynomial 19,[19,
    362,
    28],⟨areaIndex (0,4,7),true,(408133/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,4,7),true,(408133/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(40091/125000)⟩,
    ⟨areaIndex (0,3,7),true,(326897/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(47819/125000)⟩,
    ⟨areaIndex (0,2,3),true,(19591/62500)⟩,
    ⟨areaIndex (0,5,9),true,(139251/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(20167/125000)⟩,
    ⟨areaIndex (5,7,9),true,(87877/500000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 20,[42,
    363,
    37],⟨areaIndex (0,5,7),true,(201749/500000)⟩⟩,
    .regular ⟨.polynomial 21,[358,
    14,
    305],⟨areaIndex (0,6,8),true,(338029/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[18,
    341,
    11],⟨areaIndex (1,2,9),true,(82009/250000)⟩⟩,
    .regular ⟨.polynomial 23,[43,
    354,
    39],⟨areaIndex (1,3,5),true,(380777/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[355,
    344,
    19],⟨areaIndex (1,3,8),true,(367831/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[356,
    344,
    19],⟨areaIndex (1,3,9),true,(321517/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[344,
    17,
    313],⟨areaIndex (1,5,8),true,(192001/500000)⟩⟩,
    .regular ⟨.polynomial 27,[33,
    17,
    314],⟨areaIndex (2,5,8),true,(410783/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,5,8),true,(410783/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(192001/500000)⟩,
    ⟨areaIndex (1,3,9),true,(321517/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(367831/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(380777/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(82009/250000)⟩,
    ⟨areaIndex (0,6,8),true,(338029/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(201749/500000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 28,[320,
    40,
    312],⟨areaIndex (4,6,8),true,(73273/250000)⟩⟩,
    .regular ⟨.polynomial 29,[321,
    55,
    30],⟨areaIndex (4,7,8),true,(386339/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[317,
    18,
    314],⟨areaIndex (5,6,8),true,(67163/200000)⟩⟩,
    .regular ⟨.polynomial 31,[318,
    18,
    32],⟨areaIndex (5,7,8),true,(435663/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[371,
    375,
    10],⟨areaIndex (6,7,8),false,(441041/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    62,
    387],⟨areaIndex (2,3,5),true,(190089/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[389,
    336,
    15,
    253,
    373],⟨areaIndex (2,3,8),true,(122683/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    49,
    390,
    383,
    393],⟨areaIndex (0,5,8),true,(149851/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,5,8),true,(149851/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(122683/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(190089/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(441041/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(435663/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(67163/200000)⟩,
    ⟨areaIndex (4,7,8),true,(386339/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(73273/250000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 38,[63,
    8,
    391,
    348,
    392],⟨areaIndex (2,6,8),true,(153819/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[258,
    15,
    392,
    380,
    376],⟨areaIndex (0,2,6),true,(114823/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[393,
    322,
    375,
    1,
    37],⟨areaIndex (2,8,9),true,(14951/100000)⟩⟩,
    .regular ⟨.polynomial 32,[62,
    43,
    31,
    346,
    42],⟨areaIndex (0,3,9),true,(26963/200000)⟩⟩,
    .regular ⟨.polynomial 32,[63,
    44,
    32,
    347,
    47],⟨areaIndex (4,7,9),true,(126607/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[23,
    5,
    22,
    20,
    380],⟨areaIndex (0,3,5),true,(204569/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[24,
    10,
    21,
    344,
    381],⟨areaIndex (3,5,7),true,(206339/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[28,
    2,
    35,
    341,
    45],⟨areaIndex (0,4,9),true,(29627/250000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,4,9),true,(29627/250000)⟩,
    ⟨areaIndex (3,5,7),true,(206339/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(204569/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(126607/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(26963/200000)⟩,
    ⟨areaIndex (2,8,9),true,(14951/100000)⟩,
    ⟨areaIndex (0,2,6),true,(114823/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(153819/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 9,[387,
    13,
    22,
    61,
    11],⟨areaIndex (0,5,6),true,(174863/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[41,
    16,
    365,
    358,
    43],⟨areaIndex (1,4,6),true,(111443/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[42,
    15,
    366,
    358,
    44],⟨areaIndex (1,5,6),true,(62329/500000)⟩⟩,
    .regular ⟨.polynomial 36,[21,
    345,
    38,
    354,
    52],⟨areaIndex (1,4,9),true,(157841/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[298,
    18,
    267,
    57,
    15],⟨areaIndex (2,4,7),true,(32221/250000)⟩⟩,
    .regular ⟨.polynomial 37,[361,
    57,
    299,
    18,
    47],⟨areaIndex (5,6,7),true,(135817/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[60,
    19,
    45,
    0,
    17],⟨areaIndex (3,5,6),true,(6531/40000)⟩⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    50] ⟨areaIndex (0,4,8),true,(35551/250000)⟩]
def state41 : List Endpoint := [⟨areaIndex (0,4,8),true,(35551/250000)⟩,
    ⟨areaIndex (3,5,6),true,(6531/40000)⟩,
    ⟨areaIndex (5,6,7),true,(135817/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(32221/250000)⟩,
    ⟨areaIndex (1,4,9),true,(157841/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(62329/500000)⟩,
    ⟨areaIndex (1,4,6),true,(111443/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(174863/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [62,
    368] ⟨areaIndex (2,3,6),true,(4227/40000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[414,
    384,
    406,
    413,
    9,
    5,
    360],⟨areaIndex (4,6,9),true,(107139/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[410,
    366,
    9,
    16,
    409,
    26],⟨areaIndex (2,6,8),true,(4807/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[411,
    367,
    10,
    17,
    37,
    372,
    12],⟨areaIndex (3,6,7),true,(140919/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[412,
    368,
    11,
    18,
    36,
    7,
    355],⟨areaIndex (4,6,7),true,(142043/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[413,
    369,
    12,
    19,
    397,
    276,
    25],⟨areaIndex (6,7,8),true,(252433/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[57,
    342,
    395,
    51,
    411,
    407],⟨areaIndex (0,3,9),false,(433093/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[58,
    343,
    396,
    52,
    17,
    8,
    364],⟨areaIndex (3,5,9),false,(306033/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,5,9),false,(306033/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(433093/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(252433/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(142043/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(140919/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(4807/31250)⟩,
    ⟨areaIndex (4,6,9),true,(107139/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(4227/40000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[59,
    344,
    397,
    53,
    42,
    4,
    362],⟨areaIndex (3,7,9),true,(35691/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[60,
    345,
    398,
    54,
    41,
    4,
    355],⟨areaIndex (4,7,9),false,(81327/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[61,
    346,
    399,
    55,
    41,
    12,
    350],⟨areaIndex (5,7,9),false,(468843/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[62,
    347,
    400,
    56,
    403,
    5],⟨areaIndex (7,8,9),true,(166923/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[403,
    6,
    42,
    407,
    44,
    12],⟨areaIndex (0,4,6),true,(43341/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[404,
    7,
    43,
    408,
    404],⟨areaIndex (0,6,8),false,(526637/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[405,
    8,
    44,
    409,
    420,
    285],⟨areaIndex (2,6,8),false,(416009/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[406,
    3,
    404,
    59,
    406],⟨areaIndex (0,7,9),false,(612147/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,7,9),false,(612147/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(416009/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(526637/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(43341/250000)⟩,
    ⟨areaIndex (7,8,9),true,(166923/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(468843/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(81327/200000)⟩,
    ⟨areaIndex (3,7,9),true,(35691/250000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    54,
    61,
    411,
    430,
    403,
    45],⟨areaIndex (1,2,6),true,(128707/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[405,
    381,
    22,
    0,
    44,
    34,
    375],⟨areaIndex (3,6,8),true,(181837/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[395,
    13,
    391,
    24,
    44,
    377,
    9],⟨areaIndex (3,6,9),true,(135553/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[379,
    363,
    372,
    378,
    424,
    6,
    49],⟨areaIndex (0,6,9),true,(6083/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[380,
    364,
    373,
    379,
    54,
    52,
    412],⟨areaIndex (0,7,9),true,(81617/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[381,
    365,
    374,
    380,
    49,
    400,
    46],⟨areaIndex (1,5,9),true,(99039/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[382,
    366,
    375,
    381,
    40,
    388,
    46],⟨areaIndex (2,5,9),true,(168321/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[383,
    367,
    376,
    382,
    22,
    388,
    20],⟨areaIndex (2,6,9),true,(106343/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,6,9),true,(106343/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(168321/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(99039/500000)⟩,
    ⟨areaIndex (0,7,9),true,(81617/200000)⟩,
    ⟨areaIndex (0,6,9),true,(6083/40000)⟩,
    ⟨areaIndex (3,6,9),true,(135553/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(181837/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128707/1000000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[384,
    368,
    377,
    383,
    25,
    376,
    45],⟨areaIndex (5,6,9),true,(74921/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[385,
    369,
    378,
    384,
    34,
    376,
    45],⟨areaIndex (5,7,9),true,(43947/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[386,
    370,
    379,
    385,
    22,
    21,
    20],⟨areaIndex (6,7,9),true,(20171/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[373,
    15,
    371,
    38,
    427,
    58,
    43],⟨areaIndex (0,5,9),true,(34829/250000)⟩⟩,
    .regular ⟨.polynomial 15,[433,
    42,
    27],⟨areaIndex (0,2,3),true,(156749/500000)⟩⟩,
    .regular ⟨.polynomial 16,[36,
    43,
    393],⟨areaIndex (0,2,5),true,(191343/500000)⟩⟩,
    .regular ⟨.polynomial 17,[435,
    425,
    26],⟨areaIndex (0,3,7),true,(326919/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[420,
    43,
    384],⟨areaIndex (0,3,8),true,(64163/200000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,3,8),true,(64163/200000)⟩,
    ⟨areaIndex (0,3,7),true,(326919/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(191343/500000)⟩,
    ⟨areaIndex (0,2,3),true,(156749/500000)⟩,
    ⟨areaIndex (0,5,9),true,(34829/250000)⟩,
    ⟨areaIndex (6,7,9),true,(20171/125000)⟩,
    ⟨areaIndex (5,7,9),true,(43947/250000)⟩,
    ⟨areaIndex (5,6,9),true,(74921/500000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 19,[19,
    427,
    27],⟨areaIndex (0,4,7),true,(408407/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[40,
    428,
    35],⟨areaIndex (0,5,7),true,(2523/6250)⟩⟩,
    .regular ⟨.polynomial 21,[423,
    14,
    370],⟨areaIndex (0,6,8),true,(13523/40000)⟩⟩,
    .regular ⟨.polynomial 22,[18,
    406,
    11],⟨areaIndex (1,2,9),true,(6561/20000)⟩⟩,
    .regular ⟨.polynomial 23,[41,
    419,
    37],⟨areaIndex (1,3,5),true,(380933/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[420,
    409,
    19],⟨areaIndex (1,3,8),true,(367837/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[421,
    409,
    19],⟨areaIndex (1,3,9),true,(321553/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[409,
    17,
    378],⟨areaIndex (1,5,8),true,(192039/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (1,5,8),true,(192039/500000)⟩,
    ⟨areaIndex (1,3,9),true,(321553/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(367837/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(380933/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(6561/20000)⟩,
    ⟨areaIndex (0,6,8),true,(13523/40000)⟩,
    ⟨areaIndex (0,5,7),true,(2523/6250)⟩,
    ⟨areaIndex (0,4,7),true,(408407/1000000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 27,[53,
    17,
    379],⟨areaIndex (2,5,8),true,(410831/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[385,
    39,
    377],⟨areaIndex (4,6,8),true,(293139/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[386,
    53,
    30],⟨areaIndex (4,7,8),true,(38653/100000)⟩⟩,
    .regular ⟨.polynomial 30,[382,
    18,
    379],⟨areaIndex (5,6,8),true,(167921/500000)⟩⟩,
    .regular ⟨.polynomial 31,[383,
    18,
    32],⟨areaIndex (5,7,8),true,(435711/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[436,
    440,
    10],⟨areaIndex (6,7,8),false,(88199/200000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    63,
    452],⟨areaIndex (2,3,5),true,(38029/200000)⟩⟩,
    .regular ⟨.polynomial 4,[454,
    401,
    15,
    318,
    438],⟨areaIndex (2,3,8),true,(15337/125000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,3,8),true,(15337/125000)⟩,
    ⟨areaIndex (2,3,5),true,(38029/200000)⟩,
    ⟨areaIndex (6,7,8),false,(88199/200000)⟩,
    ⟨areaIndex (5,7,8),true,(435711/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(167921/500000)⟩,
    ⟨areaIndex (4,7,8),true,(38653/100000)⟩,
    ⟨areaIndex (4,6,8),true,(293139/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(410831/1000000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 5,[18,
    48,
    455,
    448,
    458],⟨areaIndex (0,5,8),true,(29981/200000)⟩⟩,
    .regular ⟨.polynomial 38,[63,
    8,
    456,
    413,
    457],⟨areaIndex (2,6,8),true,(153831/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[323,
    15,
    457,
    445,
    441],⟨areaIndex (0,2,6),true,(114829/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[458,
    387,
    440,
    1,
    37],⟨areaIndex (2,8,9),true,(149517/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[60,
    43,
    31,
    411,
    42],⟨areaIndex (0,3,9),true,(67469/500000)⟩⟩,
    .regular ⟨.polynomial 32,[61,
    44,
    32,
    412,
    46],⟨areaIndex (4,7,9),true,(63347/500000)⟩⟩,
    .regular ⟨.polynomial 7,[23,
    5,
    22,
    20,
    445],⟨areaIndex (0,3,5),true,(2047/10000)⟩⟩,
    .regular ⟨.polynomial 8,[24,
    10,
    21,
    409,
    446],⟨areaIndex (3,5,7),true,(206387/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,5,7),true,(206387/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(2047/10000)⟩,
    ⟨areaIndex (4,7,9),true,(63347/500000)⟩,
    ⟨areaIndex (0,3,9),true,(67469/500000)⟩,
    ⟨areaIndex (2,8,9),true,(149517/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(114829/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(153831/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(29981/200000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 33,[28,
    2,
    35,
    406,
    45],⟨areaIndex (0,4,9),true,(59297/500000)⟩⟩,
    .regular ⟨.polynomial 9,[452,
    13,
    22,
    59,
    11],⟨areaIndex (0,5,6),true,(5467/31250)⟩⟩,
    .regular ⟨.polynomial 34,[41,
    16,
    430,
    423,
    43],⟨areaIndex (1,4,6),true,(111483/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[42,
    15,
    431,
    423,
    44],⟨areaIndex (1,5,6),true,(62347/500000)⟩⟩,
    .regular ⟨.polynomial 36,[21,
    410,
    38,
    419,
    52],⟨areaIndex (1,4,9),true,(15791/100000)⟩⟩,
    .regular ⟨.polynomial 10,[363,
    18,
    332,
    56,
    15],⟨areaIndex (2,4,7),true,(25793/200000)⟩⟩,
    .regular ⟨.polynomial 37,[426,
    56,
    364,
    18,
    47],⟨areaIndex (5,6,7),true,(67927/500000)⟩⟩,
    .regular ⟨.polynomial 11,[59,
    19,
    45,
    0,
    17],⟨areaIndex (3,5,6),true,(81667/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (3,5,6),true,(81667/500000)⟩,
    ⟨areaIndex (5,6,7),true,(67927/500000)⟩,
    ⟨areaIndex (2,4,7),true,(25793/200000)⟩,
    ⟨areaIndex (1,4,9),true,(15791/100000)⟩,
    ⟨areaIndex (1,5,6),true,(62347/500000)⟩,
    ⟨areaIndex (1,4,6),true,(111483/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(5467/31250)⟩,
    ⟨areaIndex (0,4,9),true,(59297/500000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    50] ⟨areaIndex (0,4,8),true,(17779/125000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [61,
    433] ⟨areaIndex (2,3,6),true,(105691/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[479,
    449,
    471,
    478,
    9,
    5,
    425],⟨areaIndex (4,6,9),true,(107163/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[475,
    431,
    9,
    16,
    474,
    26],⟨areaIndex (2,6,8),true,(30767/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[476,
    432,
    10,
    17,
    37,
    437,
    12],⟨areaIndex (3,6,7),true,(14093/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[477,
    433,
    11,
    18,
    36,
    7,
    420],⟨areaIndex (4,6,7),true,(71051/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[478,
    434,
    12,
    19,
    462,
    341,
    25],⟨areaIndex (6,7,8),true,(63111/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[57,
    407,
    460,
    51,
    476,
    472],⟨areaIndex (0,3,9),false,(108271/250000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,3,9),false,(108271/250000)⟩,
    ⟨areaIndex (6,7,8),true,(63111/250000)⟩,
    ⟨areaIndex (4,6,7),true,(71051/500000)⟩,
    ⟨areaIndex (3,6,7),true,(14093/100000)⟩,
    ⟨areaIndex (2,6,8),true,(30767/200000)⟩,
    ⟨areaIndex (4,6,9),true,(107163/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(105691/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(17779/125000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[58,
    408,
    461,
    52,
    17,
    8,
    429],⟨areaIndex (3,5,9),false,(30599/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[59,
    409,
    462,
    53,
    42,
    4,
    427],⟨areaIndex (3,7,9),true,(35693/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[60,
    410,
    463,
    54,
    41,
    4,
    420],⟨areaIndex (4,7,9),false,(406563/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[61,
    411,
    464,
    55,
    41,
    12,
    415],⟨areaIndex (5,7,9),false,(468791/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[62,
    412,
    465,
    56,
    468,
    5],⟨areaIndex (7,8,9),true,(166931/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[468,
    6,
    42,
    472,
    44,
    12],⟨areaIndex (0,4,6),true,(34699/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[469,
    7,
    43,
    473,
    469],⟨areaIndex (0,6,8),false,(263313/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[470,
    8,
    44,
    474,
    485,
    350],⟨areaIndex (2,6,8),false,(415953/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,6,8),false,(415953/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(263313/500000)⟩,
    ⟨areaIndex (0,4,6),true,(34699/200000)⟩,
    ⟨areaIndex (7,8,9),true,(166931/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(468791/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(406563/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(35693/250000)⟩,
    ⟨areaIndex (3,5,9),false,(30599/100000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[471,
    3,
    469,
    59,
    471],⟨areaIndex (0,7,9),false,(612139/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    54,
    61,
    476,
    495,
    468,
    45],⟨areaIndex (1,2,6),true,(12871/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[470,
    446,
    22,
    0,
    44,
    34,
    440],⟨areaIndex (3,6,8),true,(22731/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[460,
    13,
    456,
    24,
    44,
    442,
    9],⟨areaIndex (3,6,9),true,(135577/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[444,
    428,
    437,
    443,
    489,
    6,
    49],⟨areaIndex (0,6,9),true,(38027/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[445,
    429,
    438,
    444,
    54,
    52,
    477],⟨areaIndex (0,7,9),true,(408149/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[446,
    430,
    439,
    445,
    49,
    465,
    46],⟨areaIndex (1,5,9),true,(4953/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[447,
    431,
    440,
    446,
    40,
    453,
    46],⟨areaIndex (2,5,9),true,(168339/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,5,9),true,(168339/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(4953/25000)⟩,
    ⟨areaIndex (0,7,9),true,(408149/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(38027/250000)⟩,
    ⟨areaIndex (3,6,9),true,(135577/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(22731/125000)⟩,
    ⟨areaIndex (1,2,6),true,(12871/100000)⟩,
    ⟨areaIndex (0,7,9),false,(612139/1000000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[448,
    432,
    441,
    447,
    22,
    453,
    20],⟨areaIndex (2,6,9),true,(26587/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[449,
    433,
    442,
    448,
    25,
    441,
    45],⟨areaIndex (5,6,9),true,(149857/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[450,
    434,
    443,
    449,
    34,
    441,
    45],⟨areaIndex (5,7,9),true,(35161/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[451,
    435,
    444,
    450,
    22,
    21,
    20],⟨areaIndex (6,7,9),true,(40347/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[438,
    15,
    436,
    38,
    492,
    58,
    43],⟨areaIndex (0,5,9),true,(139353/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[498,
    42,
    27],⟨areaIndex (0,2,3),true,(3919/12500)⟩⟩,
    .regular ⟨.polynomial 16,[36,
    43,
    458],⟨areaIndex (0,2,5),true,(382773/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[500,
    490,
    26],⟨areaIndex (0,3,7),true,(32693/100000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (0,3,7),true,(32693/100000)⟩,
    ⟨areaIndex (0,2,5),true,(382773/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(3919/12500)⟩,
    ⟨areaIndex (0,5,9),true,(139353/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(40347/250000)⟩,
    ⟨areaIndex (5,7,9),true,(35161/200000)⟩,
    ⟨areaIndex (5,6,9),true,(149857/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(26587/250000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.polynomial 18,[485,
    43,
    449],⟨areaIndex (0,3,8),true,(160469/500000)⟩⟩,
    .regular ⟨.polynomial 19,[19,
    492,
    27],⟨areaIndex (0,4,7),true,(408597/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[40,
    493,
    35],⟨areaIndex (0,5,7),true,(201899/500000)⟩⟩,
    .regular ⟨.polynomial 21,[488,
    14,
    435],⟨areaIndex (0,6,8),true,(84527/250000)⟩⟩,
    .regular ⟨.polynomial 22,[18,
    471,
    11],⟨areaIndex (1,2,9),true,(164029/500000)⟩⟩,
    .regular ⟨.polynomial 23,[41,
    484,
    37],⟨areaIndex (1,3,5),true,(95257/250000)⟩⟩,
    .regular ⟨.polynomial 24,[485,
    474,
    19],⟨areaIndex (1,3,8),true,(45981/125000)⟩⟩,
    .regular ⟨.polynomial 25,[486,
    474,
    19],⟨areaIndex (1,3,9),true,(321577/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (1,3,9),true,(321577/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(45981/125000)⟩,
    ⟨areaIndex (1,3,5),true,(95257/250000)⟩,
    ⟨areaIndex (1,2,9),true,(164029/500000)⟩,
    ⟨areaIndex (0,6,8),true,(84527/250000)⟩,
    ⟨areaIndex (0,5,7),true,(201899/500000)⟩,
    ⟨areaIndex (0,4,7),true,(408597/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(160469/500000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.polynomial 26,[474,
    17,
    443],⟨areaIndex (1,5,8),true,(9603/25000)⟩⟩,
    .regular ⟨.polynomial 27,[53,
    17,
    444],⟨areaIndex (2,5,8),true,(51357/125000)⟩⟩,
    .regular ⟨.polynomial 28,[450,
    39,
    442],⟨areaIndex (4,6,8),true,(293163/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[451,
    53,
    30],⟨areaIndex (4,7,8),true,(3093/8000)⟩⟩,
    .regular ⟨.polynomial 30,[447,
    18,
    444],⟨areaIndex (5,6,8),true,(335857/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[448,
    18,
    32],⟨areaIndex (5,7,8),true,(54467/125000)⟩⟩,
    .regular ⟨.polynomial 0,[501,
    505,
    10],⟨areaIndex (6,7,8),false,(220481/500000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    63,
    517],⟨areaIndex (2,3,5),true,(9509/50000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,3,5),true,(9509/50000)⟩,
    ⟨areaIndex (6,7,8),false,(220481/500000)⟩,
    ⟨areaIndex (5,7,8),true,(54467/125000)⟩,
    ⟨areaIndex (5,6,8),true,(335857/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(3093/8000)⟩,
    ⟨areaIndex (4,6,8),true,(293163/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(51357/125000)⟩,
    ⟨areaIndex (1,5,8),true,(9603/25000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.polynomial 4,[519,
    466,
    15,
    383,
    503],⟨areaIndex (2,3,8),true,(24543/200000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    48,
    520,
    513,
    523],⟨areaIndex (0,5,8),true,(74967/500000)⟩⟩,
    .regular ⟨.polynomial 6,[387,
    14,
    521,
    509,
    505],⟨areaIndex (0,2,6),true,(114833/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[58,
    41,
    29,
    474,
    40],⟨areaIndex (0,3,9),true,(135009/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[59,
    42,
    30,
    475,
    44],⟨areaIndex (4,7,9),true,(126741/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    3,
    20,
    18,
    508],⟨areaIndex (0,3,5),true,(102407/500000)⟩⟩,
    .regular ⟨.polynomial 8,[22,
    8,
    19,
    472,
    509],⟨areaIndex (3,5,7),true,(41283/200000)⟩⟩,
    .regular ⟨.polynomial 33,[26,
    2,
    33,
    469,
    43],⟨areaIndex (0,4,9),true,(29661/250000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,4,9),true,(29661/250000)⟩,
    ⟨areaIndex (3,5,7),true,(41283/200000)⟩,
    ⟨areaIndex (0,3,5),true,(102407/500000)⟩,
    ⟨areaIndex (4,7,9),true,(126741/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(135009/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(114833/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(74967/500000)⟩,
    ⟨areaIndex (2,3,8),true,(24543/200000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 9,[515,
    11,
    20,
    57,
    9],⟨areaIndex (0,5,6),true,(174999/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[513,
    457,
    510,
    50,
    42],⟨areaIndex (7,8,9),true,(33387/200000)⟩⟩,
    .regular ⟨.polynomial 34,[40,
    15,
    494,
    487,
    42],⟨areaIndex (1,4,6),true,(111507/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[41,
    14,
    495,
    487,
    43],⟨areaIndex (1,5,6),true,(62359/500000)⟩⟩,
    .regular ⟨.polynomial 36,[20,
    474,
    37,
    483,
    51],⟨areaIndex (1,4,9),true,(2468/15625)⟩⟩,
    .regular ⟨.polynomial 10,[427,
    17,
    396,
    55,
    14],⟨areaIndex (2,4,7),true,(129013/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[490,
    55,
    428,
    17,
    46],⟨areaIndex (5,6,7),true,(67939/500000)⟩⟩,
    .regular ⟨.polynomial 11,[58,
    18,
    44,
    0,
    16],⟨areaIndex (3,5,6),true,(163373/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,5,6),true,(163373/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(67939/500000)⟩,
    ⟨areaIndex (2,4,7),true,(129013/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(2468/15625)⟩,
    ⟨areaIndex (1,5,6),true,(62359/500000)⟩,
    ⟨areaIndex (1,4,6),true,(111507/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(33387/200000)⟩,
    ⟨areaIndex (0,5,6),true,(174999/1000000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [21,
    49] ⟨areaIndex (0,4,8),true,(71123/500000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [60,
    497] ⟨areaIndex (2,3,6),true,(105699/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[543,
    513,
    535,
    542,
    10,
    5,
    489],⟨areaIndex (4,6,9),true,(53589/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[539,
    495,
    10,
    16,
    538,
    25],⟨areaIndex (2,6,8),true,(153841/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[540,
    496,
    11,
    17,
    36,
    501,
    13],⟨areaIndex (3,6,7),true,(140937/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[541,
    497,
    12,
    18,
    35,
    7,
    484],⟨areaIndex (4,6,7),true,(142141/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[542,
    498,
    13,
    19,
    526,
    405,
    24],⟨areaIndex (6,7,8),true,(252449/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[56,
    471,
    524,
    50,
    540,
    536],⟨areaIndex (0,3,9),false,(216539/500000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,3,9),false,(216539/500000)⟩,
    ⟨areaIndex (6,7,8),true,(252449/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(142141/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(140937/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(153841/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(53589/500000)⟩,
    ⟨areaIndex (2,3,6),true,(105699/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(71123/500000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[57,
    472,
    525,
    51,
    543,
    4],⟨areaIndex (2,8,9),true,(74761/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[58,
    473,
    526,
    52,
    19,
    9,
    494],⟨areaIndex (3,5,9),false,(152979/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[59,
    474,
    527,
    53,
    42,
    5,
    492],⟨areaIndex (3,7,9),true,(17847/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[60,
    475,
    528,
    54,
    41,
    5,
    485],⟨areaIndex (4,7,9),false,(81303/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[61,
    476,
    529,
    55,
    41,
    13,
    480],⟨areaIndex (5,7,9),false,(468757/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[532,
    6,
    41,
    536,
    43,
    12],⟨areaIndex (0,4,6),true,(34717/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[533,
    7,
    42,
    537,
    533],⟨areaIndex (0,6,8),false,(526621/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[534,
    8,
    43,
    538,
    549,
    414],⟨areaIndex (2,6,8),false,(415913/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (2,6,8),false,(415913/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(526621/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(34717/200000)⟩,
    ⟨areaIndex (5,7,9),false,(468757/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(81303/200000)⟩,
    ⟨areaIndex (3,7,9),true,(17847/125000)⟩,
    ⟨areaIndex (3,5,9),false,(152979/500000)⟩,
    ⟨areaIndex (2,8,9),true,(74761/500000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[535,
    22,
    533,
    58,
    535],⟨areaIndex (0,7,9),false,(122427/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    53,
    60,
    540,
    559,
    532,
    44],⟨areaIndex (1,2,6),true,(128711/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[534,
    510,
    22,
    0,
    43,
    33,
    504],⟨areaIndex (3,6,8),true,(181863/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[524,
    13,
    520,
    24,
    43,
    506,
    8],⟨areaIndex (3,6,9),true,(135593/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[508,
    492,
    501,
    507,
    553,
    6,
    48],⟨areaIndex (0,6,9),true,(15213/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[509,
    493,
    502,
    508,
    53,
    51,
    541],⟨areaIndex (0,7,9),true,(40819/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[510,
    494,
    503,
    509,
    48,
    529,
    45],⟨areaIndex (1,5,9),true,(39629/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[511,
    495,
    504,
    510,
    39,
    517,
    45],⟨areaIndex (2,5,9),true,(3367/20000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,5,9),true,(3367/20000)⟩,
    ⟨areaIndex (1,5,9),true,(39629/200000)⟩,
    ⟨areaIndex (0,7,9),true,(40819/100000)⟩,
    ⟨areaIndex (0,6,9),true,(15213/100000)⟩,
    ⟨areaIndex (3,6,9),true,(135593/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(181863/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128711/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(122427/200000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[512,
    496,
    505,
    511,
    22,
    517,
    20],⟨areaIndex (2,6,9),true,(106351/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[513,
    497,
    506,
    512,
    25,
    505,
    44],⟨areaIndex (5,6,9),true,(149867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[514,
    498,
    507,
    513,
    35,
    505,
    44],⟨areaIndex (5,7,9),true,(35163/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[515,
    499,
    508,
    514,
    22,
    21,
    20],⟨areaIndex (6,7,9),true,(807/5000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[502,
    34,
    500,
    39,
    556,
    57,
    42],⟨areaIndex (0,5,9),true,(223/1600)⟩⟩,
    .regular ⟨.polynomial 15,[562,
    42,
    27],⟨areaIndex (0,2,3),true,(78383/250000)⟩⟩,
    .regular ⟨.polynomial 16,[37,
    43,
    522],⟨areaIndex (0,2,5),true,(23927/62500)⟩⟩,
    .regular ⟨.polynomial 17,[564,
    554,
    26],⟨areaIndex (0,3,7),true,(326937/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (0,3,7),true,(326937/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(23927/62500)⟩,
    ⟨areaIndex (0,2,3),true,(78383/250000)⟩,
    ⟨areaIndex (0,5,9),true,(223/1600)⟩,
    ⟨areaIndex (6,7,9),true,(807/5000)⟩,
    ⟨areaIndex (5,7,9),true,(35163/200000)⟩,
    ⟨areaIndex (5,6,9),true,(149867/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(106351/1000000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.polynomial 18,[549,
    44,
    513],⟨areaIndex (0,3,8),true,(321009/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[19,
    556,
    27],⟨areaIndex (0,4,7),true,(204363/500000)⟩⟩,
    .regular ⟨.polynomial 20,[41,
    557,
    35],⟨areaIndex (0,5,7),true,(403877/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[552,
    14,
    499],⟨areaIndex (0,6,8),true,(33813/100000)⟩⟩,
    .regular ⟨.polynomial 22,[18,
    535,
    11],⟨areaIndex (1,2,9),true,(164031/500000)⟩⟩,
    .regular ⟨.polynomial 23,[41,
    548,
    37],⟨areaIndex (1,3,5),true,(381091/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[549,
    538,
    19],⟨areaIndex (1,3,8),true,(367863/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[550,
    538,
    19],⟨areaIndex (1,3,9),true,(321593/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (1,3,9),true,(321593/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(367863/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(381091/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(164031/500000)⟩,
    ⟨areaIndex (0,6,8),true,(33813/100000)⟩,
    ⟨areaIndex (0,5,7),true,(403877/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(204363/500000)⟩,
    ⟨areaIndex (0,3,8),true,(321009/1000000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.polynomial 26,[538,
    17,
    507],⟨areaIndex (1,5,8),true,(76829/200000)⟩⟩,
    .regular ⟨.polynomial 27,[32,
    17,
    508],⟨areaIndex (2,5,8),true,(51359/125000)⟩⟩,
    .regular ⟨.polynomial 28,[514,
    39,
    506],⟨areaIndex (4,6,8),true,(146589/500000)⟩⟩,
    .regular ⟨.polynomial 29,[515,
    54,
    49],⟨areaIndex (4,7,8),true,(96669/250000)⟩⟩,
    .regular ⟨.polynomial 30,[511,
    18,
    508],⟨areaIndex (5,6,8),true,(335867/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[512,
    18,
    51],⟨areaIndex (5,7,8),true,(1743/4000)⟩⟩,
    .regular ⟨.polynomial 0,[565,
    569,
    10],⟨areaIndex (6,7,8),false,(22047/50000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    62,
    581],⟨areaIndex (2,3,5),true,(95103/500000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,3,5),true,(95103/500000)⟩,
    ⟨areaIndex (6,7,8),false,(22047/50000)⟩,
    ⟨areaIndex (5,7,8),true,(1743/4000)⟩,
    ⟨areaIndex (5,6,8),true,(335867/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(96669/250000)⟩,
    ⟨areaIndex (4,6,8),true,(146589/500000)⟩,
    ⟨areaIndex (2,5,8),true,(51359/125000)⟩,
    ⟨areaIndex (1,5,8),true,(76829/200000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.polynomial 4,[583,
    530,
    15,
    447,
    567],⟨areaIndex (2,3,8),true,(4909/40000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    48,
    584,
    577,
    587],⟨areaIndex (0,5,8),true,(2343/15625)⟩⟩,
    .regular ⟨.polynomial 38,[63,
    8,
    585,
    542,
    586],⟨areaIndex (2,6,8),true,(38461/250000)⟩⟩,
    .regular ⟨.polynomial 6,[452,
    15,
    586,
    574,
    570],⟨areaIndex (0,2,6),true,(22967/200000)⟩⟩,
    .regular ⟨.polynomial 39,[587,
    516,
    569,
    1,
    37],⟨areaIndex (2,8,9),true,(37381/250000)⟩⟩,
    .regular ⟨.polynomial 32,[61,
    42,
    31,
    540,
    41],⟨areaIndex (0,3,9),true,(135053/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[62,
    43,
    32,
    541,
    46],⟨areaIndex (4,7,9),true,(126769/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[23,
    5,
    22,
    20,
    574],⟨areaIndex (0,3,5),true,(204883/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (0,3,5),true,(204883/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(126769/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(135053/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(37381/250000)⟩,
    ⟨areaIndex (0,2,6),true,(22967/200000)⟩,
    ⟨areaIndex (2,6,8),true,(38461/250000)⟩,
    ⟨areaIndex (0,5,8),true,(2343/15625)⟩,
    ⟨areaIndex (2,3,8),true,(4909/40000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.polynomial 8,[24,
    10,
    21,
    538,
    575],⟨areaIndex (3,5,7),true,(6451/31250)⟩⟩,
    .regular ⟨.polynomial 33,[28,
    2,
    35,
    535,
    44],⟨areaIndex (0,4,9),true,(4747/40000)⟩⟩,
    .regular ⟨.polynomial 9,[581,
    13,
    22,
    59,
    11],⟨areaIndex (0,5,6),true,(35007/200000)⟩⟩,
    .regular ⟨.polynomial 34,[41,
    16,
    559,
    552,
    43],⟨areaIndex (1,4,6),true,(111523/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[42,
    15,
    560,
    552,
    44],⟨areaIndex (1,5,6),true,(62367/500000)⟩⟩,
    .regular ⟨.polynomial 36,[21,
    539,
    38,
    548,
    51],⟨areaIndex (1,4,9),true,(157981/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[492,
    18,
    461,
    56,
    15],⟨areaIndex (2,4,7),true,(129043/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[555,
    56,
    493,
    18,
    47],⟨areaIndex (5,6,7),true,(27179/200000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (5,6,7),true,(27179/200000)⟩,
    ⟨areaIndex (2,4,7),true,(129043/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(157981/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(62367/500000)⟩,
    ⟨areaIndex (1,4,6),true,(111523/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(35007/200000)⟩,
    ⟨areaIndex (0,4,9),true,(4747/40000)⟩,
    ⟨areaIndex (3,5,7),true,(6451/31250)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.polynomial 11,[59,
    19,
    45,
    0,
    17],⟨areaIndex (3,5,6),true,(163401/1000000)⟩⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    50] ⟨areaIndex (0,4,8),true,(28451/200000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [61,
    562] ⟨areaIndex (2,3,6),true,(21141/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[608,
    578,
    600,
    607,
    9,
    5,
    554],⟨areaIndex (4,6,9),true,(107187/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[604,
    560,
    9,
    16,
    603,
    26],⟨areaIndex (2,6,8),true,(30769/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[605,
    561,
    10,
    17,
    37,
    566,
    12],⟨areaIndex (3,6,7),true,(140941/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[606,
    562,
    11,
    18,
    36,
    7,
    549],⟨areaIndex (4,6,7),true,(71083/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[607,
    563,
    12,
    19,
    591,
    470,
    25],⟨areaIndex (6,7,8),true,(63113/250000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (6,7,8),true,(63113/250000)⟩,
    ⟨areaIndex (4,6,7),true,(71083/500000)⟩,
    ⟨areaIndex (3,6,7),true,(140941/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(30769/200000)⟩,
    ⟨areaIndex (4,6,9),true,(107187/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(21141/200000)⟩,
    ⟨areaIndex (0,4,8),true,(28451/200000)⟩,
    ⟨areaIndex (3,5,6),true,(163401/1000000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[57,
    536,
    589,
    51,
    605,
    601],⟨areaIndex (0,3,9),false,(108269/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[58,
    537,
    590,
    52,
    17,
    8,
    558],⟨areaIndex (3,5,9),false,(152969/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[59,
    538,
    591,
    53,
    42,
    4,
    556],⟨areaIndex (3,7,9),true,(71389/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[60,
    539,
    592,
    54,
    41,
    4,
    549],⟨areaIndex (4,7,9),false,(101621/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[61,
    540,
    593,
    55,
    41,
    12,
    544],⟨areaIndex (5,7,9),false,(7324/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[62,
    541,
    594,
    56,
    597,
    5],⟨areaIndex (7,8,9),true,(83469/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[597,
    6,
    42,
    601,
    44,
    12],⟨areaIndex (0,4,6),true,(173647/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[598,
    7,
    43,
    602,
    598],⟨areaIndex (0,6,8),false,(263309/500000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,6,8),false,(263309/500000)⟩,
    ⟨areaIndex (0,4,6),true,(173647/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(83469/500000)⟩,
    ⟨areaIndex (5,7,9),false,(7324/15625)⟩,
    ⟨areaIndex (4,7,9),false,(101621/250000)⟩,
    ⟨areaIndex (3,7,9),true,(71389/500000)⟩,
    ⟨areaIndex (3,5,9),false,(152969/500000)⟩,
    ⟨areaIndex (0,3,9),false,(108269/250000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[599,
    8,
    44,
    603,
    614,
    479],⟨areaIndex (2,6,8),false,(207943/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[600,
    3,
    598,
    59,
    600],⟨areaIndex (0,7,9),false,(153033/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    54,
    61,
    605,
    624,
    597,
    45],⟨areaIndex (1,2,6),true,(16089/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[599,
    575,
    22,
    0,
    44,
    34,
    569],⟨areaIndex (3,6,8),true,(11367/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[589,
    13,
    585,
    24,
    44,
    571,
    9],⟨areaIndex (3,6,9),true,(135603/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[573,
    557,
    566,
    572,
    618,
    6,
    49],⟨areaIndex (0,6,9),true,(30429/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[574,
    558,
    567,
    573,
    54,
    52,
    606],⟨areaIndex (0,7,9),true,(204109/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[575,
    559,
    568,
    574,
    49,
    594,
    46],⟨areaIndex (1,5,9),true,(198161/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (1,5,9),true,(198161/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(204109/500000)⟩,
    ⟨areaIndex (0,6,9),true,(30429/200000)⟩,
    ⟨areaIndex (3,6,9),true,(135603/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(11367/62500)⟩,
    ⟨areaIndex (1,2,6),true,(16089/125000)⟩,
    ⟨areaIndex (0,7,9),false,(153033/250000)⟩,
    ⟨areaIndex (2,6,8),false,(207943/500000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[576,
    560,
    569,
    575,
    40,
    582,
    46],⟨areaIndex (2,5,9),true,(84179/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[577,
    561,
    570,
    576,
    22,
    582,
    20],⟨areaIndex (2,6,9),true,(106353/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[578,
    562,
    571,
    577,
    25,
    570,
    45],⟨areaIndex (5,6,9),true,(74937/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[579,
    563,
    572,
    578,
    34,
    570,
    45],⟨areaIndex (5,7,9),true,(175821/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[580,
    564,
    573,
    579,
    22,
    21,
    20],⟨areaIndex (6,7,9),true,(2522/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[567,
    15,
    565,
    38,
    621,
    58,
    43],⟨areaIndex (0,5,9),true,(13939/100000)⟩⟩,
    .regular ⟨.polynomial 15,[627,
    42,
    27],⟨areaIndex (0,2,3),true,(15677/50000)⟩⟩,
    .regular ⟨.polynomial 16,[36,
    43,
    587],⟨areaIndex (0,2,5),true,(38287/100000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,2,5),true,(38287/100000)⟩,
    ⟨areaIndex (0,2,3),true,(15677/50000)⟩,
    ⟨areaIndex (0,5,9),true,(13939/100000)⟩,
    ⟨areaIndex (6,7,9),true,(2522/15625)⟩,
    ⟨areaIndex (5,7,9),true,(175821/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(74937/500000)⟩,
    ⟨areaIndex (2,6,9),true,(106353/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(84179/500000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.polynomial 17,[629,
    619,
    26],⟨areaIndex (0,3,7),true,(326941/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[614,
    43,
    578],⟨areaIndex (0,3,8),true,(321053/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[19,
    621,
    27],⟨areaIndex (0,4,7),true,(408813/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[40,
    622,
    35],⟨areaIndex (0,5,7),true,(40393/100000)⟩⟩,
    .regular ⟨.polynomial 21,[617,
    14,
    564],⟨areaIndex (0,6,8),true,(67629/200000)⟩⟩,
    .regular ⟨.polynomial 22,[18,
    600,
    11],⟨areaIndex (1,2,9),true,(65613/200000)⟩⟩,
    .regular ⟨.polynomial 23,[41,
    613,
    37],⟨areaIndex (1,3,5),true,(76227/200000)⟩⟩,
    .regular ⟨.polynomial 24,[614,
    603,
    19],⟨areaIndex (1,3,8),true,(5748/15625)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (1,3,8),true,(5748/15625)⟩,
    ⟨areaIndex (1,3,5),true,(76227/200000)⟩,
    ⟨areaIndex (1,2,9),true,(65613/200000)⟩,
    ⟨areaIndex (0,6,8),true,(67629/200000)⟩,
    ⟨areaIndex (0,5,7),true,(40393/100000)⟩,
    ⟨areaIndex (0,4,7),true,(408813/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(321053/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(326941/1000000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.polynomial 25,[615,
    603,
    19],⟨areaIndex (1,3,9),true,(321603/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[603,
    17,
    572],⟨areaIndex (1,5,8),true,(384161/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[53,
    17,
    573],⟨areaIndex (2,5,8),true,(205441/500000)⟩⟩,
    .regular ⟨.polynomial 28,[579,
    39,
    571],⟨areaIndex (4,6,8),true,(293187/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[580,
    53,
    30],⟨areaIndex (4,7,8),true,(386707/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[576,
    18,
    573],⟨areaIndex (5,6,8),true,(167937/500000)⟩⟩,
    .regular ⟨.polynomial 31,[577,
    18,
    32],⟨areaIndex (5,7,8),true,(435759/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[630,
    634,
    10],⟨areaIndex (6,7,8),false,(17637/40000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (6,7,8),false,(17637/40000)⟩,
    ⟨areaIndex (5,7,8),true,(435759/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(167937/500000)⟩,
    ⟨areaIndex (4,7,8),true,(386707/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(293187/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(205441/500000)⟩,
    ⟨areaIndex (1,5,8),true,(384161/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(321603/1000000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.polynomial 2,[17,
    5,
    16,
    63,
    646],⟨areaIndex (2,3,5),true,(95111/500000)⟩⟩,
    .regular ⟨.polynomial 4,[648,
    595,
    15,
    512,
    632],⟨areaIndex (2,3,8),true,(30683/250000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    48,
    649,
    642,
    652],⟨areaIndex (0,5,8),true,(149963/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[63,
    8,
    650,
    607,
    651],⟨areaIndex (2,6,8),true,(76923/500000)⟩⟩,
    .regular ⟨.polynomial 6,[517,
    15,
    651,
    639,
    635],⟨areaIndex (0,2,6),true,(114837/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[652,
    581,
    634,
    1,
    37],⟨areaIndex (2,8,9),true,(5981/40000)⟩⟩,
    .regular ⟨.polynomial 32,[60,
    43,
    31,
    605,
    42],⟨areaIndex (0,3,9),true,(135081/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[61,
    44,
    32,
    606,
    46],⟨areaIndex (4,7,9),true,(126787/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (4,7,9),true,(126787/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(135081/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(5981/40000)⟩,
    ⟨areaIndex (0,2,6),true,(114837/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(76923/500000)⟩,
    ⟨areaIndex (0,5,8),true,(149963/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(30683/250000)⟩,
    ⟨areaIndex (2,3,5),true,(95111/500000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.regular ⟨.polynomial 7,[23,
    5,
    22,
    20,
    639],⟨areaIndex (0,3,5),true,(3202/15625)⟩⟩,
    .regular ⟨.polynomial 8,[24,
    10,
    21,
    603,
    640],⟨areaIndex (3,5,7),true,(206443/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[28,
    2,
    35,
    600,
    45],⟨areaIndex (0,4,9),true,(14837/125000)⟩⟩,
    .regular ⟨.polynomial 9,[646,
    13,
    22,
    59,
    11],⟨areaIndex (0,5,6),true,(8753/50000)⟩⟩,
    .regular ⟨.polynomial 40,[644,
    588,
    641,
    52,
    44],⟨areaIndex (7,8,9),true,(166939/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[42,
    17,
    625,
    618,
    44],⟨areaIndex (1,4,6),true,(55767/500000)⟩⟩,
    .regular ⟨.polynomial 35,[43,
    16,
    626,
    618,
    45],⟨areaIndex (1,5,6),true,(24949/200000)⟩⟩,
    .regular ⟨.polynomial 36,[22,
    605,
    39,
    614,
    53],⟨areaIndex (1,4,9),true,(157999/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (1,4,9),true,(157999/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(24949/200000)⟩,
    ⟨areaIndex (1,4,6),true,(55767/500000)⟩,
    ⟨areaIndex (7,8,9),true,(166939/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(8753/50000)⟩,
    ⟨areaIndex (0,4,9),true,(14837/125000)⟩,
    ⟨areaIndex (3,5,7),true,(206443/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(3202/15625)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.polynomial 10,[558,
    19,
    527,
    57,
    16],⟨areaIndex (2,4,7),true,(64531/500000)⟩⟩,
    .regular ⟨.polynomial 37,[621,
    57,
    559,
    19,
    48],⟨areaIndex (5,6,7),true,(67953/500000)⟩⟩,
    .regular ⟨.polynomial 11,[60,
    20,
    46,
    0,
    18],⟨areaIndex (3,5,6),true,(163419/1000000)⟩⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [23,
    51] ⟨areaIndex (0,4,8),true,(7113/50000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [62,
    628] ⟨areaIndex (2,3,6),true,(26427/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[674,
    644,
    666,
    673,
    10,
    5,
    620],⟨areaIndex (4,6,9),true,(107193/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[670,
    626,
    10,
    17,
    37,
    631,
    12],⟨areaIndex (3,6,7),true,(140943/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[671,
    627,
    11,
    18,
    36,
    6,
    614],⟨areaIndex (4,6,7),true,(142183/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (4,6,7),true,(142183/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(140943/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(107193/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(26427/250000)⟩,
    ⟨areaIndex (0,4,8),true,(7113/50000)⟩,
    ⟨areaIndex (3,5,6),true,(163419/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(67953/500000)⟩,
    ⟨areaIndex (2,4,7),true,(64531/500000)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[672,
    628,
    12,
    19,
    656,
    535,
    25],⟨areaIndex (6,7,8),true,(50491/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[57,
    601,
    654,
    51,
    670,
    666],⟨areaIndex (0,3,9),false,(216537/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[58,
    602,
    655,
    52,
    17,
    7,
    623],⟨areaIndex (3,5,9),false,(12237/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[59,
    603,
    656,
    53,
    42,
    4,
    621],⟨areaIndex (3,7,9),true,(7139/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[60,
    604,
    657,
    54,
    41,
    4,
    614],⟨areaIndex (4,7,9),false,(6351/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[61,
    605,
    658,
    55,
    41,
    11,
    609],⟨areaIndex (5,7,9),false,(468723/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[661,
    5,
    41,
    665,
    43,
    10],⟨areaIndex (0,4,6),true,(21711/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[662,
    6,
    42,
    666,
    662],⟨areaIndex (0,6,8),false,(105323/200000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (0,6,8),false,(105323/200000)⟩,
    ⟨areaIndex (0,4,6),true,(21711/125000)⟩,
    ⟨areaIndex (5,7,9),false,(468723/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(6351/15625)⟩,
    ⟨areaIndex (3,7,9),true,(7139/50000)⟩,
    ⟨areaIndex (3,5,9),false,(12237/40000)⟩,
    ⟨areaIndex (0,3,9),false,(216537/500000)⟩,
    ⟨areaIndex (6,7,8),true,(50491/200000)⟩] ++ state74
theorem checked75 : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[663,
    7,
    43,
    667,
    678,
    543],⟨areaIndex (2,6,8),false,(103967/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[664,
    20,
    662,
    58,
    664],⟨areaIndex (0,7,9),false,(612131/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    53,
    60,
    669,
    688,
    661,
    44],⟨areaIndex (1,2,6),true,(128713/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[663,
    639,
    20,
    0,
    43,
    33,
    633],⟨areaIndex (3,6,8),true,(90939/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[653,
    12,
    649,
    22,
    43,
    635,
    8],⟨areaIndex (3,6,9),true,(135609/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[637,
    621,
    630,
    636,
    682,
    6,
    48],⟨areaIndex (0,6,9),true,(30431/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[638,
    622,
    631,
    637,
    53,
    51,
    670],⟨areaIndex (0,7,9),true,(102059/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[639,
    623,
    632,
    638,
    48,
    658,
    45],⟨areaIndex (1,5,9),true,(49543/250000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (1,5,9),true,(49543/250000)⟩,
    ⟨areaIndex (0,7,9),true,(102059/250000)⟩,
    ⟨areaIndex (0,6,9),true,(30431/200000)⟩,
    ⟨areaIndex (3,6,9),true,(135609/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(90939/500000)⟩,
    ⟨areaIndex (1,2,6),true,(128713/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(612131/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(103967/250000)⟩] ++ state75
theorem checked76 : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[640,
    624,
    633,
    639,
    39,
    646,
    45],⟨areaIndex (2,5,9),true,(168363/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[641,
    625,
    634,
    640,
    22,
    633,
    43],⟨areaIndex (5,6,9),true,(149879/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[642,
    626,
    635,
    641,
    32,
    633,
    43],⟨areaIndex (5,7,9),true,(10989/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[629,
    30,
    627,
    35,
    683,
    55,
    40],⟨areaIndex (0,5,9),true,(139399/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[689,
    39,
    23],⟨areaIndex (0,2,3),true,(62709/200000)⟩⟩,
    .regular ⟨.polynomial 16,[33,
    40,
    649],⟨areaIndex (0,2,5),true,(382897/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[691,
    681,
    23],⟨areaIndex (0,3,7),true,(326943/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[676,
    40,
    640],⟨areaIndex (0,3,8),true,(321081/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (0,3,8),true,(321081/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(326943/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(382897/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(62709/200000)⟩,
    ⟨areaIndex (0,5,9),true,(139399/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(10989/62500)⟩,
    ⟨areaIndex (5,6,9),true,(149879/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(168363/1000000)⟩] ++ state76
theorem checked77 : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step := [.regular ⟨.polynomial 19,[17,
    683,
    24],⟨areaIndex (0,4,7),true,(408871/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[37,
    684,
    31],⟨areaIndex (0,5,7),true,(201983/500000)⟩⟩,
    .regular ⟨.polynomial 21,[679,
    12,
    626],⟨areaIndex (0,6,8),true,(67631/200000)⟩⟩,
    .regular ⟨.polynomial 23,[36,
    674,
    32],⟨areaIndex (1,3,5),true,(95291/250000)⟩⟩,
    .regular ⟨.polynomial 24,[675,
    664,
    16],⟨areaIndex (1,3,8),true,(183939/500000)⟩⟩,
    .regular ⟨.polynomial 25,[676,
    664,
    16],⟨areaIndex (1,3,9),true,(321609/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[664,
    14,
    633],⟨areaIndex (1,5,8),true,(96043/250000)⟩⟩,
    .regular ⟨.polynomial 27,[49,
    14,
    634],⟨areaIndex (2,5,8),true,(51361/125000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,5,8),true,(51361/125000)⟩,
    ⟨areaIndex (1,5,8),true,(96043/250000)⟩,
    ⟨areaIndex (1,3,9),true,(321609/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(183939/500000)⟩,
    ⟨areaIndex (1,3,5),true,(95291/250000)⟩,
    ⟨areaIndex (0,6,8),true,(67631/200000)⟩,
    ⟨areaIndex (0,5,7),true,(201983/500000)⟩,
    ⟨areaIndex (0,4,7),true,(408871/1000000)⟩] ++ state77
theorem checked78 : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step := [.regular ⟨.polynomial 28,[640,
    34,
    632],⟨areaIndex (4,6,8),true,(293193/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[641,
    49,
    44],⟨areaIndex (4,7,8),true,(193363/500000)⟩⟩,
    .regular ⟨.polynomial 30,[637,
    16,
    634],⟨areaIndex (5,6,8),true,(335879/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[638,
    16,
    46],⟨areaIndex (5,7,8),true,(435763/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[691,
    695,
    9],⟨areaIndex (6,7,8),false,(88183/200000)⟩⟩,
    .regular ⟨.polynomial 2,[16,
    5,
    15,
    59,
    707],⟨areaIndex (2,3,5),true,(190233/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[709,
    656,
    14,
    573,
    693],⟨areaIndex (2,3,8),true,(7671/62500)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    43,
    710,
    703,
    713],⟨areaIndex (0,5,8),true,(14997/100000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (0,5,8),true,(14997/100000)⟩,
    ⟨areaIndex (2,3,8),true,(7671/62500)⟩,
    ⟨areaIndex (2,3,5),true,(190233/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(88183/200000)⟩,
    ⟨areaIndex (5,7,8),true,(435763/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(335879/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(193363/500000)⟩,
    ⟨areaIndex (4,6,8),true,(293193/1000000)⟩] ++ state78
theorem checked79 : replayFast facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step := [.regular ⟨.polynomial 38,[59,
    8,
    711,
    668,
    712],⟨areaIndex (2,6,8),true,(19231/125000)⟩⟩,
    .regular ⟨.polynomial 6,[578,
    14,
    712,
    700,
    696],⟨areaIndex (0,2,6),true,(114839/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[713,
    642,
    695,
    1,
    34],⟨areaIndex (2,8,9),true,(74763/500000)⟩⟩,
    .regular ⟨.polynomial 32,[56,
    39,
    28,
    666,
    38],⟨areaIndex (0,3,9),true,(1351/10000)⟩⟩,
    .regular ⟨.polynomial 32,[57,
    40,
    29,
    667,
    42],⟨areaIndex (4,7,9),true,(126799/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[22,
    5,
    21,
    19,
    700],⟨areaIndex (0,3,5),true,(204957/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[23,
    10,
    20,
    664,
    701],⟨areaIndex (3,5,7),true,(206449/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[27,
    2,
    32,
    661,
    41],⟨areaIndex (0,4,9),true,(29677/250000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,4,9),true,(29677/250000)⟩,
    ⟨areaIndex (3,5,7),true,(206449/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(204957/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(126799/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(1351/10000)⟩,
    ⟨areaIndex (2,8,9),true,(74763/500000)⟩,
    ⟨areaIndex (0,2,6),true,(114839/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(19231/125000)⟩] ++ state79
theorem checked80 : replayFast facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step := [.regular ⟨.polynomial 41,[23,
    21,
    52,
    707,
    703],⟨areaIndex (0,4,6),true,(34743/200000)⟩⟩,
    .regular ⟨.polynomial 9,[708,
    14,
    22,
    55,
    12],⟨areaIndex (0,5,6),true,(43769/250000)⟩⟩,
    .regular ⟨.polynomial 40,[706,
    650,
    703,
    49,
    42],⟨areaIndex (7,8,9),true,(8347/50000)⟩⟩,
    .regular ⟨.polynomial 34,[40,
    18,
    687,
    680,
    42],⟨areaIndex (1,4,6),true,(55771/500000)⟩⟩,
    .regular ⟨.polynomial 35,[41,
    17,
    688,
    680,
    43],⟨areaIndex (1,5,6),true,(124753/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[23,
    667,
    37,
    676,
    50],⟨areaIndex (1,4,9),true,(158011/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[620,
    20,
    589,
    54,
    17],⟨areaIndex (2,4,7),true,(64537/500000)⟩⟩,
    .regular ⟨.polynomial 37,[683,
    54,
    621,
    20,
    46],⟨areaIndex (5,6,7),true,(67957/500000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (5,6,7),true,(67957/500000)⟩,
    ⟨areaIndex (2,4,7),true,(64537/500000)⟩,
    ⟨areaIndex (1,4,9),true,(158011/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(124753/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(55771/500000)⟩,
    ⟨areaIndex (7,8,9),true,(8347/50000)⟩,
    ⟨areaIndex (0,5,6),true,(43769/250000)⟩,
    ⟨areaIndex (0,4,6),true,(34743/200000)⟩] ++ state80
theorem checked81 : replayFast facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step := [.regular ⟨.polynomial 11,[57,
    21,
    44,
    0,
    19],⟨areaIndex (3,5,6),true,(163431/1000000)⟩⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [24,
    49] ⟨areaIndex (0,4,8),true,(17783/125000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [59,
    690] ⟨areaIndex (2,3,6),true,(105709/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[736,
    706,
    728,
    735,
    11,
    5,
    682],⟨areaIndex (4,6,9),true,(107197/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[732,
    688,
    10,
    18,
    731,
    28],⟨areaIndex (2,6,8),true,(3077/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[733,
    689,
    11,
    19,
    38,
    694,
    14],⟨areaIndex (3,6,7),true,(28189/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[734,
    690,
    12,
    20,
    37,
    7,
    677],⟨areaIndex (4,6,7),true,(71097/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[735,
    691,
    13,
    21,
    719,
    598,
    27],⟨areaIndex (6,7,8),true,(31557/125000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (6,7,8),true,(31557/125000)⟩,
    ⟨areaIndex (4,6,7),true,(71097/500000)⟩,
    ⟨areaIndex (3,6,7),true,(28189/200000)⟩,
    ⟨areaIndex (2,6,8),true,(3077/20000)⟩,
    ⟨areaIndex (4,6,9),true,(107197/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(105709/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(17783/125000)⟩,
    ⟨areaIndex (3,5,6),true,(163431/1000000)⟩] ++ state81
theorem checked82 : replayFast facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[56,
    664,
    717,
    50,
    733,
    729],⟨areaIndex (0,3,9),false,(433073/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[57,
    665,
    718,
    51,
    19,
    8,
    686],⟨areaIndex (3,5,9),false,(305917/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[58,
    666,
    719,
    52,
    43,
    4,
    684],⟨areaIndex (3,7,9),true,(142781/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[59,
    667,
    720,
    53,
    42,
    4,
    677],⟨areaIndex (4,7,9),false,(8129/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[60,
    668,
    721,
    54,
    42,
    12,
    672],⟨areaIndex (5,7,9),false,(468713/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[724,
    5,
    42,
    728,
    724],⟨areaIndex (0,6,8),false,(263307/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[725,
    6,
    43,
    729,
    740,
    605],⟨areaIndex (2,6,8),false,(25991/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[723,
    699,
    18,
    60,
    42,
    32,
    693],⟨areaIndex (3,6,8),true,(181881/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (3,6,8),true,(181881/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(25991/62500)⟩,
    ⟨areaIndex (0,6,8),false,(263307/500000)⟩,
    ⟨areaIndex (5,7,9),false,(468713/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(8129/20000)⟩,
    ⟨areaIndex (3,7,9),true,(142781/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(305917/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(433073/1000000)⟩] ++ state82
theorem checked83 : replayFast facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[713,
    9,
    709,
    20,
    42,
    695,
    5],⟨areaIndex (3,6,9),true,(67807/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[697,
    681,
    690,
    696,
    742,
    24,
    46],⟨areaIndex (0,6,9),true,(76081/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[698,
    682,
    691,
    697,
    51,
    49,
    730],⟨areaIndex (0,7,9),true,(51031/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[699,
    683,
    692,
    698,
    47,
    718,
    44],⟨areaIndex (1,5,9),true,(198179/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[700,
    684,
    693,
    699,
    38,
    706,
    44],⟨areaIndex (2,5,9),true,(84183/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[701,
    685,
    694,
    700,
    20,
    693,
    42],⟨areaIndex (5,6,9),true,(74941/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[702,
    686,
    695,
    701,
    31,
    693,
    42],⟨areaIndex (5,7,9),true,(87913/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[689,
    28,
    687,
    34,
    743,
    53,
    39],⟨areaIndex (0,5,9),true,(27881/200000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (0,5,9),true,(27881/200000)⟩,
    ⟨areaIndex (5,7,9),true,(87913/500000)⟩,
    ⟨areaIndex (5,6,9),true,(74941/500000)⟩,
    ⟨areaIndex (2,5,9),true,(84183/500000)⟩,
    ⟨areaIndex (1,5,9),true,(198179/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(51031/125000)⟩,
    ⟨areaIndex (0,6,9),true,(76081/500000)⟩,
    ⟨areaIndex (3,6,9),true,(67807/500000)⟩] ++ state83
theorem checked84 : replayFast facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step := [.regular ⟨.polynomial 15,[749,
    38,
    21],⟨areaIndex (0,2,3),true,(78387/250000)⟩⟩,
    .regular ⟨.polynomial 16,[31,
    39,
    709],⟨areaIndex (0,2,5),true,(76583/200000)⟩⟩,
    .regular ⟨.polynomial 17,[751,
    741,
    20],⟨areaIndex (0,3,7),true,(65389/200000)⟩⟩,
    .regular ⟨.polynomial 18,[736,
    39,
    700],⟨areaIndex (0,3,8),true,(3211/10000)⟩⟩,
    .regular ⟨.polynomial 19,[35,
    743,
    21],⟨areaIndex (0,4,7),true,(408909/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[35,
    744,
    29],⟨areaIndex (0,5,7),true,(40399/100000)⟩⟩,
    .regular ⟨.polynomial 21,[739,
    12,
    686],⟨areaIndex (0,6,8),true,(169081/500000)⟩⟩,
    .regular ⟨.polynomial 23,[34,
    734,
    30],⟨areaIndex (1,3,5),true,(5956/15625)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (1,3,5),true,(5956/15625)⟩,
    ⟨areaIndex (0,6,8),true,(169081/500000)⟩,
    ⟨areaIndex (0,5,7),true,(40399/100000)⟩,
    ⟨areaIndex (0,4,7),true,(408909/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(3211/10000)⟩,
    ⟨areaIndex (0,3,7),true,(65389/200000)⟩,
    ⟨areaIndex (0,2,5),true,(76583/200000)⟩,
    ⟨areaIndex (0,2,3),true,(78387/250000)⟩] ++ state84
theorem checked85 : replayFast facts clauses state84 steps85 = some state85 := by decide +kernel

def steps86 : List Step := [.regular ⟨.polynomial 24,[735,
    724,
    16],⟨areaIndex (1,3,8),true,(367881/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[736,
    724,
    16],⟨areaIndex (1,3,9),true,(160807/500000)⟩⟩,
    .regular ⟨.polynomial 26,[724,
    14,
    693],⟨areaIndex (1,5,8),true,(384179/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[48,
    14,
    694],⟨areaIndex (2,5,8),true,(102723/250000)⟩⟩,
    .regular ⟨.polynomial 28,[700,
    32,
    692],⟨areaIndex (4,6,8),true,(293197/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[701,
    48,
    42],⟨areaIndex (4,7,8),true,(386739/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[697,
    16,
    694],⟨areaIndex (5,6,8),true,(167941/500000)⟩⟩,
    .regular ⟨.polynomial 31,[698,
    16,
    44],⟨areaIndex (5,7,8),true,(217883/500000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (5,7,8),true,(217883/500000)⟩,
    ⟨areaIndex (5,6,8),true,(167941/500000)⟩,
    ⟨areaIndex (4,7,8),true,(386739/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(293197/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(102723/250000)⟩,
    ⟨areaIndex (1,5,8),true,(384179/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(160807/500000)⟩,
    ⟨areaIndex (1,3,8),true,(367881/1000000)⟩] ++ state85
theorem checked86 : replayFast facts clauses state85 steps86 = some state86 := by decide +kernel

def steps87 : List Step := [.regular ⟨.polynomial 0,[751,
    755,
    9],⟨areaIndex (6,7,8),false,(110227/250000)⟩⟩,
    .regular ⟨.polynomial 2,[16,
    5,
    15,
    58,
    767],⟨areaIndex (2,3,5),true,(1189/6250)⟩⟩,
    .regular ⟨.polynomial 4,[769,
    716,
    14,
    633,
    753],⟨areaIndex (2,3,8),true,(122739/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    41,
    770,
    763,
    773],⟨areaIndex (0,5,8),true,(5999/40000)⟩⟩,
    .regular ⟨.polynomial 39,[771,
    700,
    753,
    39,
    30],⟨areaIndex (2,8,9),true,(149527/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[53,
    34,
    26,
    724,
    33],⟨areaIndex (0,3,9),true,(16889/125000)⟩⟩,
    .regular ⟨.polynomial 32,[54,
    35,
    27,
    725,
    37],⟨areaIndex (4,7,9),true,(63403/500000)⟩⟩,
    .regular ⟨.polynomial 7,[20,
    3,
    19,
    17,
    758],⟨areaIndex (0,3,5),true,(204977/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (0,3,5),true,(204977/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(63403/500000)⟩,
    ⟨areaIndex (0,3,9),true,(16889/125000)⟩,
    ⟨areaIndex (2,8,9),true,(149527/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(5999/40000)⟩,
    ⟨areaIndex (2,3,8),true,(122739/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(1189/6250)⟩,
    ⟨areaIndex (6,7,8),false,(110227/250000)⟩] ++ state86
theorem checked87 : replayFast facts clauses state86 steps87 = some state87 := by decide +kernel

def steps88 : List Step := [.regular ⟨.polynomial 8,[21,
    8,
    18,
    722,
    759],⟨areaIndex (3,5,7),true,(103227/500000)⟩⟩,
    .regular ⟨.polynomial 33,[25,
    2,
    30,
    719,
    36],⟨areaIndex (0,4,9),true,(118717/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[765,
    11,
    19,
    50,
    9],⟨areaIndex (0,5,6),true,(10943/62500)⟩⟩,
    .regular ⟨.polynomial 34,[96,
    14,
    743,
    736,
    36],⟨areaIndex (1,4,6),true,(55773/500000)⟩⟩,
    .regular ⟨.polynomial 35,[97,
    13,
    744,
    736,
    37],⟨areaIndex (1,5,6),true,(62379/500000)⟩⟩,
    .regular ⟨.polynomial 36,[19,
    723,
    33,
    732,
    43],⟨areaIndex (1,4,9),true,(158019/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[676,
    16,
    645,
    47,
    13],⟨areaIndex (2,4,7),true,(64541/500000)⟩⟩,
    .regular ⟨.polynomial 37,[739,
    47,
    677,
    16,
    40],⟨areaIndex (5,6,7),true,(135919/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (5,6,7),true,(135919/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(64541/500000)⟩,
    ⟨areaIndex (1,4,9),true,(158019/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(62379/500000)⟩,
    ⟨areaIndex (1,4,6),true,(55773/500000)⟩,
    ⟨areaIndex (0,5,6),true,(10943/62500)⟩,
    ⟨areaIndex (0,4,9),true,(118717/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(103227/500000)⟩] ++ state87
theorem checked88 : replayFast facts clauses state87 steps88 = some state88 := by decide +kernel

def steps89 : List Step := [.regular ⟨.polynomial 11,[50,
    17,
    40,
    0,
    15],⟨areaIndex (3,5,6),true,(163439/1000000)⟩⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [20,
    43] ⟨areaIndex (0,4,8),true,(71133/500000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [52,
    746] ⟨areaIndex (2,3,6),true,(105711/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[792,
    762,
    784,
    791,
    9,
    5,
    738],⟨areaIndex (4,6,9),true,(67/625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[788,
    744,
    9,
    74,
    33,
    749,
    11],⟨areaIndex (3,6,7),true,(70473/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[789,
    745,
    10,
    75,
    32,
    6,
    732],⟨areaIndex (4,6,7),true,(71101/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[48,
    718,
    771,
    44,
    787,
    783],⟨areaIndex (0,3,9),false,(27067/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[49,
    719,
    772,
    45,
    15,
    6,
    740],⟨areaIndex (3,5,9),false,(305911/1000000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (3,5,9),false,(305911/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(27067/62500)⟩,
    ⟨areaIndex (4,6,7),true,(71101/500000)⟩,
    ⟨areaIndex (3,6,7),true,(70473/500000)⟩,
    ⟨areaIndex (4,6,9),true,(67/625)⟩,
    ⟨areaIndex (2,3,6),true,(105711/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(71133/500000)⟩,
    ⟨areaIndex (3,5,6),true,(163439/1000000)⟩] ++ state88
theorem checked89 : replayFast facts clauses state88 steps89 = some state89 := by decide +kernel

def steps90 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[50,
    720,
    773,
    46,
    35,
    2,
    730],⟨areaIndex (4,7,9),false,(406441/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[51,
    721,
    774,
    47,
    35,
    9,
    725],⟨areaIndex (5,7,9),false,(468707/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[777,
    58,
    35,
    781,
    37,
    8],⟨areaIndex (0,4,6),true,(86867/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[778,
    59,
    36,
    782,
    793,
    658],⟨areaIndex (2,6,8),false,(415847/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[776,
    752,
    15,
    113,
    35,
    25,
    746],⟨areaIndex (3,6,8),true,(45471/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[766,
    7,
    762,
    17,
    35,
    748,
    58],⟨areaIndex (3,6,9),true,(135617/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[750,
    734,
    743,
    749,
    795,
    3,
    39],⟨areaIndex (0,6,9),true,(152167/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[751,
    735,
    744,
    750,
    44,
    42,
    783],⟨areaIndex (0,7,9),true,(6379/15625)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (0,7,9),true,(6379/15625)⟩,
    ⟨areaIndex (0,6,9),true,(152167/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(135617/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(45471/250000)⟩,
    ⟨areaIndex (2,6,8),false,(415847/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(86867/500000)⟩,
    ⟨areaIndex (5,7,9),false,(468707/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(406441/1000000)⟩] ++ state89
theorem checked90 : replayFast facts clauses state89 steps90 = some state90 := by decide +kernel

def steps91 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[752,
    736,
    745,
    751,
    40,
    771,
    37],⟨areaIndex (1,5,9),true,(24773/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[753,
    737,
    746,
    752,
    31,
    759,
    37],⟨areaIndex (2,5,9),true,(10523/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[754,
    738,
    747,
    753,
    17,
    746,
    35],⟨areaIndex (5,6,9),true,(37471/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[755,
    739,
    748,
    754,
    26,
    746,
    35],⟨areaIndex (5,7,9),true,(175827/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[742,
    81,
    740,
    29,
    796,
    46,
    32],⟨areaIndex (0,5,9),true,(139409/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[802,
    91,
    18],⟨areaIndex (0,2,3),true,(6271/20000)⟩⟩,
    .regular ⟨.polynomial 16,[27,
    92,
    762],⟨areaIndex (0,2,5),true,(382927/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[804,
    794,
    18],⟨areaIndex (0,3,7),true,(163473/500000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (0,3,7),true,(163473/500000)⟩,
    ⟨areaIndex (0,2,5),true,(382927/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(6271/20000)⟩,
    ⟨areaIndex (0,5,9),true,(139409/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(175827/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(37471/250000)⟩,
    ⟨areaIndex (2,5,9),true,(10523/62500)⟩,
    ⟨areaIndex (1,5,9),true,(24773/125000)⟩] ++ state90
theorem checked91 : replayFast facts clauses state90 steps91 = some state91 := by decide +kernel

def steps92 : List Step := [.regular ⟨.polynomial 18,[789,
    34,
    753],⟨areaIndex (0,3,8),true,(40139/125000)⟩⟩,
    .regular ⟨.polynomial 19,[14,
    796,
    19],⟨areaIndex (0,4,7),true,(51117/125000)⟩⟩,
    .regular ⟨.polynomial 20,[31,
    797,
    26],⟨areaIndex (0,5,7),true,(404007/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[792,
    12,
    739],⟨areaIndex (0,6,8),true,(338167/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[31,
    787,
    27],⟨areaIndex (1,3,5),true,(381197/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[788,
    777,
    16],⟨areaIndex (1,3,8),true,(91971/250000)⟩⟩,
    .regular ⟨.polynomial 25,[789,
    777,
    16],⟨areaIndex (1,3,9),true,(321617/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[777,
    14,
    746],⟨areaIndex (1,5,8),true,(48023/125000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (1,5,8),true,(48023/125000)⟩,
    ⟨areaIndex (1,3,9),true,(321617/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(91971/250000)⟩,
    ⟨areaIndex (1,3,5),true,(381197/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(338167/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(404007/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(51117/125000)⟩,
    ⟨areaIndex (0,3,8),true,(40139/125000)⟩] ++ state91
theorem checked92 : replayFast facts clauses state91 steps92 = some state92 := by decide +kernel

def steps93 : List Step := [.regular ⟨.polynomial 27,[43,
    14,
    747],⟨areaIndex (2,5,8),true,(82179/200000)⟩⟩,
    .regular ⟨.polynomial 28,[753,
    29,
    745],⟨areaIndex (4,6,8),true,(733/2500)⟩⟩,
    .regular ⟨.polynomial 29,[754,
    43,
    95],⟨areaIndex (4,7,8),true,(193373/500000)⟩⟩,
    .regular ⟨.polynomial 30,[750,
    16,
    747],⟨areaIndex (5,6,8),true,(83971/250000)⟩⟩,
    .regular ⟨.polynomial 31,[751,
    16,
    97],⟨areaIndex (5,7,8),true,(435767/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[804,
    808,
    9],⟨areaIndex (6,7,8),false,(440903/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[16,
    5,
    15,
    51,
    820],⟨areaIndex (2,3,5),true,(38049/200000)⟩⟩,
    .regular ⟨.polynomial 4,[822,
    769,
    14,
    686,
    806],⟨areaIndex (2,3,8),true,(122741/1000000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (2,3,8),true,(122741/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(38049/200000)⟩,
    ⟨areaIndex (6,7,8),false,(440903/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(435767/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(83971/250000)⟩,
    ⟨areaIndex (4,7,8),true,(193373/500000)⟩,
    ⟨areaIndex (4,6,8),true,(733/2500)⟩,
    ⟨areaIndex (2,5,8),true,(82179/200000)⟩] ++ state92
theorem checked93 : replayFast facts clauses state92 steps93 = some state93 := by decide +kernel

def steps94 : List Step := [.regular ⟨.polynomial 5,[17,
    38,
    823,
    816,
    826],⟨areaIndex (0,5,8),true,(74989/500000)⟩⟩,
    .regular ⟨.polynomial 6,[690,
    13,
    824,
    812,
    808],⟨areaIndex (0,2,6),true,(2871/25000)⟩⟩,
    .regular ⟨.polynomial 32,[48,
    87,
    26,
    777,
    33],⟨areaIndex (0,3,9),true,(1689/12500)⟩⟩,
    .regular ⟨.polynomial 32,[49,
    88,
    27,
    778,
    36],⟨areaIndex (4,7,9),true,(126811/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[20,
    3,
    19,
    17,
    811],⟨areaIndex (0,3,5),true,(20499/100000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    8,
    18,
    775,
    812],⟨areaIndex (3,5,7),true,(206457/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[25,
    2,
    30,
    772,
    36],⟨areaIndex (0,4,9),true,(118723/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[818,
    11,
    19,
    47,
    9],⟨areaIndex (0,5,6),true,(21887/125000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (0,5,6),true,(21887/125000)⟩,
    ⟨areaIndex (0,4,9),true,(118723/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(206457/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(20499/100000)⟩,
    ⟨areaIndex (4,7,9),true,(126811/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(1689/12500)⟩,
    ⟨areaIndex (0,2,6),true,(2871/25000)⟩,
    ⟨areaIndex (0,5,8),true,(74989/500000)⟩] ++ state93
theorem checked94 : replayFast facts clauses state93 steps94 = some state94 := by decide +kernel

def steps95 : List Step := [.regular ⟨.polynomial 34,[149,
    14,
    796,
    789,
    36],⟨areaIndex (1,4,6),true,(111549/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[150,
    13,
    797,
    789,
    37],⟨areaIndex (1,5,6),true,(124761/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[19,
    776,
    33,
    785,
    42],⟨areaIndex (1,4,9),true,(19753/125000)⟩⟩,
    .regular ⟨.polynomial 10,[729,
    16,
    698,
    45,
    13],⟨areaIndex (2,4,7),true,(2017/15625)⟩⟩,
    .regular ⟨.polynomial 37,[792,
    100,
    730,
    16,
    40],⟨areaIndex (5,6,7),true,(67961/500000)⟩⟩,
    .regular ⟨.polynomial 11,[48,
    17,
    40,
    0,
    15],⟨areaIndex (3,5,6),true,(32689/200000)⟩⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [20,
    96] ⟨areaIndex (0,4,8),true,(35567/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[844,
    814,
    836,
    843,
    8,
    4,
    790],⟨areaIndex (4,6,9),true,(107201/1000000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (4,6,9),true,(107201/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(35567/250000)⟩,
    ⟨areaIndex (3,5,6),true,(32689/200000)⟩,
    ⟨areaIndex (5,6,7),true,(67961/500000)⟩,
    ⟨areaIndex (2,4,7),true,(2017/15625)⟩,
    ⟨areaIndex (1,4,9),true,(19753/125000)⟩,
    ⟨areaIndex (1,5,6),true,(124761/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(111549/1000000)⟩] ++ state94
theorem checked95 : replayFast facts clauses state94 steps95 = some state95 := by decide +kernel

def steps96 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[840,
    796,
    8,
    14,
    30,
    4,
    783],⟨areaIndex (4,6,7),true,(142207/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[841,
    797,
    9,
    15,
    825,
    704,
    20],⟨areaIndex (6,7,8),true,(252457/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[100,
    770,
    823,
    43,
    13,
    4,
    791],⟨areaIndex (3,5,9),false,(76477/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[101,
    771,
    824,
    44,
    35,
    54,
    789],⟨areaIndex (3,7,9),true,(71391/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[102,
    772,
    825,
    45,
    34,
    3,
    782],⟨areaIndex (4,7,9),false,(81287/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[103,
    773,
    826,
    46,
    34,
    8,
    777],⟨areaIndex (5,7,9),false,(468703/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[104,
    774,
    827,
    47,
    830,
    4],⟨areaIndex (7,8,9),true,(166941/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[830,
    5,
    35,
    834,
    37,
    8],⟨areaIndex (0,4,6),true,(173747/1000000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (0,4,6),true,(173747/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(166941/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(468703/1000000)⟩,
    ⟨areaIndex (4,7,9),false,(81287/200000)⟩,
    ⟨areaIndex (3,7,9),true,(71391/500000)⟩,
    ⟨areaIndex (3,5,9),false,(76477/250000)⟩,
    ⟨areaIndex (6,7,8),true,(252457/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(142207/1000000)⟩] ++ state95
theorem checked96 : replayFast facts clauses state95 steps96 = some state96 := by decide +kernel

def steps97 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[831,
    6,
    36,
    835,
    831],⟨areaIndex (0,6,8),false,(526613/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[832,
    7,
    37,
    836,
    847,
    712],⟨areaIndex (2,6,8),false,(415841/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[830,
    806,
    16,
    167,
    36,
    26,
    800],⟨areaIndex (3,6,8),true,(90943/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[820,
    10,
    816,
    18,
    36,
    802,
    7],⟨areaIndex (3,6,9),true,(135619/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[804,
    788,
    797,
    803,
    849,
    4,
    40],⟨areaIndex (0,6,9),true,(15217/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[805,
    789,
    798,
    804,
    45,
    43,
    837],⟨areaIndex (0,7,9),true,(204131/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[806,
    790,
    799,
    805,
    41,
    825,
    38],⟨areaIndex (1,5,9),true,(49547/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[807,
    791,
    800,
    806,
    32,
    813,
    38],⟨areaIndex (2,5,9),true,(168369/1000000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (2,5,9),true,(168369/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(49547/250000)⟩,
    ⟨areaIndex (0,7,9),true,(204131/500000)⟩,
    ⟨areaIndex (0,6,9),true,(15217/100000)⟩,
    ⟨areaIndex (3,6,9),true,(135619/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(90943/500000)⟩,
    ⟨areaIndex (2,6,8),false,(415841/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(526613/1000000)⟩] ++ state96
theorem checked97 : replayFast facts clauses state96 steps97 = some state97 := by decide +kernel

def steps98 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[808,
    792,
    801,
    807,
    18,
    800,
    36],⟨areaIndex (5,6,9),true,(29977/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[809,
    793,
    802,
    808,
    27,
    800,
    36],⟨areaIndex (5,7,9),true,(43957/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[796,
    11,
    794,
    30,
    850,
    47,
    33],⟨areaIndex (0,5,9),true,(34853/250000)⟩⟩,
    .regular ⟨.polynomial 15,[856,
    33,
    72],⟨areaIndex (0,2,3),true,(313551/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[28,
    34,
    816],⟨areaIndex (0,2,5),true,(47867/125000)⟩⟩,
    .regular ⟨.polynomial 18,[842,
    34,
    806],⟨areaIndex (0,3,8),true,(2007/6250)⟩⟩,
    .regular ⟨.polynomial 19,[14,
    849,
    21],⟨areaIndex (0,4,7),true,(204477/500000)⟩⟩,
    .regular ⟨.polynomial 20,[31,
    850,
    26],⟨areaIndex (0,5,7),true,(202009/500000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (0,5,7),true,(202009/500000)⟩,
    ⟨areaIndex (0,4,7),true,(204477/500000)⟩,
    ⟨areaIndex (0,3,8),true,(2007/6250)⟩,
    ⟨areaIndex (0,2,5),true,(47867/125000)⟩,
    ⟨areaIndex (0,2,3),true,(313551/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(34853/250000)⟩,
    ⟨areaIndex (5,7,9),true,(43957/250000)⟩,
    ⟨areaIndex (5,6,9),true,(29977/200000)⟩] ++ state97
theorem checked98 : replayFast facts clauses state97 steps98 = some state98 := by decide +kernel

def steps99 : List Step := [.regular ⟨.polynomial 21,[845,
    11,
    792],⟨areaIndex (0,6,8),true,(33817/100000)⟩⟩,
    .regular ⟨.polynomial 23,[31,
    840,
    27],⟨areaIndex (1,3,5),true,(190603/500000)⟩⟩,
    .regular ⟨.polynomial 24,[841,
    830,
    15],⟨areaIndex (1,3,8),true,(183943/500000)⟩⟩,
    .regular ⟨.polynomial 25,[842,
    830,
    15],⟨areaIndex (1,3,9),true,(321619/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[830,
    13,
    799],⟨areaIndex (1,5,8),true,(96047/250000)⟩⟩,
    .regular ⟨.polynomial 27,[96,
    13,
    800],⟨areaIndex (2,5,8),true,(25681/62500)⟩⟩,
    .regular ⟨.polynomial 28,[806,
    30,
    798],⟨areaIndex (4,6,8),true,(293201/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[807,
    43,
    24],⟨areaIndex (4,7,8),true,(6043/15625)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (4,7,8),true,(6043/15625)⟩,
    ⟨areaIndex (4,6,8),true,(293201/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(25681/62500)⟩,
    ⟨areaIndex (1,5,8),true,(96047/250000)⟩,
    ⟨areaIndex (1,3,9),true,(321619/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(183943/500000)⟩,
    ⟨areaIndex (1,3,5),true,(190603/500000)⟩,
    ⟨areaIndex (0,6,8),true,(33817/100000)⟩] ++ state98
theorem checked99 : replayFast facts clauses state98 steps99 = some state99 := by decide +kernel

def steps100 : List Step := [.regular ⟨.polynomial 30,[803,
    15,
    800],⟨areaIndex (5,6,8),true,(67177/200000)⟩⟩,
    .regular ⟨.polynomial 31,[804,
    15,
    26],⟨areaIndex (5,7,8),true,(435769/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[857,
    861,
    9],⟨areaIndex (6,7,8),false,(4409/10000)⟩⟩,
    .regular ⟨.polynomial 2,[15,
    5,
    14,
    51,
    873],⟨areaIndex (2,3,5),true,(190247/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[875,
    822,
    14,
    739,
    859],⟨areaIndex (2,3,8),true,(61371/500000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    38,
    876,
    869,
    879],⟨areaIndex (0,5,8),true,(149981/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[47,
    34,
    24,
    829,
    33],⟨areaIndex (0,3,9),true,(1081/8000)⟩⟩,
    .regular ⟨.polynomial 32,[48,
    35,
    25,
    830,
    88],⟨areaIndex (4,7,9),true,(63407/500000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (4,7,9),true,(63407/500000)⟩,
    ⟨areaIndex (0,3,9),true,(1081/8000)⟩,
    ⟨areaIndex (0,5,8),true,(149981/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(61371/500000)⟩,
    ⟨areaIndex (2,3,5),true,(190247/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(4409/10000)⟩,
    ⟨areaIndex (5,7,8),true,(435769/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(67177/200000)⟩] ++ state99
theorem checked100 : replayFast facts clauses state99 steps100 = some state100 := by decide +kernel

def steps101 : List Step := [.regular ⟨.polynomial 8,[72,
    6,
    16,
    826,
    863],⟨areaIndex (3,5,7),true,(206459/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[22,
    1,
    27,
    823,
    35],⟨areaIndex (0,4,9),true,(118727/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[19,
    17,
    43,
    869,
    865],⟨areaIndex (0,4,6),true,(34751/200000)⟩⟩,
    .regular ⟨.polynomial 9,[870,
    10,
    18,
    46,
    8],⟨areaIndex (0,5,6),true,(175101/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[201,
    13,
    848,
    841,
    34],⟨areaIndex (1,4,6),true,(111551/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[202,
    12,
    849,
    841,
    35],⟨areaIndex (1,5,6),true,(124763/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[18,
    828,
    31,
    837,
    43],⟨areaIndex (1,4,9),true,(39507/250000)⟩⟩,
    .regular ⟨.polynomial 10,[781,
    15,
    750,
    46,
    12],⟨areaIndex (2,4,7),true,(129091/1000000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (2,4,7),true,(129091/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(39507/250000)⟩,
    ⟨areaIndex (1,5,6),true,(124763/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(111551/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(175101/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(34751/200000)⟩,
    ⟨areaIndex (0,4,9),true,(118727/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(206459/1000000)⟩] ++ state100
theorem checked101 : replayFast facts clauses state100 steps101 = some state101 := by decide +kernel

def steps102 : List Step := [.regular ⟨.polynomial 37,[844,
    46,
    782,
    15,
    38],⟨areaIndex (5,6,7),true,(5437/40000)⟩⟩,
    .regular ⟨.polynomial 11,[100,
    16,
    38,
    0,
    14],⟨areaIndex (3,5,6),true,(20431/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[895,
    865,
    887,
    894,
    8,
    3,
    841],⟨areaIndex (4,6,9),true,(107203/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[891,
    847,
    7,
    65,
    83,
    852,
    10],⟨areaIndex (3,6,7),true,(140947/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[892,
    848,
    8,
    66,
    29,
    4,
    835],⟨areaIndex (4,6,7),true,(14221/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[44,
    821,
    874,
    40,
    30,
    0,
    831],⟨areaIndex (4,7,9),false,(406431/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[45,
    822,
    875,
    41,
    30,
    5,
    826],⟨areaIndex (5,7,9),false,(4687/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[878,
    53,
    30,
    882,
    893,
    758],⟨areaIndex (2,6,8),false,(207919/500000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (2,6,8),false,(207919/500000)⟩,
    ⟨areaIndex (5,7,9),false,(4687/10000)⟩,
    ⟨areaIndex (4,7,9),false,(406431/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(14221/100000)⟩,
    ⟨areaIndex (3,6,7),true,(140947/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(107203/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(20431/125000)⟩,
    ⟨areaIndex (5,6,7),true,(5437/40000)⟩] ++ state101
theorem checked102 : replayFast facts clauses state101 steps102 = some state102 := by decide +kernel

def steps103 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[876,
    852,
    10,
    213,
    29,
    19,
    846],⟨areaIndex (3,6,8),true,(181887/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[866,
    4,
    862,
    12,
    29,
    848,
    53],⟨areaIndex (3,6,9),true,(6781/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[850,
    834,
    843,
    849,
    895,
    15,
    33],⟨areaIndex (0,6,9),true,(38043/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[851,
    835,
    844,
    850,
    91,
    36,
    883],⟨areaIndex (0,7,9),true,(81653/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[852,
    836,
    845,
    851,
    34,
    871,
    31],⟨areaIndex (1,5,9),true,(19819/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[853,
    837,
    846,
    852,
    25,
    859,
    31],⟨areaIndex (2,5,9),true,(16837/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[854,
    838,
    847,
    853,
    12,
    846,
    29],⟨areaIndex (5,6,9),true,(74943/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[855,
    839,
    848,
    854,
    22,
    846,
    29],⟨areaIndex (5,7,9),true,(175829/1000000)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (5,7,9),true,(175829/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(74943/500000)⟩,
    ⟨areaIndex (2,5,9),true,(16837/100000)⟩,
    ⟨areaIndex (1,5,9),true,(19819/100000)⟩,
    ⟨areaIndex (0,7,9),true,(81653/200000)⟩,
    ⟨areaIndex (0,6,9),true,(38043/250000)⟩,
    ⟨areaIndex (3,6,9),true,(6781/50000)⟩,
    ⟨areaIndex (3,6,8),true,(181887/1000000)⟩] ++ state102
theorem checked103 : replayFast facts clauses state102 steps103 = some state103 := by decide +kernel

def steps104 : List Step := [.regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[842,
    57,
    840,
    24,
    896,
    40,
    26],⟨areaIndex (0,5,9),true,(69707/500000)⟩⟩,
    .regular ⟨.polynomial 16,[21,
    79,
    861],⟨areaIndex (0,2,5),true,(382941/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[903,
    893,
    14],⟨areaIndex (0,3,7),true,(326947/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[888,
    28,
    852],⟨areaIndex (0,3,8),true,(2569/8000)⟩⟩,
    .regular ⟨.polynomial 19,[25,
    895,
    15],⟨areaIndex (0,4,7),true,(81793/200000)⟩⟩,
    .regular ⟨.polynomial 20,[25,
    896,
    20],⟨areaIndex (0,5,7),true,(202013/500000)⟩⟩,
    .regular ⟨.polynomial 21,[891,
    11,
    838],⟨areaIndex (0,6,8),true,(84543/250000)⟩⟩,
    .regular ⟨.polynomial 23,[25,
    886,
    21],⟨areaIndex (1,3,5),true,(381211/1000000)⟩⟩]
def state104 : List Endpoint := [⟨areaIndex (1,3,5),true,(381211/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(84543/250000)⟩,
    ⟨areaIndex (0,5,7),true,(202013/500000)⟩,
    ⟨areaIndex (0,4,7),true,(81793/200000)⟩,
    ⟨areaIndex (0,3,8),true,(2569/8000)⟩,
    ⟨areaIndex (0,3,7),true,(326947/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(382941/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(69707/500000)⟩] ++ state103
theorem checked104 : replayFast facts clauses state103 steps104 = some state104 := by decide +kernel

def steps105 : List Step := [.regular ⟨.polynomial 24,[887,
    876,
    15],⟨areaIndex (1,3,8),true,(367887/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[888,
    876,
    15],⟨areaIndex (1,3,9),true,(16081/50000)⟩⟩,
    .regular ⟨.polynomial 26,[876,
    13,
    845],⟨areaIndex (1,5,8),true,(38419/100000)⟩⟩,
    .regular ⟨.polynomial 27,[142,
    13,
    846],⟨areaIndex (2,5,8),true,(410897/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[852,
    25,
    844],⟨areaIndex (4,6,8),true,(293203/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[853,
    37,
    70],⟨areaIndex (4,7,8),true,(77351/200000)⟩⟩,
    .regular ⟨.polynomial 30,[849,
    15,
    846],⟨areaIndex (5,6,8),true,(167943/500000)⟩⟩,
    .regular ⟨.polynomial 31,[850,
    15,
    72],⟨areaIndex (5,7,8),true,(43577/100000)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (5,7,8),true,(43577/100000)⟩,
    ⟨areaIndex (5,6,8),true,(167943/500000)⟩,
    ⟨areaIndex (4,7,8),true,(77351/200000)⟩,
    ⟨areaIndex (4,6,8),true,(293203/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(410897/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(38419/100000)⟩,
    ⟨areaIndex (1,3,9),true,(16081/50000)⟩,
    ⟨areaIndex (1,3,8),true,(367887/1000000)⟩] ++ state104
theorem checked105 : replayFast facts clauses state104 steps105 = some state105 := by decide +kernel

def steps106 : List Step := [.regular ⟨.polynomial 0,[903,
    907,
    9],⟨areaIndex (6,7,8),false,(220449/500000)⟩⟩,
    .regular ⟨.polynomial 4,[920,
    867,
    13,
    784,
    904],⟨areaIndex (2,3,8),true,(122743/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    83,
    921,
    914,
    924],⟨areaIndex (0,5,8),true,(74991/500000)⟩⟩,
    .regular ⟨.polynomial 38,[97,
    7,
    922,
    879,
    923],⟨areaIndex (2,6,8),true,(38463/250000)⟩⟩,
    .regular ⟨.polynomial 6,[789,
    13,
    923,
    911,
    907],⟨areaIndex (0,2,6),true,(114841/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[43,
    81,
    25,
    876,
    31],⟨areaIndex (0,3,9),true,(135129/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[44,
    82,
    26,
    877,
    135],⟨areaIndex (4,7,9),true,(3963/31250)⟩⟩,
    .regular ⟨.polynomial 7,[20,
    4,
    19,
    17,
    910],⟨areaIndex (0,3,5),true,(41001/200000)⟩⟩]
def state106 : List Endpoint := [⟨areaIndex (0,3,5),true,(41001/200000)⟩,
    ⟨areaIndex (4,7,9),true,(3963/31250)⟩,
    ⟨areaIndex (0,3,9),true,(135129/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(114841/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(38463/250000)⟩,
    ⟨areaIndex (0,5,8),true,(74991/500000)⟩,
    ⟨areaIndex (2,3,8),true,(122743/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(220449/500000)⟩] ++ state105
theorem checked106 : replayFast facts clauses state105 steps106 = some state106 := by decide +kernel

def steps107 : List Step := [.regular ⟨.polynomial 33,[23,
    1,
    28,
    870,
    33],⟨areaIndex (0,4,9),true,(118729/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[20,
    18,
    90,
    916,
    912],⟨areaIndex (0,4,6),true,(543/3125)⟩⟩,
    .regular ⟨.polynomial 9,[917,
    11,
    19,
    41,
    9],⟨areaIndex (0,5,6),true,(2736/15625)⟩⟩,
    .regular ⟨.polynomial 34,[248,
    14,
    895,
    888,
    35],⟨areaIndex (1,4,6),true,(111553/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[249,
    13,
    896,
    888,
    36],⟨areaIndex (1,5,6),true,(31191/250000)⟩⟩,
    .regular ⟨.polynomial 10,[827,
    15,
    796,
    40,
    12],⟨areaIndex (2,4,7),true,(64547/500000)⟩⟩,
    .regular ⟨.polynomial 37,[890,
    92,
    828,
    15,
    38],⟨areaIndex (5,6,7),true,(67963/500000)⟩⟩,
    .regular ⟨.polynomial 11,[43,
    16,
    38,
    0,
    14],⟨areaIndex (3,5,6),true,(163451/1000000)⟩⟩]
def state107 : List Endpoint := [⟨areaIndex (3,5,6),true,(163451/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(67963/500000)⟩,
    ⟨areaIndex (2,4,7),true,(64547/500000)⟩,
    ⟨areaIndex (1,5,6),true,(31191/250000)⟩,
    ⟨areaIndex (1,4,6),true,(111553/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(2736/15625)⟩,
    ⟨areaIndex (0,4,6),true,(543/3125)⟩,
    ⟨areaIndex (0,4,9),true,(118729/1000000)⟩] ++ state106
theorem checked107 : replayFast facts clauses state106 steps107 = some state107 := by decide +kernel

def steps108 : List Step := [.support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [19,
    87] ⟨areaIndex (0,4,8),true,(142269/1000000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [45,
    897] ⟨areaIndex (2,3,6),true,(6607/62500)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[938,
    894,
    7,
    13,
    29,
    4,
    881],⟨areaIndex (4,6,7),true,(142213/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[939,
    895,
    8,
    14,
    923,
    802,
    19],⟨areaIndex (6,7,8),true,(126229/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[91,
    868,
    921,
    41,
    12,
    4,
    889],⟨areaIndex (3,5,9),false,(19119/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[92,
    869,
    922,
    42,
    31,
    6,
    873],⟨areaIndex (5,7,9),false,(468699/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[925,
    2,
    31,
    929,
    925],⟨areaIndex (0,6,8),false,(131653/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[926,
    3,
    32,
    930,
    941,
    806],⟨areaIndex (2,6,8),false,(83167/200000)⟩⟩]
def state108 : List Endpoint := [⟨areaIndex (2,6,8),false,(83167/200000)⟩,
    ⟨areaIndex (0,6,8),false,(131653/250000)⟩,
    ⟨areaIndex (5,7,9),false,(468699/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(19119/62500)⟩,
    ⟨areaIndex (6,7,8),true,(126229/500000)⟩,
    ⟨areaIndex (4,6,7),true,(142213/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(6607/62500)⟩,
    ⟨areaIndex (0,4,8),true,(142269/1000000)⟩] ++ state107
theorem checked108 : replayFast facts clauses state107 steps108 = some state108 := by decide +kernel

def steps109 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[913,
    5,
    909,
    12,
    30,
    895,
    100],⟨areaIndex (3,6,9),true,(135621/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[897,
    881,
    890,
    896,
    942,
    15,
    34],⟨areaIndex (0,6,9),true,(152173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[898,
    882,
    891,
    897,
    39,
    37,
    930],⟨areaIndex (0,7,9),true,(102067/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[899,
    883,
    892,
    898,
    35,
    918,
    32],⟨areaIndex (1,5,9),true,(198191/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[900,
    884,
    893,
    899,
    12,
    892,
    29],⟨areaIndex (5,6,9),true,(149887/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[887,
    102,
    885,
    22,
    941,
    39,
    26],⟨areaIndex (0,5,9),true,(17427/125000)⟩⟩,
    .regular ⟨.polynomial 15,[947,
    25,
    12],⟨areaIndex (0,2,3),true,(313553/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[20,
    26,
    907],⟨areaIndex (0,2,5),true,(76589/200000)⟩⟩]
def state109 : List Endpoint := [⟨areaIndex (0,2,5),true,(76589/200000)⟩,
    ⟨areaIndex (0,2,3),true,(313553/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(17427/125000)⟩,
    ⟨areaIndex (5,6,9),true,(149887/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(198191/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(102067/250000)⟩,
    ⟨areaIndex (0,6,9),true,(152173/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(135621/1000000)⟩] ++ state108
theorem checked109 : replayFast facts clauses state108 steps109 = some state109 := by decide +kernel

def steps110 : List Step := [.regular ⟨.polynomial 18,[933,
    26,
    897],⟨areaIndex (0,3,8),true,(321129/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[23,
    940,
    14],⟨areaIndex (0,4,7),true,(408973/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[935,
    8,
    882],⟨areaIndex (0,6,8),true,(338173/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[22,
    930,
    19],⟨areaIndex (1,3,5),true,(76243/200000)⟩⟩,
    .regular ⟨.polynomial 25,[931,
    919,
    11],⟨areaIndex (1,3,9),true,(321621/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[919,
    9,
    888],⟨areaIndex (1,5,8),true,(384191/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[894,
    31,
    111],⟨areaIndex (4,7,8),true,(386757/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[890,
    10,
    887],⟨areaIndex (5,6,8),true,(335887/1000000)⟩⟩]
def state110 : List Endpoint := [⟨areaIndex (5,6,8),true,(335887/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(386757/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(384191/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(321621/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(76243/200000)⟩,
    ⟨areaIndex (0,6,8),true,(338173/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(408973/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(321129/1000000)⟩] ++ state109
theorem checked110 : replayFast facts clauses state109 steps110 = some state110 := by decide +kernel

def steps111 : List Step := [.regular ⟨.polynomial 0,[943,
    947,
    5],⟨areaIndex (6,7,8),false,(440897/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[10,
    45,
    9,
    39,
    959],⟨areaIndex (2,3,5),true,(190251/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[961,
    908,
    9,
    825,
    945],⟨areaIndex (2,3,8),true,(15343/125000)⟩⟩,
    .regular ⟨.polynomial 39,[962,
    891,
    944,
    39,
    20],⟨areaIndex (2,8,9),true,(18691/125000)⟩⟩,
    .regular ⟨.polynomial 32,[35,
    120,
    17,
    915,
    173],⟨areaIndex (4,7,9),true,(126817/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[15,
    0,
    18,
    907,
    23],⟨areaIndex (0,4,9),true,(118731/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[12,
    11,
    29,
    953,
    949],⟨areaIndex (0,4,6),true,(43441/250000)⟩⟩,
    .regular ⟨.polynomial 9,[954,
    7,
    12,
    32,
    6],⟨areaIndex (0,5,6),true,(87553/500000)⟩⟩]
def state111 : List Endpoint := [⟨areaIndex (0,5,6),true,(87553/500000)⟩,
    ⟨areaIndex (0,4,6),true,(43441/250000)⟩,
    ⟨areaIndex (0,4,9),true,(118731/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(126817/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(18691/125000)⟩,
    ⟨areaIndex (2,3,8),true,(15343/125000)⟩,
    ⟨areaIndex (2,3,5),true,(190251/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(440897/1000000)⟩] ++ state110
theorem checked111 : replayFast facts clauses state110 steps111 = some state111 := by decide +kernel

def steps112 : List Step := [.regular ⟨.polynomial 35,[285,
    8,
    932,
    924,
    24],⟨areaIndex (1,5,6),true,(24953/200000)⟩⟩,
    .regular ⟨.polynomial 36,[12,
    911,
    21,
    920,
    28],⟨areaIndex (1,4,9),true,(158031/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[864,
    11,
    833,
    31,
    9],⟨areaIndex (2,4,7),true,(25819/200000)⟩⟩,
    .regular ⟨.polynomial 37,[927,
    31,
    865,
    11,
    27],⟨areaIndex (5,6,7),true,(135927/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[80,
    12,
    75,
    0,
    11],⟨areaIndex (3,5,6),true,(40863/250000)⟩⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [56,
    30] ⟨areaIndex (0,4,8),true,(14227/100000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[979,
    949,
    971,
    978,
    8,
    4,
    925],⟨areaIndex (4,6,9),true,(26801/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[975,
    931,
    7,
    50,
    21,
    4,
    918],⟨areaIndex (4,6,7),true,(71107/500000)⟩⟩]
def state112 : List Endpoint := [⟨areaIndex (4,6,7),true,(71107/500000)⟩,
    ⟨areaIndex (4,6,9),true,(26801/250000)⟩,
    ⟨areaIndex (0,4,8),true,(14227/100000)⟩,
    ⟨areaIndex (3,5,6),true,(40863/250000)⟩,
    ⟨areaIndex (5,6,7),true,(135927/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(25819/200000)⟩,
    ⟨areaIndex (1,4,9),true,(158031/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(24953/200000)⟩] ++ state111
theorem checked112 : replayFast facts clauses state111 steps112 = some state112 := by decide +kernel

def steps113 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[33,
    904,
    957,
    30,
    973,
    969],⟨areaIndex (0,3,9),false,(433071/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[34,
    905,
    958,
    31,
    23,
    1,
    915],⟨areaIndex (4,7,9),false,(203213/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[961,
    38,
    23,
    965,
    976,
    841],⟨areaIndex (2,6,8),false,(207917/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[959,
    935,
    10,
    296,
    66,
    16,
    929],⟨areaIndex (3,6,8),true,(2842/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[949,
    4,
    945,
    48,
    23,
    931,
    136],⟨areaIndex (3,6,9),true,(67811/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[933,
    917,
    926,
    932,
    978,
    14,
    26],⟨areaIndex (0,6,9),true,(76087/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[934,
    918,
    927,
    933,
    75,
    28,
    966],⟨areaIndex (0,7,9),true,(408269/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[935,
    919,
    928,
    934,
    27,
    954,
    25],⟨areaIndex (1,5,9),true,(12387/62500)⟩⟩]
def state113 : List Endpoint := [⟨areaIndex (1,5,9),true,(12387/62500)⟩,
    ⟨areaIndex (0,7,9),true,(408269/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(76087/500000)⟩,
    ⟨areaIndex (3,6,9),true,(67811/500000)⟩,
    ⟨areaIndex (3,6,8),true,(2842/15625)⟩,
    ⟨areaIndex (2,6,8),false,(207917/500000)⟩,
    ⟨areaIndex (4,7,9),false,(203213/500000)⟩,
    ⟨areaIndex (0,3,9),false,(433071/1000000)⟩] ++ state112
theorem checked113 : replayFast facts clauses state112 steps113 = some state113 := by decide +kernel

def steps114 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[936,
    920,
    929,
    935,
    22,
    942,
    68],⟨areaIndex (2,5,9),true,(168371/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[17,
    60,
    941],⟨areaIndex (0,2,5),true,(382947/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[19,
    973,
    10],⟨areaIndex (0,4,7),true,(204489/500000)⟩⟩,
    .regular ⟨.polynomial 20,[19,
    974,
    15],⟨areaIndex (0,5,7),true,(404033/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[969,
    6,
    916],⟨areaIndex (0,6,8),true,(169087/500000)⟩⟩,
    .regular ⟨.polynomial 23,[20,
    964,
    16],⟨areaIndex (1,3,5),true,(381217/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[965,
    954,
    10],⟨areaIndex (1,3,8),true,(22993/62500)⟩⟩,
    .regular ⟨.polynomial 25,[966,
    954,
    10],⟨areaIndex (1,3,9),true,(160811/500000)⟩⟩]
def state114 : List Endpoint := [⟨areaIndex (1,3,9),true,(160811/500000)⟩,
    ⟨areaIndex (1,3,8),true,(22993/62500)⟩,
    ⟨areaIndex (1,3,5),true,(381217/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(169087/500000)⟩,
    ⟨areaIndex (0,5,7),true,(404033/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(204489/500000)⟩,
    ⟨areaIndex (0,2,5),true,(382947/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(168371/1000000)⟩] ++ state113
theorem checked114 : replayFast facts clauses state113 steps114 = some state114 := by decide +kernel

def steps115 : List Step := [.regular ⟨.polynomial 26,[954,
    8,
    923],⟨areaIndex (1,5,8),true,(6003/15625)⟩⟩,
    .regular ⟨.polynomial 27,[29,
    8,
    924],⟨areaIndex (2,5,8),true,(410899/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[930,
    19,
    922],⟨areaIndex (4,6,8),true,(73301/250000)⟩⟩,
    .regular ⟨.polynomial 29,[931,
    30,
    148],⟨areaIndex (4,7,8),true,(193379/500000)⟩⟩,
    .regular ⟨.polynomial 0,[979,
    983,
    7],⟨areaIndex (6,7,8),false,(6889/15625)⟩⟩,
    .regular ⟨.polynomial 5,[11,
    23,
    996,
    989,
    999],⟨areaIndex (0,5,8),true,(4687/31250)⟩⟩,
    .regular ⟨.polynomial 32,[32,
    154,
    15,
    949,
    20],⟨areaIndex (0,3,9),true,(135133/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[33,
    155,
    16,
    950,
    22],⟨areaIndex (4,7,9),true,(126819/1000000)⟩⟩]
def state115 : List Endpoint := [⟨areaIndex (4,7,9),true,(126819/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(135133/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(4687/31250)⟩,
    ⟨areaIndex (6,7,8),false,(6889/15625)⟩,
    ⟨areaIndex (4,7,8),true,(193379/500000)⟩,
    ⟨areaIndex (4,6,8),true,(73301/250000)⟩,
    ⟨areaIndex (2,5,8),true,(410899/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(6003/15625)⟩] ++ state114
theorem checked115 : replayFast facts clauses state114 steps115 = some state115 := by decide +kernel

def steps116 : List Step := [.regular ⟨.polynomial 41,[13,
    11,
    26,
    987,
    983],⟨areaIndex (0,4,6),true,(86883/500000)⟩⟩,
    .regular ⟨.polynomial 9,[988,
    41,
    12,
    29,
    4],⟨areaIndex (0,5,6),true,(43777/250000)⟩⟩,
    .regular ⟨.polynomial 35,[319,
    42,
    966,
    958,
    23],⟨areaIndex (1,5,6),true,(62383/500000)⟩⟩,
    .regular ⟨.polynomial 10,[897,
    7,
    866,
    27,
    6],⟨areaIndex (2,4,7),true,(16137/125000)⟩⟩,
    .regular ⟨.polynomial 37,[960,
    64,
    898,
    44,
    25],⟨areaIndex (5,6,7),true,(16991/125000)⟩⟩,
    .regular ⟨.polynomial 11,[113,
    45,
    25,
    0,
    8],⟨areaIndex (3,5,6),true,(163453/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1006,
    962,
    4,
    81,
    19,
    2,
    949],⟨areaIndex (4,6,7),true,(28443/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[64,
    935,
    988,
    25,
    19,
    2,
    939],⟨areaIndex (5,7,9),false,(58587/125000)⟩⟩]
def state116 : List Endpoint := [⟨areaIndex (5,7,9),false,(58587/125000)⟩,
    ⟨areaIndex (4,6,7),true,(28443/200000)⟩,
    ⟨areaIndex (3,5,6),true,(163453/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(16991/125000)⟩,
    ⟨areaIndex (2,4,7),true,(16137/125000)⟩,
    ⟨areaIndex (1,5,6),true,(62383/500000)⟩,
    ⟨areaIndex (0,5,6),true,(43777/250000)⟩,
    ⟨areaIndex (0,4,6),true,(86883/500000)⟩] ++ state115
theorem checked116 : replayFast facts clauses state115 steps116 = some state116 := by decide +kernel

def steps117 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[960,
    944,
    953,
    959,
    1005,
    7,
    19],⟨areaIndex (0,6,9),true,(6087/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[961,
    945,
    954,
    960,
    102,
    22,
    993],⟨areaIndex (0,7,9),true,(40827/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[962,
    946,
    955,
    961,
    20,
    981,
    17],⟨areaIndex (1,5,9),true,(198193/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[949,
    164,
    947,
    11,
    1003,
    23,
    13],⟨areaIndex (0,5,9),true,(139417/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[993,
    13,
    957],⟨areaIndex (0,3,8),true,(321133/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[12,
    1000,
    6],⟨areaIndex (0,4,7),true,(408981/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[12,
    1001,
    9],⟨areaIndex (0,5,7),true,(101009/250000)⟩⟩,
    .regular ⟨.polynomial 21,[996,
    6,
    943],⟨areaIndex (0,6,8),true,(13527/40000)⟩⟩]
def state117 : List Endpoint := [⟨areaIndex (0,6,8),true,(13527/40000)⟩,
    ⟨areaIndex (0,5,7),true,(101009/250000)⟩,
    ⟨areaIndex (0,4,7),true,(408981/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(321133/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(139417/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(198193/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(40827/100000)⟩,
    ⟨areaIndex (0,6,9),true,(6087/40000)⟩] ++ state116
theorem checked117 : replayFast facts clauses state116 steps117 = some state117 := by decide +kernel

def steps118 : List Step := [.regular ⟨.polynomial 26,[978,
    5,
    947],⟨areaIndex (1,5,8),true,(384193/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[953,
    17,
    170],⟨areaIndex (4,7,8),true,(9669/25000)⟩⟩,
    .regular ⟨.polynomial 0,[1001,
    1005,
    2],⟨areaIndex (6,7,8),false,(88179/200000)⟩⟩,
    .regular ⟨.polynomial 7,[112,
    21,
    6,
    4,
    1002],⟨areaIndex (0,3,5),true,(205013/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[8,
    20,
    10,
    962,
    12],⟨areaIndex (0,4,9),true,(118733/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[7,
    5,
    47,
    1008,
    1004],⟨areaIndex (0,4,6),true,(21721/125000)⟩⟩,
    .regular ⟨.polynomial 9,[1009,
    62,
    6,
    17,
    3],⟨areaIndex (0,5,6),true,(175109/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[917,
    5,
    886,
    16,
    4],⟨areaIndex (2,4,7),true,(129097/1000000)⟩⟩]
def state118 : List Endpoint := [⟨areaIndex (2,4,7),true,(129097/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(175109/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(21721/125000)⟩,
    ⟨areaIndex (0,4,9),true,(118733/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(205013/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(88179/200000)⟩,
    ⟨areaIndex (4,7,8),true,(9669/25000)⟩,
    ⟨areaIndex (1,5,8),true,(384193/1000000)⟩] ++ state117
theorem checked118 : replayFast facts clauses state117 steps118 = some state118 := by decide +kernel

def steps119 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1024,
    980,
    1,
    99,
    10,
    0,
    967],⟨areaIndex (4,6,7),true,(17777/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[82,
    953,
    1006,
    16,
    5,
    19,
    974],⟨areaIndex (3,5,9),false,(305901/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[83,
    954,
    1007,
    17,
    12,
    1,
    964],⟨areaIndex (4,7,9),false,(50803/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[1010,
    87,
    11,
    1014,
    1025,
    890],⟨areaIndex (2,6,8),false,(51979/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[980,
    964,
    973,
    979,
    121,
    14,
    1012],⟨areaIndex (0,7,9),true,(408271/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[6,
    104,
    985],⟨areaIndex (0,2,5),true,(7659/20000)⟩⟩,
    .regular ⟨.polynomial 19,[8,
    1017,
    5],⟨areaIndex (0,4,7),true,(51123/125000)⟩⟩,
    .regular ⟨.polynomial 20,[8,
    1018,
    26],⟨areaIndex (0,5,7),true,(404037/1000000)⟩⟩]
def state119 : List Endpoint := [⟨areaIndex (0,5,7),true,(404037/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(51123/125000)⟩,
    ⟨areaIndex (0,2,5),true,(7659/20000)⟩,
    ⟨areaIndex (0,7,9),true,(408271/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(51979/125000)⟩,
    ⟨areaIndex (4,7,9),false,(50803/125000)⟩,
    ⟨areaIndex (3,5,9),false,(305901/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(17777/125000)⟩] ++ state118
theorem checked119 : replayFast facts clauses state118 steps119 = some state119 := by decide +kernel

def steps120 : List Step := [.regular ⟨.polynomial 32,[11,
    188,
    3,
    983,
    5],⟨areaIndex (0,3,9),true,(27027/200000)⟩⟩,
    .regular ⟨.polynomial 32,[12,
    189,
    4,
    984,
    56],⟨areaIndex (4,7,9),true,(6341/50000)⟩⟩,
    .regular ⟨.polynomial 41,[3,
    18,
    60,
    1021,
    1017],⟨areaIndex (0,4,6),true,(173769/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[352,
    40,
    999,
    992,
    7],⟨areaIndex (1,4,6),true,(22311/200000)⟩⟩,
    .regular ⟨.polynomial 36,[44,
    978,
    25,
    987,
    10],⟨areaIndex (1,4,9),true,(79017/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[1042,
    1012,
    1034,
    1041,
    16,
    0,
    988],⟨areaIndex (4,6,9),true,(21441/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[976,
    191,
    974,
    4,
    1030,
    6,
    40],⟨areaIndex (0,5,9),true,(69709/500000)⟩⟩,
    .regular ⟨.polynomial 18,[1020,
    6,
    984],⟨areaIndex (0,3,8),true,(64227/200000)⟩⟩]
def state120 : List Endpoint := [⟨areaIndex (0,3,8),true,(64227/200000)⟩,
    ⟨areaIndex (0,5,9),true,(69709/500000)⟩,
    ⟨areaIndex (4,6,9),true,(21441/200000)⟩,
    ⟨areaIndex (1,4,9),true,(79017/500000)⟩,
    ⟨areaIndex (1,4,6),true,(22311/200000)⟩,
    ⟨areaIndex (0,4,6),true,(173769/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(6341/50000)⟩,
    ⟨areaIndex (0,3,9),true,(27027/200000)⟩] ++ state119
theorem checked120 : replayFast facts clauses state119 steps120 = some state120 := by decide +kernel

def steps121 : List Step := [.regular ⟨.polynomial 19,[5,
    1027,
    15],⟨areaIndex (0,4,7),true,(81797/200000)⟩⟩,
    .regular ⟨.polynomial 28,[977,
    3,
    969],⟨areaIndex (4,6,8),true,(58641/200000)⟩⟩,
    .regular ⟨.polynomial 29,[978,
    8,
    195],⟨areaIndex (4,7,8),true,(386761/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[1042,
    989,
    3,
    906,
    1026],⟨areaIndex (2,3,8),true,(24549/200000)⟩⟩,
    .regular ⟨.polynomial 33,[5,
    10,
    15,
    986,
    36],⟨areaIndex (0,4,9),true,(59367/500000)⟩⟩,
    .regular ⟨.polynomial 41,[4,
    29,
    71,
    1032,
    1028],⟨areaIndex (0,4,6),true,(17377/100000)⟩⟩,
    .regular ⟨.polynomial 10,[940,
    3,
    909,
    21,
    27],⟨areaIndex (2,4,7),true,(64549/500000)⟩⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [5,
    104] ⟨areaIndex (0,4,8),true,(142271/1000000)⟩]
def state121 : List Endpoint := [⟨areaIndex (0,4,8),true,(142271/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(64549/500000)⟩,
    ⟨areaIndex (0,4,6),true,(17377/100000)⟩,
    ⟨areaIndex (0,4,9),true,(59367/500000)⟩,
    ⟨areaIndex (2,3,8),true,(24549/200000)⟩,
    ⟨areaIndex (4,7,8),true,(386761/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(58641/200000)⟩,
    ⟨areaIndex (0,4,7),true,(81797/200000)⟩] ++ state120
theorem checked121 : replayFast facts clauses state120 steps121 = some state121 := by decide +kernel

def steps122 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[1028,
    1004,
    45,
    365,
    57,
    4,
    998],⟨areaIndex (3,6,8),true,(181889/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[1001,
    985,
    994,
    1000,
    1046,
    3,
    33],⟨areaIndex (0,6,9),true,(9511/62500)⟩⟩,
    .regular ⟨.polynomial 19,[4,
    1037,
    25],⟨areaIndex (0,4,7),true,(204493/500000)⟩⟩,
    .regular ⟨.polynomial 21,[1032,
    1,
    979],⟨areaIndex (0,6,8),true,(5284/15625)⟩⟩,
    .regular ⟨.polynomial 24,[1027,
    1016,
    3],⟨areaIndex (1,3,8),true,(367889/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[1036,
    1040,
    1],⟨areaIndex (6,7,8),false,(220447/500000)⟩⟩,
    .regular ⟨.polynomial 5,[24,
    6,
    1053,
    1046,
    1056],⟨areaIndex (0,5,8),true,(29997/200000)⟩⟩,
    .regular ⟨.polynomial 41,[4,
    3,
    7,
    1042,
    1038],⟨areaIndex (0,4,6),true,(173771/1000000)⟩⟩]
def state122 : List Endpoint := [⟨areaIndex (0,4,6),true,(173771/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(29997/200000)⟩,
    ⟨areaIndex (6,7,8),false,(220447/500000)⟩,
    ⟨areaIndex (1,3,8),true,(367889/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(5284/15625)⟩,
    ⟨areaIndex (0,4,7),true,(204493/500000)⟩,
    ⟨areaIndex (0,6,9),true,(9511/62500)⟩,
    ⟨areaIndex (3,6,8),true,(181889/1000000)⟩] ++ state121
theorem checked122 : replayFast facts clauses state121 steps122 = some state122 := by decide +kernel

def steps123 : List Step := [.regular ⟨.polynomial 9,[1043,
    96,
    4,
    51,
    2],⟨areaIndex (0,5,6),true,(17511/100000)⟩⟩,
    .regular ⟨.polynomial 11,[165,
    97,
    8,
    52,
    3],⟨areaIndex (3,5,6),true,(81727/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,4,7,true⟩,[115,
    986,
    1039,
    8,
    7,
    33,
    996],⟨areaIndex (4,7,9),false,(406423/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[1042,
    119,
    7,
    1046,
    1057,
    922],⟨areaIndex (2,6,8),false,(41583/100000)⟩⟩,
    .regular ⟨.polynomial 19,[4,
    1047,
    35],⟨areaIndex (0,4,7),true,(408987/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[4,
    1048,
    56],⟨areaIndex (0,5,7),true,(202019/500000)⟩⟩,
    .regular ⟨.polynomial 8,[155,
    142,
    0,
    1008,
    1045],⟨areaIndex (3,5,7),true,(103231/500000)⟩⟩,
    .regular ⟨.polynomial 35,[380,
    103,
    1027,
    1019,
    3],⟨areaIndex (1,5,6),true,(124767/1000000)⟩⟩]
def state123 : List Endpoint := [⟨areaIndex (1,5,6),true,(124767/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(103231/500000)⟩,
    ⟨areaIndex (0,5,7),true,(202019/500000)⟩,
    ⟨areaIndex (0,4,7),true,(408987/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(41583/100000)⟩,
    ⟨areaIndex (4,7,9),false,(406423/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(81727/500000)⟩,
    ⟨areaIndex (0,5,6),true,(17511/100000)⟩] ++ state122
theorem checked123 : replayFast facts clauses state122 steps123 = some state123 := by decide +kernel

def steps124 : List Step := [.regular ⟨.polynomial 37,[1020,
    124,
    958,
    104,
    4],⟨areaIndex (5,6,7),true,(135929/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[1065,
    1021,
    8,
    140,
    158,
    1026,
    2],⟨areaIndex (3,6,7),true,(35237/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1066,
    1022,
    9,
    141,
    5,
    19,
    1009],⟨areaIndex (4,6,7),true,(142217/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[124,
    995,
    1048,
    17,
    5,
    2,
    999],⟨areaIndex (5,7,9),false,(93739/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[1037,
    1,
    1033,
    32,
    76,
    1019,
    224],⟨areaIndex (3,6,9),true,(135623/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1021,
    1005,
    1014,
    1020,
    6,
    1012,
    149],⟨areaIndex (5,7,9),true,(17583/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[1022,
    1006,
    1015,
    1021,
    4,
    3,
    130],⟨areaIndex (6,7,9),true,(161423/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[1068,
    1058,
    5],⟨areaIndex (0,3,7),true,(81737/250000)⟩⟩]
def state124 : List Endpoint := [⟨areaIndex (0,3,7),true,(81737/250000)⟩,
    ⟨areaIndex (6,7,9),true,(161423/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(17583/100000)⟩,
    ⟨areaIndex (3,6,9),true,(135623/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(93739/200000)⟩,
    ⟨areaIndex (4,6,7),true,(142217/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(35237/250000)⟩,
    ⟨areaIndex (5,6,7),true,(135929/1000000)⟩] ++ state123
theorem checked124 : replayFast facts clauses state123 steps124 = some state124 := by decide +kernel

def steps125 : List Step := [.regular ⟨.polynomial 19,[16,
    1059,
    5],⟨areaIndex (0,4,7),true,(102247/250000)⟩⟩,
    .regular ⟨.polynomial 20,[16,
    1060,
    8],⟨areaIndex (0,5,7),true,(404039/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[10,
    1049,
    16],⟨areaIndex (1,3,5),true,(381221/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[1050,
    1038,
    6],⟨areaIndex (1,3,9),true,(321623/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[1007,
    6,
    229],⟨areaIndex (5,7,8),true,(435771/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[5,
    22,
    37,
    3,
    1060],⟨areaIndex (0,3,5),true,(25627/125000)⟩⟩,
    .regular ⟨.polynomial 9,[1065,
    118,
    26,
    13,
    24],⟨areaIndex (0,5,6),true,(175111/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[13,
    119,
    30,
    14,
    25],⟨areaIndex (3,5,6),true,(32691/200000)⟩⟩]
def state125 : List Endpoint := [⟨areaIndex (3,5,6),true,(32691/200000)⟩,
    ⟨areaIndex (0,5,6),true,(175111/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(25627/125000)⟩,
    ⟨areaIndex (5,7,8),true,(435771/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(321623/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(381221/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(404039/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(102247/250000)⟩] ++ state124
theorem checked125 : replayFast facts clauses state124 steps125 = some state125 := by decide +kernel

def steps126 : List Step := [.support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [14,
    1040] ⟨areaIndex (2,3,6),true,(105713/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[138,
    1009,
    1062,
    31,
    3,
    1,
    1030],⟨areaIndex (3,5,9),false,(3059/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[139,
    1010,
    1063,
    32,
    10,
    16,
    1028],⟨areaIndex (3,7,9),true,(142783/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1035,
    1019,
    1028,
    1034,
    11,
    10,
    1067],⟨areaIndex (0,7,9),true,(408273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1036,
    1020,
    1029,
    1035,
    9,
    1055,
    67],⟨areaIndex (1,5,9),true,(99097/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1037,
    1021,
    1030,
    1036,
    5,
    1029,
    125],⟨areaIndex (5,6,9),true,(2342/15625)⟩⟩,
    .regular ⟨.polynomial 15,[1083,
    161,
    5],⟨areaIndex (0,2,3),true,(156777/500000)⟩⟩,
    .regular ⟨.polynomial 16,[8,
    162,
    1043],⟨areaIndex (0,2,5),true,(47869/125000)⟩⟩]
def state126 : List Endpoint := [⟨areaIndex (0,2,5),true,(47869/125000)⟩,
    ⟨areaIndex (0,2,3),true,(156777/500000)⟩,
    ⟨areaIndex (5,6,9),true,(2342/15625)⟩,
    ⟨areaIndex (1,5,9),true,(99097/500000)⟩,
    ⟨areaIndex (0,7,9),true,(408273/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(142783/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(3059/10000)⟩,
    ⟨areaIndex (2,3,6),true,(105713/1000000)⟩] ++ state125
theorem checked126 : replayFast facts clauses state125 steps126 = some state126 := by decide +kernel

def steps127 : List Step := [.regular ⟨.polynomial 20,[9,
    1075,
    23],⟨areaIndex (0,5,7),true,(10101/25000)⟩⟩,
    .regular ⟨.polynomial 23,[25,
    1064,
    9],⟨areaIndex (1,3,5),true,(190611/500000)⟩⟩,
    .regular ⟨.polynomial 26,[1052,
    5,
    1021],⟨areaIndex (1,5,8),true,(192097/500000)⟩⟩,
    .regular ⟨.polynomial 30,[1022,
    5,
    1019],⟨areaIndex (5,6,8),true,(20993/62500)⟩⟩,
    .regular ⟨.polynomial 2,[5,
    98,
    4,
    48,
    1090],⟨areaIndex (2,3,5),true,(95127/500000)⟩⟩,
    .regular ⟨.polynomial 32,[48,
    10,
    9,
    1044,
    34],⟨areaIndex (0,3,9),true,(4223/31250)⟩⟩,
    .regular ⟨.polynomial 32,[49,
    11,
    10,
    1045,
    117],⟨areaIndex (4,7,9),true,(126821/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[56,
    0,
    11,
    1037,
    27],⟨areaIndex (0,4,9),true,(23747/200000)⟩⟩]
def state127 : List Endpoint := [⟨areaIndex (0,4,9),true,(23747/200000)⟩,
    ⟨areaIndex (4,7,9),true,(126821/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(4223/31250)⟩,
    ⟨areaIndex (2,3,5),true,(95127/500000)⟩,
    ⟨areaIndex (5,6,8),true,(20993/62500)⟩,
    ⟨areaIndex (1,5,8),true,(192097/500000)⟩,
    ⟨areaIndex (1,3,5),true,(190611/500000)⟩,
    ⟨areaIndex (0,5,7),true,(10101/25000)⟩] ++ state126
theorem checked127 : replayFast facts clauses state126 steps127 = some state127 := by decide +kernel

def steps128 : List Step := [.regular ⟨.polynomial 36,[20,
    1038,
    11,
    1047,
    14],⟨areaIndex (1,4,9),true,(31607/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1049,
    1033,
    1042,
    1048,
    4,
    1055,
    103],⟨areaIndex (2,5,9),true,(42093/250000)⟩⟩,
    .regular ⟨.polynomial 18,[1079,
    4,
    1043],⟨areaIndex (0,3,8),true,(20071/62500)⟩⟩,
    .regular ⟨.polynomial 27,[135,
    1,
    1030],⟨areaIndex (2,5,8),true,(4109/10000)⟩⟩,
    .regular ⟨.polynomial 29,[1036,
    5,
    253],⟨areaIndex (4,7,8),true,(193381/500000)⟩⟩,
    .regular ⟨.polynomial 38,[176,
    1,
    1100,
    1057,
    1101],⟨areaIndex (2,6,8),true,(153853/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1054,
    1038,
    1047,
    1053,
    21,
    1059,
    0],⟨areaIndex (2,6,9),true,(26589/250000)⟩⟩,
    .regular ⟨.polynomial 22,[420,
    1066,
    0],⟨areaIndex (1,2,9),true,(328069/1000000)⟩⟩]
def state128 : List Endpoint := [⟨areaIndex (1,2,9),true,(328069/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(26589/250000)⟩,
    ⟨areaIndex (2,6,8),true,(153853/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(193381/500000)⟩,
    ⟨areaIndex (2,5,8),true,(4109/10000)⟩,
    ⟨areaIndex (0,3,8),true,(20071/62500)⟩,
    ⟨areaIndex (2,5,9),true,(42093/250000)⟩,
    ⟨areaIndex (1,4,9),true,(31607/200000)⟩] ++ state127
theorem checked128 : replayFast facts clauses state127 steps128 = some state128 := by decide +kernel

def bounds : List Endpoint := state128

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage146Coordinates.final_holds S ht hg
  have hs := Context54.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed78 S ht hg hbox hs,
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
  exact h129

theorem bound335 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,7),true,(98381/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound388 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,7,8),true,(132677/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1808 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (7,8,9),true,(166941/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2000 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (6,7,8),true,(126229/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2262 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,6),true,(22311/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2282 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,8),true,(58641/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2285 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,8),true,(24549/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2291 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,8),true,(142271/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2293 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,8),true,(181889/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2294 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,9),true,(9511/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2297 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),true,(5284/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2300 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,8),true,(367889/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2335 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,6),true,(124767/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2336 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,7),true,(135929/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2339 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,7),true,(35237/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2340 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,7),true,(142217/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2348 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (6,7,9),true,(161423/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2349 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,7),true,(81737/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2350 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,7),true,(102247/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2354 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,9),true,(321623/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2358 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,8),true,(435771/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2371 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,7,9),true,(408273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2375 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,3),true,(156777/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2376 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,5),true,(47869/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2377 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,7),true,(10101/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2380 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,5),true,(190611/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2381 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,8),true,(192097/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2382 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,8),true,(20993/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2385 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,9),true,(126821/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2386 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,9),true,(23747/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2387 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,9),true,(31607/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2394 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,8),true,(20071/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2396 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,5,8),true,(4109/10000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2397 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,8),true,(193381/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2404 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,2,9),true,(328069/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage146Areas
