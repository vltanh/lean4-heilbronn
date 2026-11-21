module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage43Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage44Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 44 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage44Areas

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

theorem previous43 (hg : AllHold (SFact.Holds W) Context16.given) :
    AllHold (SFact.Holds W) Context16.given := by
  have hn : Context16.given.all (Context16.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(717014514203/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (717014514203/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(202863/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2292 S ht (previous43 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(170341/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2250 S ht (previous43 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(32167/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2293 S ht (previous43 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(40256582757/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (40256582757/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(72361/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2243 S ht (previous43 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(870571892917/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (870571892917/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(169209/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2252 S ht (previous43 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(161301/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2114 S ht (previous43 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(15491/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2208 S ht (previous43 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(347863/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2295 S ht (previous43 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(358507868829/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (358507868829/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(74007/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2006 S ht (previous43 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(159427/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2140 S ht (previous43 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(198137/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2211 S ht (previous43 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(892917/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (892917/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(405371/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2297 S ht (previous43 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(961997811301/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (961997811301/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(95239420137/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (95239420137/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(32167/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2298 S ht (previous43 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(667091111411/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (667091111411/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(423477/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2299 S ht (previous43 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(892917/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (892917/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(80473/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2086 S ht (previous43 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),false,(416774528483/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,6) false false [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])] (416774528483/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(998597789957/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,8) false false [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5])] (998597789957/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(6393/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2244 S ht (previous43 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(170931/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2311 S ht (previous43 hg)

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(18411/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2300 S ht (previous43 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),false,(758651944203/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,9) true false [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9])] (758651944203/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(147827/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2255 S ht (previous43 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),false,(274057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2120 S ht (previous43 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(75851/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2312 S ht (previous43 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(31847/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2313 S ht (previous43 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(38972787709/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (38972787709/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(4571/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2241 S ht (previous43 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(309371/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2301 S ht (previous43 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(14829/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2302 S ht (previous43 hg)

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(19307/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2242 S ht (previous43 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),false,(428395916867/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,9) true false [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9])] (428395916867/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(33523/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2308 S ht (previous43 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(301151/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2303 S ht (previous43 hg)

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(130229265699/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (130229265699/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(314543/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2304 S ht (previous43 hg)

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(145847/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (145847/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(77341/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2239 S ht (previous43 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(6737/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2314 S ht (previous43 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(34759/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2276 S ht (previous43 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(311517/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2258 S ht (previous43 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(777347645607/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (777347645607/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(176271/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2260 S ht (previous43 hg)

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(2342/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2199 S ht (previous43 hg)

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(188317/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2306 S ht (previous43 hg)

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(153423/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage43Areas.bound2289 S ht (previous43 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage44Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(153423/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(188317/500000)⟩,
    ⟨areaIndex (5,6,9),true,(2342/15625)⟩,
    ⟨areaIndex (5,6,8),true,(176271/500000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(777347645607/1000000000000)⟩,
    ⟨areaIndex (4,6,8),true,(311517/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(34759/250000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(6737/62500)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(77341/500000)⟩,
    ⟨areaIndex (3,5,8),false,(145847/250000)⟩,
    ⟨areaIndex (3,5,8),true,(314543/1000000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(130229265699/250000000000)⟩,
    ⟨areaIndex (3,4,8),true,(301151/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(33523/250000)⟩,
    ⟨areaIndex (2,7,9),false,(428395916867/1000000000000)⟩,
    ⟨areaIndex (2,7,9),true,(19307/200000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,8),true,(14829/40000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(309371/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(4571/40000)⟩,
    ⟨areaIndex (2,3,8),false,(38972787709/125000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(31847/200000)⟩,
    ⟨areaIndex (2,3,4),true,(75851/500000)⟩,
    ⟨areaIndex (1,8,9),false,(274057/500000)⟩,
    ⟨areaIndex (1,8,9),true,(147827/500000)⟩,
    ⟨areaIndex (1,7,9),false,(758651944203/1000000000000)⟩,
    ⟨areaIndex (1,7,9),true,(18411/50000)⟩,
    ⟨areaIndex (1,7,8),true,(170931/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),true,(6393/25000)⟩,
    ⟨areaIndex (1,5,8),false,(998597789957/1000000000000)⟩,
    ⟨areaIndex (1,5,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,5,6),false,(416774528483/1000000000000)⟩,
    ⟨areaIndex (1,5,6),true,(80473/500000)⟩,
    ⟨areaIndex (1,4,8),false,(892917/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,4,7),true,(423477/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),false,(667091111411/1000000000000)⟩,
    ⟨areaIndex (1,3,9),true,(32167/100000)⟩,
    ⟨areaIndex (1,3,7),false,(95239420137/200000000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),false,(961997811301/1000000000000)⟩,
    ⟨areaIndex (1,3,5),true,(405371/1000000)⟩,
    ⟨areaIndex (1,3,4),false,(892917/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(198137/500000)⟩,
    ⟨areaIndex (1,2,9),true,(159427/500000)⟩,
    ⟨areaIndex (1,2,8),true,(74007/500000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(358507868829/500000000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(347863/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(15491/40000)⟩,
    ⟨areaIndex (0,5,6),true,(161301/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(169209/500000)⟩,
    ⟨areaIndex (0,4,7),false,(870571892917/1000000000000)⟩,
    ⟨areaIndex (0,4,6),true,(72361/500000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(40256582757/62500000000)⟩,
    ⟨areaIndex (0,3,9),true,(32167/100000)⟩,
    ⟨areaIndex (0,3,8),true,(170341/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(202863/500000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(717014514203/1000000000000)⟩,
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

def relation3 : Relation := .plucker ⟨7,1,2,3,9⟩
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨8,1,2,5,9⟩
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨9,1,3,4,5⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨8,1,3,4,7⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨4,1,3,8,9⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨8,1,3,4,9⟩
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨4,1,5,7,9⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨1,4,6,8,9⟩
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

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

def terms15 : SignedPoly := [((-1),[(3,6,8),
    (2,3,8)]),
    ((1023/1000),[(3,6,8)]),
    ((-1023/1000),[(2,6,8)])]
def clause15 : Clause := [(terms15.index facts).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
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

def relation21 : Relation := .affine (0,3,5,6)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (0,3,6,8)
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,3,6,9)
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .affine (0,5,8,9)
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .affine (0,6,7,8)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .affine (1,2,6,9)
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .affine (1,3,4,6)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (1,3,5,6)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .affine (1,3,6,9)
def clause29 : Clause := [(relation29.index facts false).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel)

def relation30 : Relation := .affine (1,4,6,7)
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .affine (1,6,7,9)
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .affine (1,6,8,9)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .affine (2,4,8,9)
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .affine (2,5,8,9)
def clause34 : Clause := [(relation34.index facts false).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel)

def relation35 : Relation := .affine (3,4,8,9)
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .affine (3,5,8,9)
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

def relation37 : Relation := .affine (4,6,8,9)
def clause37 : Clause := [(relation37.index facts true).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel)

def relation38 : Relation := .affine (5,6,8,9)
def clause38 : Clause := [(relation38.index facts true).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel)

def relation39 : Relation := .affine (5,7,8,9)
def clause39 : Clause := [(relation39.index facts true).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel)

def relation40 : Relation := .plucker ⟨9,0,3,4,5⟩
def clause40 : Clause := [(relation40.index facts false).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel)

def relation41 : Relation := .plucker ⟨9,1,2,5,8⟩
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .plucker ⟨1,5,6,8,9⟩
def clause42 : Clause := [(relation42.index facts false).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel)

def terms43 : SignedPoly := [((1),[(1,7,9),
    (1,8,9)]),
    ((-1023/1000),[(1,7,9)]),
    ((1023/1000),[(1,7,8)])]
def clause43 : Clause := [(terms43.index facts).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation44 : Relation := .affine (0,4,8,9)
def clause44 : Clause := [(relation44.index facts false).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel)

def terms45 : SignedPoly := [((1),[(1,2,9),
    (1,8,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,8)])]
def clause45 : Clause := [(terms45.index facts).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .affine (1,2,4,6)
def clause46 : Clause := [(relation46.index facts true).getD []]
theorem clause46_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause46 :=
  UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel)

def relation47 : Relation := .plucker ⟨1,2,3,4,8⟩
def clause47 : Clause := [(relation47.index facts true).getD []]
theorem clause47_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause47 :=
  UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel)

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
    clause47]

def steps0 : List Step := [.regular ⟨.polynomial 0,[47,
    5,
    36],⟨areaIndex (1,4,9),false,(504263/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[44,
    1,
    37],⟨areaIndex (1,5,9),false,(76243/125000)⟩⟩,
    .regular ⟨.polynomial 2,[63,
    21,
    51,
    34,
    55],⟨areaIndex (2,4,7),true,(108891/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[64,
    14,
    41,
    35,
    23],⟨areaIndex (1,3,7),true,(12917/125000)⟩⟩,
    .regular ⟨.polynomial 4,[64,
    4,
    40,
    27,
    47],⟨areaIndex (2,8,9),true,(15443/125000)⟩⟩,
    .regular ⟨.polynomial 5,[57,
    15,
    47,
    21,
    4],⟨areaIndex (3,5,9),true,(53243/500000)⟩⟩,
    .regular ⟨.polynomial 6,[54,
    18,
    45,
    24,
    13],⟨areaIndex (1,3,8),true,(149111/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[65,
    12,
    55,
    23,
    24],⟨areaIndex (1,4,9),true,(97221/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,4,9),true,(97221/500000)⟩,
    ⟨areaIndex (1,3,8),true,(149111/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(53243/500000)⟩,
    ⟨areaIndex (2,8,9),true,(15443/125000)⟩,
    ⟨areaIndex (1,3,7),true,(12917/125000)⟩,
    ⟨areaIndex (2,4,7),true,(108891/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(76243/125000)⟩,
    ⟨areaIndex (1,4,9),false,(504263/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[1,
    13,
    44,
    26,
    55],⟨areaIndex (3,8,9),true,(28811/250000)⟩⟩,
    .regular ⟨.polynomial 9,[59,
    15,
    58,
    19,
    8],⟨areaIndex (4,5,7),true,(23813/250000)⟩⟩,
    .regular ⟨.polynomial 10,[58,
    50,
    2,
    51,
    45],⟨areaIndex (1,4,6),true,(150549/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[52,
    14,
    51,
    15,
    56],⟨areaIndex (6,8,9),true,(112113/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[50,
    12,
    48,
    13,
    10],⟨areaIndex (7,8,9),true,(130511/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[47,
    25,
    45,
    31,
    43],⟨areaIndex (3,4,7),true,(135079/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[47,
    26,
    46,
    29,
    44],⟨areaIndex (3,5,7),true,(3533/25000)⟩⟩,
    .support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (2,6,8),true,(107539/1000000)⟩]
def state1 : List Endpoint := [⟨areaIndex (2,6,8),true,(107539/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(3533/25000)⟩,
    ⟨areaIndex (3,4,7),true,(135079/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(130511/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(112113/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(150549/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(23813/250000)⟩,
    ⟨areaIndex (3,8,9),true,(28811/250000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [75,
    67] ⟨areaIndex (1,2,3),true,(110931/1000000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [25,
    34] ⟨areaIndex (3,4,6),true,(15289/100000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [44,
    35] ⟨areaIndex (2,3,4),true,(151837/1000000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    33] ⟨areaIndex (3,5,6),true,(151497/1000000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [43,
    34] ⟨areaIndex (2,3,5),true,(159311/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[101,
    45,
    90,
    100,
    96,
    50,
    15],⟨areaIndex (3,6,9),true,(34037/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[102,
    46,
    91,
    101,
    86,
    44,
    24],⟨areaIndex (6,7,8),true,(32569/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[97,
    1,
    88,
    100,
    107,
    6,
    82],⟨areaIndex (1,2,6),true,(128199/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,2,6),true,(128199/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(32569/200000)⟩,
    ⟨areaIndex (3,6,9),true,(34037/250000)⟩,
    ⟨areaIndex (2,3,5),true,(159311/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(151497/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(151837/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(15289/100000)⟩,
    ⟨areaIndex (1,2,3),true,(110931/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[98,
    2,
    89,
    101,
    105,
    20,
    62],⟨areaIndex (1,6,7),true,(13423/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[96,
    34,
    92,
    97,
    101,
    43,
    37],⟨areaIndex (3,6,8),true,(19349/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[88,
    50,
    72,
    2,
    75,
    23,
    16],⟨areaIndex (4,6,7),true,(28177/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[89,
    51,
    73,
    3,
    65,
    48,
    28],⟨areaIndex (6,7,9),true,(28389/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[83,
    8,
    74,
    82,
    20,
    44,
    38],⟨areaIndex (4,6,9),true,(4359/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[76,
    34,
    65,
    21,
    12,
    10,
    60],⟨areaIndex (2,3,9),true,(114349/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[77,
    35,
    66,
    22,
    91,
    27,
    52],⟨areaIndex (2,7,9),true,(98261/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[74,
    35,
    72,
    77,
    14,
    10,
    62],⟨areaIndex (2,3,6),true,(21101/200000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,3,6),true,(21101/200000)⟩,
    ⟨areaIndex (2,7,9),true,(98261/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(114349/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(4359/40000)⟩,
    ⟨areaIndex (6,7,9),true,(28389/200000)⟩,
    ⟨areaIndex (4,6,7),true,(28177/200000)⟩,
    ⟨areaIndex (3,6,8),true,(19349/125000)⟩,
    ⟨areaIndex (1,6,7),true,(13423/100000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[75,
    32,
    68,
    74,
    88,
    46],⟨areaIndex (3,5,9),false,(159291/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[76,
    33,
    69,
    75,
    29,
    18,
    45],⟨areaIndex (3,7,9),true,(27067/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[71,
    6,
    74,
    9,
    84,
    24,
    44],⟨areaIndex (4,5,6),true,(23319/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[52,
    40,
    26,
    51,
    113,
    108,
    103],⟨areaIndex (0,5,9),true,(25171/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[53,
    41,
    27,
    52,
    92,
    86,
    80],⟨areaIndex (1,5,9),true,(12793/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[54,
    42,
    28,
    53,
    30,
    84],⟨areaIndex (1,8,9),false,(547469/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[55,
    43,
    29,
    54,
    17,
    66,
    61],⟨areaIndex (2,5,9),true,(154421/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[56,
    44,
    30,
    55,
    7,
    66,
    23],⟨areaIndex (2,6,9),true,(24457/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,6,9),true,(24457/250000)⟩,
    ⟨areaIndex (2,5,9),true,(154421/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(547469/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(12793/50000)⟩,
    ⟨areaIndex (0,5,9),true,(25171/125000)⟩,
    ⟨areaIndex (4,5,6),true,(23319/250000)⟩,
    ⟨areaIndex (3,7,9),true,(27067/250000)⟩,
    ⟨areaIndex (3,5,9),false,(159291/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[57,
    45,
    31,
    56,
    20,
    5,
    44],⟨areaIndex (5,6,9),true,(149957/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[58,
    46,
    32,
    57,
    26,
    31,
    43],⟨areaIndex (5,7,9),true,(9607/62500)⟩⟩,
    .regular ⟨.polynomial 21,[111,
    119,
    22],⟨areaIndex (0,3,5),true,(202899/500000)⟩⟩,
    .regular ⟨.polynomial 22,[120,
    109,
    17],⟨areaIndex (0,3,8),true,(42599/125000)⟩⟩,
    .regular ⟨.polynomial 23,[121,
    109,
    22],⟨areaIndex (0,3,9),true,(80537/250000)⟩⟩,
    .regular ⟨.polynomial 24,[108,
    9,
    45],⟨areaIndex (0,5,8),true,(48421/125000)⟩⟩,
    .regular ⟨.polynomial 25,[113,
    112,
    23],⟨areaIndex (0,7,8),true,(69769/200000)⟩⟩,
    .regular ⟨.polynomial 26,[23,
    87,
    7],⟨areaIndex (1,2,9),true,(319027/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,2,9),true,(319027/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(69769/200000)⟩,
    ⟨areaIndex (0,5,8),true,(48421/125000)⟩,
    ⟨areaIndex (0,3,9),true,(80537/250000)⟩,
    ⟨areaIndex (0,3,8),true,(42599/125000)⟩,
    ⟨areaIndex (0,3,5),true,(202899/500000)⟩,
    ⟨areaIndex (5,7,9),true,(9607/62500)⟩,
    ⟨areaIndex (5,6,9),true,(149957/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 27,[37,
    102,
    30],⟨areaIndex (1,3,4),true,(396439/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[95,
    103,
    29],⟨areaIndex (1,3,5),true,(405443/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[104,
    90,
    28],⟨areaIndex (1,3,9),true,(80537/250000)⟩⟩,
    .regular ⟨.polynomial 30,[40,
    26,
    24],⟨areaIndex (1,4,7),true,(6651/15625)⟩⟩,
    .regular ⟨.polynomial 31,[27,
    92,
    24],⟨areaIndex (1,7,9),true,(14767/40000)⟩⟩,
    .regular ⟨.polynomial 32,[94,
    93,
    41],⟨areaIndex (1,8,9),true,(298113/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[49,
    79,
    59],⟨areaIndex (2,4,8),true,(38693/125000)⟩⟩,
    .regular ⟨.polynomial 34,[50,
    16,
    55],⟨areaIndex (2,5,8),true,(74193/200000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,5,8),true,(74193/200000)⟩,
    ⟨areaIndex (2,4,8),true,(38693/125000)⟩,
    ⟨areaIndex (1,8,9),true,(298113/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(14767/40000)⟩,
    ⟨areaIndex (1,4,7),true,(6651/15625)⟩,
    ⟨areaIndex (1,3,9),true,(80537/250000)⟩,
    ⟨areaIndex (1,3,5),true,(405443/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(396439/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 35,[47,
    72,
    61],⟨areaIndex (3,4,8),true,(75311/250000)⟩⟩,
    .regular ⟨.polynomial 36,[48,
    51,
    57],⟨areaIndex (3,5,8),true,(31473/100000)⟩⟩,
    .regular ⟨.polynomial 37,[63,
    29,
    46],⟨areaIndex (4,6,8),true,(39261/125000)⟩⟩,
    .regular ⟨.polynomial 38,[59,
    18,
    47],⟨areaIndex (5,6,8),true,(35507/100000)⟩⟩,
    .regular ⟨.polynomial 39,[60,
    18,
    47],⟨areaIndex (5,7,8),true,(377223/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[108,
    66,
    7],⟨areaIndex (1,4,9),false,(125451/250000)⟩⟩,
    .regular ⟨.polynomial 1,[105,
    62,
    8],⟨areaIndex (1,5,9),false,(121497/200000)⟩⟩,
    .regular ⟨.polynomial 40,[18,
    73,
    27,
    79,
    30],⟨areaIndex (0,4,9),true,(19103/125000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,9),true,(19103/125000)⟩,
    ⟨areaIndex (1,5,9),false,(121497/200000)⟩,
    ⟨areaIndex (1,4,9),false,(125451/250000)⟩,
    ⟨areaIndex (5,7,8),true,(377223/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(35507/100000)⟩,
    ⟨areaIndex (4,6,8),true,(39261/125000)⟩,
    ⟨areaIndex (3,5,8),true,(31473/100000)⟩,
    ⟨areaIndex (3,4,8),true,(75311/250000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 2,[125,
    50,
    12,
    96,
    117],⟨areaIndex (2,4,7),true,(109511/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[126,
    31,
    12,
    97,
    85],⟨areaIndex (1,3,7),true,(103647/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[18,
    66,
    12,
    27,
    3],⟨areaIndex (2,8,9),true,(124619/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    77,
    30,
    83,
    5],⟨areaIndex (3,5,9),true,(53561/500000)⟩⟩,
    .regular ⟨.polynomial 6,[116,
    80,
    107,
    11,
    75],⟨areaIndex (1,3,8),true,(149131/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[20,
    74,
    117,
    85,
    86],⟨areaIndex (1,4,9),true,(24309/125000)⟩⟩,
    .regular ⟨.polynomial 8,[1,
    75,
    16,
    13,
    117],⟨areaIndex (3,8,9),true,(116107/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[121,
    77,
    19,
    81,
    9],⟨areaIndex (4,5,7),true,(24031/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,5,7),true,(24031/250000)⟩,
    ⟨areaIndex (3,8,9),true,(116107/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(24309/125000)⟩,
    ⟨areaIndex (1,3,8),true,(149131/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(53561/500000)⟩,
    ⟨areaIndex (2,8,9),true,(124619/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(103647/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(109511/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 10,[120,
    112,
    2,
    113,
    34],⟨areaIndex (1,4,6),true,(150731/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[117,
    113,
    36,
    114,
    35],⟨areaIndex (1,5,6),true,(161159/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[115,
    33,
    114,
    14,
    119],⟨areaIndex (6,8,9),true,(28173/250000)⟩⟩,
    .regular ⟨.polynomial 12,[22,
    75,
    21,
    33,
    12],⟨areaIndex (7,8,9),true,(32987/250000)⟩⟩,
    .regular ⟨.polynomial 13,[57,
    88,
    108,
    19,
    106],⟨areaIndex (3,4,7),true,(135147/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[56,
    89,
    109,
    19,
    107],⟨areaIndex (3,5,7),true,(141399/1000000)⟩⟩,
    .support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [52,
    108] ⟨areaIndex (2,6,8),true,(21523/200000)⟩,
    .support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    130] ⟨areaIndex (1,2,3),true,(110991/1000000)⟩]
def state9 : List Endpoint := [⟨areaIndex (1,2,3),true,(110991/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(21523/200000)⟩,
    ⟨areaIndex (3,5,7),true,(141399/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(135147/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(32987/250000)⟩,
    ⟨areaIndex (6,8,9),true,(28173/250000)⟩,
    ⟨areaIndex (1,5,6),true,(161159/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(150731/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    42] ⟨areaIndex (1,7,8),true,(171607/1000000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    98] ⟨areaIndex (3,4,6),true,(19269/125000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    99] ⟨areaIndex (2,3,4),true,(75961/500000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    97] ⟨areaIndex (3,5,6),true,(152583/1000000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    98] ⟨areaIndex (2,3,5),true,(79707/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[165,
    109,
    154,
    164,
    40,
    55,
    17],⟨areaIndex (3,6,9),true,(136637/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[166,
    110,
    155,
    165,
    39,
    108,
    25],⟨areaIndex (6,7,8),true,(163049/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[161,
    1,
    152,
    164,
    171,
    7,
    39],⟨areaIndex (1,2,6),true,(16029/125000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,2,6),true,(16029/125000)⟩,
    ⟨areaIndex (6,7,8),true,(163049/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(136637/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(79707/500000)⟩,
    ⟨areaIndex (3,5,6),true,(152583/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(75961/500000)⟩,
    ⟨areaIndex (3,4,6),true,(19269/125000)⟩,
    ⟨areaIndex (1,7,8),true,(171607/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[162,
    2,
    153,
    165,
    169,
    22,
    35],⟨areaIndex (1,6,7),true,(134413/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[160,
    62,
    156,
    161,
    45,
    32,
    101],⟨areaIndex (3,6,8),true,(77673/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[152,
    114,
    16,
    2,
    38,
    25,
    18],⟨areaIndex (4,6,7),true,(227/1600)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[153,
    115,
    17,
    3,
    38,
    60,
    49],⟨areaIndex (6,7,9),true,(35829/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[147,
    8,
    18,
    146,
    22,
    108,
    102],⟨areaIndex (4,6,9),true,(54547/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[140,
    98,
    39,
    23,
    13,
    10,
    124],⟨areaIndex (2,3,9),true,(22909/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[141,
    99,
    40,
    24,
    155,
    29,
    116],⟨areaIndex (2,7,9),true,(6157/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[138,
    35,
    136,
    21,
    15,
    10,
    126],⟨areaIndex (2,3,6),true,(52791/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,3,6),true,(52791/500000)⟩,
    ⟨areaIndex (2,7,9),true,(6157/62500)⟩,
    ⟨areaIndex (2,3,9),true,(22909/200000)⟩,
    ⟨areaIndex (4,6,9),true,(54547/500000)⟩,
    ⟨areaIndex (6,7,9),true,(35829/250000)⟩,
    ⟨areaIndex (4,6,7),true,(227/1600)⟩,
    ⟨areaIndex (3,6,8),true,(77673/500000)⟩,
    ⟨areaIndex (1,6,7),true,(134413/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[139,
    96,
    42,
    59,
    46,
    110],⟨areaIndex (3,5,9),false,(158569/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[140,
    97,
    43,
    60,
    31,
    19,
    109],⟨areaIndex (3,7,9),true,(2711/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[135,
    6,
    138,
    9,
    148,
    26,
    108],⟨areaIndex (4,5,6),true,(46691/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[61,
    24,
    139,
    140,
    182,
    169,
    35],⟨areaIndex (0,4,6),true,(36213/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[62,
    25,
    140,
    141,
    182,
    54,
    64],⟨areaIndex (0,5,6),true,(161413/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[118,
    106,
    30,
    117,
    58,
    174,
    55],⟨areaIndex (0,5,9),true,(100699/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[119,
    107,
    31,
    118,
    52,
    152,
    146],⟨areaIndex (1,5,9),true,(3998/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[120,
    108,
    32,
    119,
    34,
    150],⟨areaIndex (1,8,9),false,(273733/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,8,9),false,(273733/500000)⟩,
    ⟨areaIndex (1,5,9),true,(3998/15625)⟩,
    ⟨areaIndex (0,5,9),true,(100699/500000)⟩,
    ⟨areaIndex (0,5,6),true,(161413/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(36213/250000)⟩,
    ⟨areaIndex (4,5,6),true,(46691/500000)⟩,
    ⟨areaIndex (3,7,9),true,(2711/25000)⟩,
    ⟨areaIndex (3,5,9),false,(158569/500000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[121,
    109,
    33,
    120,
    19,
    132,
    48],⟨areaIndex (2,5,9),true,(77241/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[122,
    110,
    34,
    121,
    9,
    132,
    26],⟨areaIndex (2,6,9),true,(19571/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[123,
    111,
    35,
    122,
    22,
    7,
    46],⟨areaIndex (5,6,9),true,(15067/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[124,
    112,
    36,
    123,
    29,
    35,
    46],⟨areaIndex (5,7,9),true,(154391/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    185,
    24],⟨areaIndex (0,3,5),true,(101749/250000)⟩⟩,
    .regular ⟨.polynomial 22,[186,
    175,
    19],⟨areaIndex (0,3,8),true,(170673/500000)⟩⟩,
    .regular ⟨.polynomial 23,[187,
    175,
    24],⟨areaIndex (0,3,9),true,(322637/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[174,
    47,
    116],⟨areaIndex (0,4,8),true,(42353/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,4,8),true,(42353/125000)⟩,
    ⟨areaIndex (0,3,9),true,(322637/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(170673/500000)⟩,
    ⟨areaIndex (0,3,5),true,(101749/250000)⟩,
    ⟨areaIndex (5,7,9),true,(154391/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(15067/100000)⟩,
    ⟨areaIndex (2,6,9),true,(19571/200000)⟩,
    ⟨areaIndex (2,5,9),true,(77241/500000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 24,[175,
    10,
    112],⟨areaIndex (0,5,8),true,(193699/500000)⟩⟩,
    .regular ⟨.polynomial 25,[180,
    179,
    26],⟨areaIndex (0,7,8),true,(349049/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[26,
    154,
    8],⟨areaIndex (1,2,9),true,(319087/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[42,
    169,
    33],⟨areaIndex (1,3,4),true,(397883/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[42,
    170,
    32],⟨areaIndex (1,3,5),true,(203371/500000)⟩⟩,
    .regular ⟨.polynomial 29,[171,
    157,
    31],⟨areaIndex (1,3,9),true,(322637/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[45,
    29,
    27],⟨areaIndex (1,4,7),true,(427019/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[30,
    159,
    27],⟨areaIndex (1,7,9),true,(370729/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,7,9),true,(370729/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(427019/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(322637/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(203371/500000)⟩,
    ⟨areaIndex (1,3,4),true,(397883/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(319087/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(349049/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(193699/500000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 32,[161,
    160,
    45],⟨areaIndex (1,8,9),true,(74673/250000)⟩⟩,
    .regular ⟨.polynomial 33,[54,
    146,
    126],⟨areaIndex (2,4,8),true,(310619/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[55,
    17,
    122],⟨areaIndex (2,5,8),true,(372101/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[52,
    139,
    128],⟨areaIndex (3,4,8),true,(302107/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[53,
    56,
    124],⟨areaIndex (3,5,8),true,(316229/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[130,
    32,
    50],⟨areaIndex (4,6,8),true,(157393/500000)⟩⟩,
    .regular ⟨.polynomial 38,[126,
    19,
    51],⟨areaIndex (5,6,8),true,(178181/500000)⟩⟩,
    .regular ⟨.polynomial 39,[127,
    19,
    51],⟨areaIndex (5,7,8),true,(379339/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (5,7,8),true,(379339/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(178181/500000)⟩,
    ⟨areaIndex (4,6,8),true,(157393/500000)⟩,
    ⟨areaIndex (3,5,8),true,(316229/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(302107/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(372101/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(310619/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(74673/250000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 0,[175,
    133,
    7],⟨areaIndex (1,4,9),false,(20049/40000)⟩⟩,
    .regular ⟨.polynomial 1,[172,
    129,
    8],⟨areaIndex (1,5,9),false,(303453/500000)⟩⟩,
    .regular ⟨.polynomial 40,[19,
    140,
    28,
    146,
    33],⟨areaIndex (0,4,9),true,(19209/125000)⟩⟩,
    .regular ⟨.polynomial 2,[192,
    54,
    12,
    163,
    184],⟨areaIndex (2,4,7),true,(109789/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[193,
    34,
    12,
    164,
    152],⟨areaIndex (1,3,7),true,(52011/500000)⟩⟩,
    .regular ⟨.polynomial 5,[15,
    143,
    30,
    149,
    4],⟨areaIndex (3,5,9),true,(107339/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[182,
    146,
    53,
    10,
    141],⟨areaIndex (1,3,8),true,(149583/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[19,
    140,
    183,
    151,
    152],⟨areaIndex (1,4,9),true,(194729/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,4,9),true,(194729/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(149583/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(107339/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(52011/500000)⟩,
    ⟨areaIndex (2,4,7),true,(109789/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(19209/125000)⟩,
    ⟨areaIndex (1,5,9),false,(303453/500000)⟩,
    ⟨areaIndex (1,4,9),false,(20049/40000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 8,[1,
    141,
    15,
    12,
    183],⟨areaIndex (3,8,9),true,(58319/500000)⟩⟩,
    .regular ⟨.polynomial 9,[187,
    143,
    18,
    147,
    8],⟨areaIndex (4,5,7),true,(96487/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[186,
    178,
    2,
    179,
    34],⟨areaIndex (1,4,6),true,(18847/125000)⟩⟩,
    .regular ⟨.polynomial 42,[183,
    179,
    36,
    180,
    35],⟨areaIndex (1,5,6),true,(80581/500000)⟩⟩,
    .regular ⟨.polynomial 11,[181,
    33,
    180,
    13,
    185],⟨areaIndex (6,8,9),true,(5657/50000)⟩⟩,
    .regular ⟨.polynomial 12,[21,
    141,
    20,
    33,
    11],⟨areaIndex (7,8,9),true,(132793/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[59,
    154,
    174,
    18,
    172],⟨areaIndex (3,4,7),true,(13543/100000)⟩⟩,
    .regular ⟨.polynomial 14,[58,
    155,
    175,
    18,
    173],⟨areaIndex (3,5,7),true,(141877/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,5,7),true,(141877/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(13543/100000)⟩,
    ⟨areaIndex (7,8,9),true,(132793/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(5657/50000)⟩,
    ⟨areaIndex (1,5,6),true,(80581/500000)⟩,
    ⟨areaIndex (1,4,6),true,(18847/125000)⟩,
    ⟨areaIndex (4,5,7),true,(96487/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(58319/500000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [54,
    174] ⟨areaIndex (2,6,8),true,(27/250)⟩,
    .support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [30,
    196] ⟨areaIndex (1,2,3),true,(27753/250000)⟩,
    .support 45 ⟨areaIndex (1,2,9),areaIndex (1,8,9),areaIndex (1,2,8),(1023/1000)⟩ [31,
    42] ⟨areaIndex (1,2,8),true,(5933/40000)⟩,
    .support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    43] ⟨areaIndex (1,7,8),true,(17233/100000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    165] ⟨areaIndex (3,4,6),true,(30899/200000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    166] ⟨areaIndex (2,3,4),true,(3049/20000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    164] ⟨areaIndex (3,5,6),true,(76569/500000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    165] ⟨areaIndex (2,3,5),true,(79951/500000)⟩]
def state18 : List Endpoint := [⟨areaIndex (2,3,5),true,(79951/500000)⟩,
    ⟨areaIndex (3,5,6),true,(76569/500000)⟩,
    ⟨areaIndex (2,3,4),true,(3049/20000)⟩,
    ⟨areaIndex (3,4,6),true,(30899/200000)⟩,
    ⟨areaIndex (1,7,8),true,(17233/100000)⟩,
    ⟨areaIndex (1,2,8),true,(5933/40000)⟩,
    ⟨areaIndex (1,2,3),true,(27753/250000)⟩,
    ⟨areaIndex (2,6,8),true,(27/250)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[232,
    176,
    51,
    231,
    41,
    58,
    18],⟨areaIndex (3,6,9),true,(68443/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[233,
    177,
    52,
    232,
    39,
    175,
    25],⟨areaIndex (6,7,8),true,(3267/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[228,
    1,
    219,
    231,
    238,
    8,
    39],⟨areaIndex (1,2,6),true,(32061/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[229,
    2,
    220,
    232,
    236,
    22,
    35],⟨areaIndex (1,6,7),true,(134691/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[227,
    65,
    223,
    56,
    46,
    32,
    168],⟨areaIndex (3,6,8),true,(15581/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[219,
    181,
    17,
    2,
    38,
    25,
    19],⟨areaIndex (4,6,7),true,(35587/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[220,
    182,
    18,
    3,
    38,
    63,
    50],⟨areaIndex (6,7,9),true,(71907/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[214,
    8,
    19,
    213,
    23,
    175,
    169],⟨areaIndex (4,6,9),true,(109193/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,6,9),true,(109193/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(71907/500000)⟩,
    ⟨areaIndex (4,6,7),true,(35587/250000)⟩,
    ⟨areaIndex (3,6,8),true,(15581/100000)⟩,
    ⟨areaIndex (1,6,7),true,(134691/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(32061/250000)⟩,
    ⟨areaIndex (6,7,8),true,(3267/20000)⟩,
    ⟨areaIndex (3,6,9),true,(68443/500000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[207,
    165,
    39,
    24,
    14,
    10,
    191],⟨areaIndex (2,3,9),true,(57381/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[208,
    166,
    40,
    25,
    222,
    29,
    183],⟨areaIndex (2,7,9),true,(12327/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[205,
    35,
    203,
    22,
    16,
    10,
    193],⟨areaIndex (2,3,6),true,(52829/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,8,false⟩,[206,
    163,
    42,
    60,
    16,
    40],⟨areaIndex (2,8,9),true,(125113/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[207,
    164,
    43,
    61,
    47,
    178],⟨areaIndex (3,5,9),false,(316679/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[208,
    165,
    44,
    62,
    32,
    21,
    177],⟨areaIndex (3,7,9),true,(54323/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[203,
    7,
    206,
    10,
    216,
    28,
    176],⟨areaIndex (4,5,6),true,(93427/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    26,
    207,
    208,
    250,
    55,
    36],⟨areaIndex (0,4,6),true,(29013/200000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,4,6),true,(29013/200000)⟩,
    ⟨areaIndex (4,5,6),true,(93427/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(54323/500000)⟩,
    ⟨areaIndex (3,5,9),false,(316679/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(125113/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(52829/500000)⟩,
    ⟨areaIndex (2,7,9),true,(12327/125000)⟩,
    ⟨areaIndex (2,3,9),true,(57381/500000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    27,
    208,
    209,
    250,
    55,
    66],⟨areaIndex (0,5,6),true,(10089/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[186,
    174,
    32,
    185,
    60,
    242,
    56],⟨areaIndex (0,5,9),true,(201617/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[187,
    175,
    33,
    186,
    53,
    220,
    214],⟨areaIndex (1,5,9),true,(32013/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[188,
    176,
    34,
    187,
    36,
    218],⟨areaIndex (1,8,9),false,(109477/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[189,
    177,
    35,
    188,
    20,
    200,
    49],⟨areaIndex (2,5,9),true,(38693/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[190,
    178,
    36,
    189,
    10,
    200,
    28],⟨areaIndex (2,6,9),true,(97937/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[191,
    179,
    37,
    190,
    23,
    7,
    47],⟨areaIndex (5,6,9),true,(151029/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[192,
    180,
    38,
    191,
    31,
    37,
    47],⟨areaIndex (5,7,9),true,(9693/62500)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (5,7,9),true,(9693/62500)⟩,
    ⟨areaIndex (5,6,9),true,(151029/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(97937/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(38693/250000)⟩,
    ⟨areaIndex (1,8,9),false,(109477/200000)⟩,
    ⟨areaIndex (1,5,9),true,(32013/125000)⟩,
    ⟨areaIndex (0,5,9),true,(201617/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(10089/62500)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 21,[7,
    253,
    25],⟨areaIndex (0,3,5),true,(203781/500000)⟩⟩,
    .regular ⟨.polynomial 22,[254,
    243,
    20],⟨areaIndex (0,3,8),true,(34181/100000)⟩⟩,
    .regular ⟨.polynomial 23,[255,
    243,
    25],⟨areaIndex (0,3,9),true,(161443/500000)⟩⟩,
    .regular ⟨.polynomial 44,[242,
    48,
    184],⟨areaIndex (0,4,8),true,(42459/125000)⟩⟩,
    .regular ⟨.polynomial 24,[243,
    10,
    180],⟨areaIndex (0,5,8),true,(387617/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[248,
    247,
    27],⟨areaIndex (0,7,8),true,(6987/20000)⟩⟩,
    .regular ⟨.polynomial 46,[43,
    27,
    209],⟨areaIndex (1,2,4),true,(18601/50000)⟩⟩,
    .regular ⟨.polynomial 26,[28,
    223,
    9],⟨areaIndex (1,2,9),true,(319181/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,2,9),true,(319181/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(18601/50000)⟩,
    ⟨areaIndex (0,7,8),true,(6987/20000)⟩,
    ⟨areaIndex (0,5,8),true,(387617/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(42459/125000)⟩,
    ⟨areaIndex (0,3,9),true,(161443/500000)⟩,
    ⟨areaIndex (0,3,8),true,(34181/100000)⟩,
    ⟨areaIndex (0,3,5),true,(203781/500000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 27,[45,
    238,
    35],⟨areaIndex (1,3,4),true,(398271/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[45,
    239,
    34],⟨areaIndex (1,3,5),true,(4073/10000)⟩⟩,
    .regular ⟨.polynomial 29,[240,
    226,
    33],⟨areaIndex (1,3,9),true,(161443/500000)⟩⟩,
    .regular ⟨.polynomial 30,[48,
    31,
    29],⟨areaIndex (1,4,7),true,(85563/200000)⟩⟩,
    .regular ⟨.polynomial 31,[32,
    228,
    29],⟨areaIndex (1,7,9),true,(74301/200000)⟩⟩,
    .regular ⟨.polynomial 32,[230,
    229,
    48],⟨areaIndex (1,8,9),true,(14957/50000)⟩⟩,
    .regular ⟨.polynomial 33,[26,
    215,
    195],⟨areaIndex (2,4,8),true,(311113/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[27,
    18,
    191],⟨areaIndex (2,5,8),true,(74577/200000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,5,8),true,(74577/200000)⟩,
    ⟨areaIndex (2,4,8),true,(311113/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(14957/50000)⟩,
    ⟨areaIndex (1,7,9),true,(74301/200000)⟩,
    ⟨areaIndex (1,4,7),true,(85563/200000)⟩,
    ⟨areaIndex (1,3,9),true,(161443/500000)⟩,
    ⟨areaIndex (1,3,5),true,(4073/10000)⟩,
    ⟨areaIndex (1,3,4),true,(398271/1000000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 35,[55,
    208,
    197],⟨areaIndex (3,4,8),true,(151319/500000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    59,
    193],⟨areaIndex (3,5,8),true,(316977/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[199,
    34,
    53],⟨areaIndex (4,6,8),true,(315333/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[195,
    20,
    54],⟨areaIndex (5,6,8),true,(357169/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[196,
    20,
    54],⟨areaIndex (5,7,8),true,(380881/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[244,
    202,
    7],⟨areaIndex (1,4,9),false,(500777/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[241,
    198,
    8],⟨areaIndex (1,5,9),false,(303229/500000)⟩⟩,
    .regular ⟨.polynomial 40,[20,
    209,
    29,
    215,
    34],⟨areaIndex (0,4,9),true,(9627/62500)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,4,9),true,(9627/62500)⟩,
    ⟨areaIndex (1,5,9),false,(303229/500000)⟩,
    ⟨areaIndex (1,4,9),false,(500777/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(380881/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(357169/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(315333/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(316977/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(151319/500000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 2,[261,
    57,
    12,
    232,
    253],⟨areaIndex (2,4,7),true,(11/100)⟩⟩,
    .regular ⟨.polynomial 47,[55,
    249,
    18,
    66,
    258],⟨areaIndex (1,2,8),true,(7423/50000)⟩⟩,
    .regular ⟨.polynomial 3,[263,
    36,
    13,
    234,
    222],⟨areaIndex (1,3,7),true,(20847/200000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    203,
    13,
    11,
    246],⟨areaIndex (2,8,9),true,(125527/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    214,
    33,
    220,
    6],⟨areaIndex (3,5,9),true,(4301/40000)⟩⟩,
    .regular ⟨.polynomial 6,[253,
    217,
    57,
    12,
    212],⟨areaIndex (1,3,8),true,(74991/500000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    211,
    254,
    222,
    223],⟨areaIndex (1,4,9),true,(194799/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[1,
    212,
    17,
    14,
    254],⟨areaIndex (3,8,9),true,(117009/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,8,9),true,(117009/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(194799/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(74991/500000)⟩,
    ⟨areaIndex (3,5,9),true,(4301/40000)⟩,
    ⟨areaIndex (2,8,9),true,(125527/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(20847/200000)⟩,
    ⟨areaIndex (1,2,8),true,(7423/50000)⟩,
    ⟨areaIndex (2,4,7),true,(11/100)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 9,[258,
    214,
    20,
    218,
    10],⟨areaIndex (4,5,7),true,(96721/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[257,
    249,
    2,
    250,
    37],⟨areaIndex (1,4,6),true,(15081/100000)⟩⟩,
    .regular ⟨.polynomial 42,[254,
    250,
    39,
    251,
    38],⟨areaIndex (1,5,6),true,(80613/500000)⟩⟩,
    .regular ⟨.polynomial 11,[252,
    36,
    251,
    15,
    256],⟨areaIndex (6,8,9),true,(567/5000)⟩⟩,
    .regular ⟨.polynomial 12,[23,
    212,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(33367/250000)⟩⟩,
    .regular ⟨.polynomial 13,[63,
    225,
    245,
    20,
    243],⟨areaIndex (3,4,7),true,(27149/200000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    226,
    246,
    20,
    244],⟨areaIndex (3,5,7),true,(28449/200000)⟩⟩,
    .support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [58,
    245] ⟨areaIndex (2,6,8),true,(108323/1000000)⟩]
def state26 : List Endpoint := [⟨areaIndex (2,6,8),true,(108323/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(28449/200000)⟩,
    ⟨areaIndex (3,4,7),true,(27149/200000)⟩,
    ⟨areaIndex (7,8,9),true,(33367/250000)⟩,
    ⟨areaIndex (6,8,9),true,(567/5000)⟩,
    ⟨areaIndex (1,5,6),true,(80613/500000)⟩,
    ⟨areaIndex (1,4,6),true,(15081/100000)⟩,
    ⟨areaIndex (4,5,7),true,(96721/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    267] ⟨areaIndex (1,2,3),true,(22209/200000)⟩,
    .support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(2159/12500)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    235] ⟨areaIndex (3,4,6),true,(154763/1000000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    236] ⟨areaIndex (2,3,4),true,(38173/250000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    234] ⟨areaIndex (3,5,6),true,(30697/200000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    235] ⟨areaIndex (2,3,5),true,(160239/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[302,
    246,
    53,
    301,
    43,
    61,
    17],⟨areaIndex (3,6,9),true,(137087/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[303,
    247,
    54,
    302,
    41,
    245,
    26],⟨areaIndex (6,7,8),true,(163589/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (6,7,8),true,(163589/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(137087/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(160239/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(30697/200000)⟩,
    ⟨areaIndex (2,3,4),true,(38173/250000)⟩,
    ⟨areaIndex (3,4,6),true,(154763/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(2159/12500)⟩,
    ⟨areaIndex (1,2,3),true,(22209/200000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[298,
    1,
    289,
    301,
    308,
    7,
    40],⟨areaIndex (1,2,6),true,(64131/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[299,
    2,
    290,
    302,
    306,
    22,
    36],⟨areaIndex (1,6,7),true,(67417/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[297,
    68,
    293,
    58,
    48,
    33,
    238],⟨areaIndex (3,6,8),true,(78039/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[289,
    251,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(142651/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[290,
    252,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(9007/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[284,
    8,
    18,
    283,
    22,
    245,
    239],⟨areaIndex (4,6,9),true,(109241/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[277,
    235,
    40,
    23,
    13,
    10,
    261],⟨areaIndex (2,3,9),true,(114877/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[278,
    236,
    41,
    24,
    292,
    30,
    253],⟨areaIndex (2,7,9),true,(19739/200000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,7,9),true,(19739/200000)⟩,
    ⟨areaIndex (2,3,9),true,(114877/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(109241/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(9007/62500)⟩,
    ⟨areaIndex (4,6,7),true,(142651/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(78039/500000)⟩,
    ⟨areaIndex (1,6,7),true,(67417/500000)⟩,
    ⟨areaIndex (1,2,6),true,(64131/500000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[275,
    36,
    273,
    21,
    15,
    10,
    263],⟨areaIndex (2,3,6),true,(26429/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[276,
    233,
    43,
    62,
    47,
    247],⟨areaIndex (3,5,9),false,(63273/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[277,
    234,
    44,
    63,
    31,
    19,
    246],⟨areaIndex (3,7,9),true,(54399/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[272,
    6,
    275,
    9,
    285,
    26,
    245],⟨areaIndex (4,5,6),true,(5841/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    276,
    277,
    319,
    56,
    36],⟨areaIndex (0,4,6),true,(72639/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    277,
    278,
    319,
    56,
    67],⟨areaIndex (0,5,6),true,(40377/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[255,
    243,
    30,
    254,
    61,
    311,
    57],⟨areaIndex (0,5,9),true,(201757/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[256,
    244,
    31,
    255,
    53,
    289,
    283],⟨areaIndex (1,5,9),true,(64051/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (1,5,9),true,(64051/250000)⟩,
    ⟨areaIndex (0,5,9),true,(201757/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(40377/250000)⟩,
    ⟨areaIndex (0,4,6),true,(72639/500000)⟩,
    ⟨areaIndex (4,5,6),true,(5841/62500)⟩,
    ⟨areaIndex (3,7,9),true,(54399/500000)⟩,
    ⟨areaIndex (3,5,9),false,(63273/200000)⟩,
    ⟨areaIndex (2,3,6),true,(26429/250000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[257,
    245,
    32,
    256,
    34,
    287],⟨areaIndex (1,8,9),false,(273657/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[258,
    246,
    33,
    257,
    19,
    269,
    49],⟨areaIndex (2,5,9),true,(38743/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[259,
    247,
    34,
    258,
    9,
    269,
    26],⟨areaIndex (2,6,9),true,(19601/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[260,
    248,
    35,
    259,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(75627/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[261,
    249,
    36,
    260,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(155579/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    322,
    24],⟨areaIndex (0,3,5),true,(407993/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[323,
    312,
    19],⟨areaIndex (0,3,8),true,(171039/500000)⟩⟩,
    .regular ⟨.polynomial 23,[324,
    312,
    24],⟨areaIndex (0,3,9),true,(323087/1000000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,3,9),true,(323087/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(171039/500000)⟩,
    ⟨areaIndex (0,3,5),true,(407993/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(155579/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(75627/500000)⟩,
    ⟨areaIndex (2,6,9),true,(19601/200000)⟩,
    ⟨areaIndex (2,5,9),true,(38743/250000)⟩,
    ⟨areaIndex (1,8,9),false,(273657/500000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 44,[311,
    48,
    253],⟨areaIndex (0,4,8),true,(5313/15625)⟩⟩,
    .regular ⟨.polynomial 24,[312,
    10,
    249],⟨areaIndex (0,5,8),true,(387757/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[317,
    316,
    26],⟨areaIndex (0,7,8),true,(349589/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[41,
    26,
    278],⟨areaIndex (1,2,4),true,(46509/125000)⟩⟩,
    .regular ⟨.polynomial 26,[27,
    292,
    9],⟨areaIndex (1,2,9),true,(319267/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[43,
    307,
    34],⟨areaIndex (1,3,4),true,(398573/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[43,
    308,
    33],⟨areaIndex (1,3,5),true,(407711/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[309,
    295,
    32],⟨areaIndex (1,3,9),true,(323087/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,3,9),true,(323087/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(407711/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(398573/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(319267/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(46509/125000)⟩,
    ⟨areaIndex (0,7,8),true,(349589/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(387757/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(5313/15625)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 30,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(85659/200000)⟩⟩,
    .regular ⟨.polynomial 31,[31,
    297,
    28],⟨areaIndex (1,7,9),true,(185973/500000)⟩⟩,
    .regular ⟨.polynomial 32,[299,
    298,
    46],⟨areaIndex (1,8,9),true,(1497/5000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    284,
    264],⟨areaIndex (2,4,8),true,(311527/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[56,
    18,
    260],⟨areaIndex (2,5,8),true,(373499/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[53,
    277,
    266],⟨areaIndex (3,4,8),true,(303009/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[54,
    57,
    262],⟨areaIndex (3,5,8),true,(158767/500000)⟩⟩,
    .regular ⟨.polynomial 37,[268,
    33,
    51],⟨areaIndex (4,6,8),true,(315641/1000000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (4,6,8),true,(315641/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(158767/500000)⟩,
    ⟨areaIndex (3,4,8),true,(303009/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(373499/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(311527/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(1497/5000)⟩,
    ⟨areaIndex (1,7,9),true,(185973/500000)⟩,
    ⟨areaIndex (1,4,7),true,(85659/200000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 38,[264,
    20,
    52],⟨areaIndex (5,6,8),true,(178827/500000)⟩⟩,
    .regular ⟨.polynomial 39,[265,
    20,
    52],⟨areaIndex (5,7,8),true,(382047/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[313,
    271,
    7],⟨areaIndex (1,4,9),false,(500517/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[310,
    267,
    8],⟨areaIndex (1,5,9),false,(303099/500000)⟩⟩,
    .regular ⟨.polynomial 40,[20,
    278,
    29,
    284,
    34],⟨areaIndex (0,4,9),true,(30857/200000)⟩⟩,
    .regular ⟨.polynomial 2,[330,
    55,
    12,
    301,
    322],⟨areaIndex (2,4,7),true,(22031/200000)⟩⟩,
    .regular ⟨.polynomial 47,[53,
    318,
    18,
    64,
    327],⟨areaIndex (1,2,8),true,(7433/50000)⟩⟩,
    .regular ⟨.polynomial 3,[332,
    36,
    13,
    303,
    291],⟨areaIndex (1,3,7),true,(26091/250000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,3,7),true,(26091/250000)⟩,
    ⟨areaIndex (1,2,8),true,(7433/50000)⟩,
    ⟨areaIndex (2,4,7),true,(22031/200000)⟩,
    ⟨areaIndex (0,4,9),true,(30857/200000)⟩,
    ⟨areaIndex (1,5,9),false,(303099/500000)⟩,
    ⟨areaIndex (1,4,9),false,(500517/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(382047/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(178827/500000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 4,[1,
    272,
    13,
    11,
    315],⟨areaIndex (2,8,9),true,(125827/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    283,
    33,
    289,
    6],⟨areaIndex (3,5,9),true,(26909/250000)⟩⟩,
    .regular ⟨.polynomial 6,[322,
    286,
    56,
    12,
    281],⟨areaIndex (1,3,8),true,(18777/125000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    280,
    323,
    291,
    292],⟨areaIndex (1,4,9),true,(194853/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[1,
    281,
    17,
    14,
    323],⟨areaIndex (3,8,9),true,(58623/500000)⟩⟩,
    .regular ⟨.polynomial 9,[327,
    283,
    20,
    287,
    10],⟨areaIndex (4,5,7),true,(4843/50000)⟩⟩,
    .regular ⟨.polynomial 10,[326,
    318,
    2,
    319,
    37],⟨areaIndex (1,4,6),true,(150839/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[323,
    319,
    39,
    320,
    38],⟨areaIndex (1,5,6),true,(161263/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (1,5,6),true,(161263/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(150839/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(4843/50000)⟩,
    ⟨areaIndex (3,8,9),true,(58623/500000)⟩,
    ⟨areaIndex (1,4,9),true,(194853/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(18777/125000)⟩,
    ⟨areaIndex (3,5,9),true,(26909/250000)⟩,
    ⟨areaIndex (2,8,9),true,(125827/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 11,[321,
    36,
    320,
    15,
    325],⟨areaIndex (6,8,9),true,(56779/500000)⟩⟩,
    .regular ⟨.polynomial 12,[23,
    281,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(66951/500000)⟩⟩,
    .regular ⟨.polynomial 13,[62,
    294,
    314,
    20,
    312],⟨areaIndex (3,4,7),true,(16991/125000)⟩⟩,
    .regular ⟨.polynomial 14,[61,
    295,
    315,
    20,
    313],⟨areaIndex (3,5,7),true,(8907/62500)⟩⟩,
    .support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    314] ⟨areaIndex (2,6,8),true,(108509/1000000)⟩,
    .support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    336] ⟨areaIndex (1,2,3),true,(4443/40000)⟩,
    .support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(172951/1000000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    304] ⟨areaIndex (3,4,6),true,(77457/500000)⟩]
def state35 : List Endpoint := [⟨areaIndex (3,4,6),true,(77457/500000)⟩,
    ⟨areaIndex (1,7,8),true,(172951/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(4443/40000)⟩,
    ⟨areaIndex (2,6,8),true,(108509/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(8907/62500)⟩,
    ⟨areaIndex (3,4,7),true,(16991/125000)⟩,
    ⟨areaIndex (7,8,9),true,(66951/500000)⟩,
    ⟨areaIndex (6,8,9),true,(56779/500000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    305] ⟨areaIndex (2,3,4),true,(30579/200000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    303] ⟨areaIndex (3,5,6),true,(76847/500000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    304] ⟨areaIndex (2,3,5),true,(160503/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[371,
    315,
    53,
    370,
    43,
    60,
    17],⟨areaIndex (3,6,9),true,(34303/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[372,
    316,
    54,
    371,
    41,
    314,
    26],⟨areaIndex (6,7,8),true,(163771/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[367,
    1,
    358,
    370,
    377,
    7,
    40],⟨areaIndex (1,2,6),true,(128279/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[368,
    2,
    359,
    371,
    375,
    22,
    36],⟨areaIndex (1,6,7),true,(33729/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[366,
    67,
    362,
    58,
    48,
    33,
    307],⟨areaIndex (3,6,8),true,(19531/125000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,6,8),true,(19531/125000)⟩,
    ⟨areaIndex (1,6,7),true,(33729/250000)⟩,
    ⟨areaIndex (1,2,6),true,(128279/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(163771/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(34303/250000)⟩,
    ⟨areaIndex (2,3,5),true,(160503/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(76847/500000)⟩,
    ⟨areaIndex (2,3,4),true,(30579/200000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[358,
    320,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(71419/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[359,
    321,
    17,
    3,
    39,
    65,
    52],⟨areaIndex (6,7,9),true,(144313/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[353,
    8,
    18,
    352,
    22,
    314,
    308],⟨areaIndex (4,6,9),true,(13659/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[346,
    304,
    40,
    23,
    13,
    10,
    330],⟨areaIndex (2,3,9),true,(22993/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[347,
    305,
    41,
    24,
    361,
    30,
    322],⟨areaIndex (2,7,9),true,(1543/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[344,
    36,
    342,
    21,
    15,
    10,
    332],⟨areaIndex (2,3,6),true,(661/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[345,
    302,
    43,
    62,
    47,
    316],⟨areaIndex (3,5,9),false,(12647/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[346,
    303,
    44,
    63,
    31,
    19,
    315],⟨areaIndex (3,7,9),true,(108903/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (3,7,9),true,(108903/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(12647/40000)⟩,
    ⟨areaIndex (2,3,6),true,(661/6250)⟩,
    ⟨areaIndex (2,7,9),true,(1543/15625)⟩,
    ⟨areaIndex (2,3,9),true,(22993/200000)⟩,
    ⟨areaIndex (4,6,9),true,(13659/125000)⟩,
    ⟨areaIndex (6,7,9),true,(144313/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(71419/500000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[341,
    6,
    344,
    9,
    354,
    26,
    314],⟨areaIndex (4,5,6),true,(93473/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    345,
    346,
    388,
    56,
    36],⟨areaIndex (0,4,6),true,(145389/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    346,
    347,
    388,
    56,
    67],⟨areaIndex (0,5,6),true,(32313/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[324,
    312,
    30,
    323,
    61,
    380,
    57],⟨areaIndex (0,5,9),true,(201859/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[325,
    313,
    31,
    324,
    53,
    358,
    352],⟨areaIndex (1,5,9),true,(256277/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[326,
    314,
    32,
    325,
    34,
    356],⟨areaIndex (1,8,9),false,(68409/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[327,
    315,
    33,
    326,
    19,
    338,
    49],⟨areaIndex (2,5,9),true,(155129/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[328,
    316,
    34,
    327,
    9,
    338,
    26],⟨areaIndex (2,6,9),true,(49023/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (2,6,9),true,(49023/500000)⟩,
    ⟨areaIndex (2,5,9),true,(155129/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(68409/125000)⟩,
    ⟨areaIndex (1,5,9),true,(256277/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(201859/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(32313/200000)⟩,
    ⟨areaIndex (0,4,6),true,(145389/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(93473/1000000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[329,
    317,
    35,
    328,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(37847/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[330,
    318,
    36,
    329,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(6237/40000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    391,
    24],⟨areaIndex (0,3,5),true,(408259/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[392,
    381,
    19],⟨areaIndex (0,3,8),true,(42781/125000)⟩⟩,
    .regular ⟨.polynomial 23,[393,
    381,
    24],⟨areaIndex (0,3,9),true,(80803/250000)⟩⟩,
    .regular ⟨.polynomial 44,[380,
    48,
    322],⟨areaIndex (0,4,8),true,(68057/200000)⟩⟩,
    .regular ⟨.polynomial 24,[381,
    10,
    318],⟨areaIndex (0,5,8),true,(387859/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[386,
    385,
    26],⟨areaIndex (0,7,8),true,(349771/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,7,8),true,(349771/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(387859/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(68057/200000)⟩,
    ⟨areaIndex (0,3,9),true,(80803/250000)⟩,
    ⟨areaIndex (0,3,8),true,(42781/125000)⟩,
    ⟨areaIndex (0,3,5),true,(408259/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(6237/40000)⟩,
    ⟨areaIndex (5,6,9),true,(37847/250000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 46,[41,
    26,
    347],⟨areaIndex (1,2,4),true,(186059/500000)⟩⟩,
    .regular ⟨.polynomial 26,[27,
    361,
    9],⟨areaIndex (1,2,9),true,(12773/40000)⟩⟩,
    .regular ⟨.polynomial 27,[43,
    376,
    34],⟨areaIndex (1,3,4),true,(398753/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[43,
    377,
    33],⟨areaIndex (1,3,5),true,(407957/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[378,
    364,
    32],⟨areaIndex (1,3,9),true,(80803/250000)⟩⟩,
    .regular ⟨.polynomial 30,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(428593/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[31,
    366,
    28],⟨areaIndex (1,7,9),true,(372229/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[368,
    367,
    46],⟨areaIndex (1,8,9),true,(149779/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,8,9),true,(149779/500000)⟩,
    ⟨areaIndex (1,7,9),true,(372229/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(428593/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(80803/250000)⟩,
    ⟨areaIndex (1,3,5),true,(407957/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(398753/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(12773/40000)⟩,
    ⟨areaIndex (1,2,4),true,(186059/500000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 33,[55,
    353,
    333],⟨areaIndex (2,4,8),true,(311827/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[56,
    18,
    329],⟨areaIndex (2,5,8),true,(93489/250000)⟩⟩,
    .regular ⟨.polynomial 35,[53,
    346,
    335],⟨areaIndex (3,4,8),true,(151623/500000)⟩⟩,
    .regular ⟨.polynomial 36,[54,
    57,
    331],⟨areaIndex (3,5,8),true,(158941/500000)⟩⟩,
    .regular ⟨.polynomial 37,[337,
    33,
    51],⟨areaIndex (4,6,8),true,(31583/100000)⟩⟩,
    .regular ⟨.polynomial 38,[333,
    20,
    52],⟨areaIndex (5,6,8),true,(178973/500000)⟩⟩,
    .regular ⟨.polynomial 39,[334,
    20,
    52],⟨areaIndex (5,7,8),true,(382827/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[382,
    340,
    7],⟨areaIndex (1,4,9),false,(500359/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (1,4,9),false,(500359/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(382827/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(178973/500000)⟩,
    ⟨areaIndex (4,6,8),true,(31583/100000)⟩,
    ⟨areaIndex (3,5,8),true,(158941/500000)⟩,
    ⟨areaIndex (3,4,8),true,(151623/500000)⟩,
    ⟨areaIndex (2,5,8),true,(93489/250000)⟩,
    ⟨areaIndex (2,4,8),true,(311827/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 1,[379,
    336,
    8],⟨areaIndex (1,5,9),false,(15151/25000)⟩⟩,
    .regular ⟨.polynomial 40,[20,
    347,
    29,
    353,
    34],⟨areaIndex (0,4,9),true,(38611/250000)⟩⟩,
    .regular ⟨.polynomial 2,[399,
    55,
    12,
    370,
    391],⟨areaIndex (2,4,7),true,(110249/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[53,
    387,
    18,
    64,
    396],⟨areaIndex (1,2,8),true,(148789/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[401,
    36,
    13,
    372,
    360],⟨areaIndex (1,3,7),true,(1632/15625)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    341,
    13,
    11,
    384],⟨areaIndex (2,8,9),true,(25207/200000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    352,
    33,
    358,
    6],⟨areaIndex (3,5,9),true,(107707/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[391,
    355,
    56,
    12,
    350],⟨areaIndex (1,3,8),true,(150359/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (1,3,8),true,(150359/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(107707/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(25207/200000)⟩,
    ⟨areaIndex (1,3,7),true,(1632/15625)⟩,
    ⟨areaIndex (1,2,8),true,(148789/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(110249/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(38611/250000)⟩,
    ⟨areaIndex (1,5,9),false,(15151/25000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.polynomial 7,[21,
    349,
    392,
    360,
    361],⟨areaIndex (1,4,9),true,(38977/200000)⟩⟩,
    .regular ⟨.polynomial 8,[1,
    350,
    17,
    14,
    392],⟨areaIndex (3,8,9),true,(58697/500000)⟩⟩,
    .regular ⟨.polynomial 9,[396,
    352,
    20,
    356,
    10],⟨areaIndex (4,5,7),true,(48473/500000)⟩⟩,
    .regular ⟨.polynomial 10,[395,
    387,
    2,
    388,
    37],⟨areaIndex (1,4,6),true,(18857/125000)⟩⟩,
    .regular ⟨.polynomial 42,[392,
    388,
    39,
    389,
    38],⟨areaIndex (1,5,6),true,(20161/125000)⟩⟩,
    .regular ⟨.polynomial 11,[390,
    36,
    389,
    15,
    394],⟨areaIndex (6,8,9),true,(113653/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[23,
    350,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(8387/62500)⟩⟩,
    .regular ⟨.polynomial 13,[62,
    363,
    383,
    20,
    381],⟨areaIndex (3,4,7),true,(6803/50000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,4,7),true,(6803/50000)⟩,
    ⟨areaIndex (7,8,9),true,(8387/62500)⟩,
    ⟨areaIndex (6,8,9),true,(113653/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(20161/125000)⟩,
    ⟨areaIndex (1,4,6),true,(18857/125000)⟩,
    ⟨areaIndex (4,5,7),true,(48473/500000)⟩,
    ⟨areaIndex (3,8,9),true,(58697/500000)⟩,
    ⟨areaIndex (1,4,9),true,(38977/200000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 14,[61,
    364,
    384,
    20,
    382],⟨areaIndex (3,5,7),true,(28539/200000)⟩⟩,
    .support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    383] ⟨areaIndex (2,6,8),true,(108627/1000000)⟩,
    .support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    405] ⟨areaIndex (1,2,3),true,(22219/200000)⟩,
    .support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(86549/500000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    373] ⟨areaIndex (3,4,6),true,(155007/1000000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    374] ⟨areaIndex (2,3,4),true,(153043/1000000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    372] ⟨areaIndex (3,5,6),true,(153819/1000000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    373] ⟨areaIndex (2,3,5),true,(160699/1000000)⟩]
def state44 : List Endpoint := [⟨areaIndex (2,3,5),true,(160699/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(153819/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(153043/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(155007/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(86549/500000)⟩,
    ⟨areaIndex (1,2,3),true,(22219/200000)⟩,
    ⟨areaIndex (2,6,8),true,(108627/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(28539/200000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[440,
    384,
    53,
    439,
    43,
    60,
    17],⟨areaIndex (3,6,9),true,(68647/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[441,
    385,
    54,
    440,
    41,
    383,
    26],⟨areaIndex (6,7,8),true,(20487/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[436,
    1,
    427,
    439,
    446,
    7,
    40],⟨areaIndex (1,2,6),true,(12829/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[437,
    2,
    428,
    440,
    444,
    22,
    36],⟨areaIndex (1,6,7),true,(134969/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[435,
    67,
    431,
    58,
    48,
    33,
    376],⟨areaIndex (3,6,8),true,(78177/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[427,
    389,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(71477/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[428,
    390,
    17,
    3,
    39,
    65,
    52],⟨areaIndex (6,7,9),true,(36113/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[422,
    8,
    18,
    421,
    22,
    383,
    377],⟨areaIndex (4,6,9),true,(10929/100000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (4,6,9),true,(10929/100000)⟩,
    ⟨areaIndex (6,7,9),true,(36113/250000)⟩,
    ⟨areaIndex (4,6,7),true,(71477/500000)⟩,
    ⟨areaIndex (3,6,8),true,(78177/500000)⟩,
    ⟨areaIndex (1,6,7),true,(134969/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(12829/100000)⟩,
    ⟨areaIndex (6,7,8),true,(20487/125000)⟩,
    ⟨areaIndex (3,6,9),true,(68647/500000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[415,
    373,
    40,
    23,
    13,
    10,
    399],⟨areaIndex (2,3,9),true,(28757/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[416,
    374,
    41,
    24,
    430,
    30,
    391],⟨areaIndex (2,7,9),true,(49393/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[413,
    36,
    411,
    21,
    15,
    10,
    401],⟨areaIndex (2,3,6),true,(10579/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[414,
    371,
    43,
    62,
    47,
    385],⟨areaIndex (3,5,9),false,(15803/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[415,
    372,
    44,
    63,
    31,
    19,
    384],⟨areaIndex (3,7,9),true,(108973/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[410,
    6,
    413,
    9,
    423,
    26,
    383],⟨areaIndex (4,5,6),true,(93483/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    414,
    415,
    457,
    56,
    36],⟨areaIndex (0,4,6),true,(145463/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    415,
    416,
    457,
    56,
    67],⟨areaIndex (0,5,6),true,(32321/200000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,5,6),true,(32321/200000)⟩,
    ⟨areaIndex (0,4,6),true,(145463/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(93483/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(108973/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(15803/50000)⟩,
    ⟨areaIndex (2,3,6),true,(10579/100000)⟩,
    ⟨areaIndex (2,7,9),true,(49393/500000)⟩,
    ⟨areaIndex (2,3,9),true,(28757/250000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[393,
    381,
    30,
    392,
    61,
    449,
    57],⟨areaIndex (0,5,9),true,(8077/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[394,
    382,
    31,
    393,
    53,
    427,
    421],⟨areaIndex (1,5,9),true,(256321/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[395,
    383,
    32,
    394,
    34,
    425],⟨areaIndex (1,8,9),false,(273623/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[396,
    384,
    33,
    395,
    19,
    407,
    49],⟨areaIndex (2,5,9),true,(31049/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[397,
    385,
    34,
    396,
    9,
    407,
    26],⟨areaIndex (2,6,9),true,(98073/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[398,
    386,
    35,
    397,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(151469/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[399,
    387,
    36,
    398,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(19519/125000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    460,
    24],⟨areaIndex (0,3,5),true,(51053/125000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,3,5),true,(51053/125000)⟩,
    ⟨areaIndex (5,7,9),true,(19519/125000)⟩,
    ⟨areaIndex (5,6,9),true,(151469/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(98073/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(31049/200000)⟩,
    ⟨areaIndex (1,8,9),false,(273623/500000)⟩,
    ⟨areaIndex (1,5,9),true,(256321/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(8077/40000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 22,[461,
    450,
    19],⟨areaIndex (0,3,8),true,(171177/500000)⟩⟩,
    .regular ⟨.polynomial 23,[462,
    450,
    24],⟨areaIndex (0,3,9),true,(161647/500000)⟩⟩,
    .regular ⟨.polynomial 44,[449,
    48,
    391],⟨areaIndex (0,4,8),true,(85111/250000)⟩⟩,
    .regular ⟨.polynomial 24,[450,
    10,
    387],⟨areaIndex (0,5,8),true,(15517/40000)⟩⟩,
    .regular ⟨.polynomial 25,[455,
    454,
    26],⟨areaIndex (0,7,8),true,(43737/125000)⟩⟩,
    .regular ⟨.polynomial 46,[41,
    26,
    416],⟨areaIndex (1,2,4),true,(186073/500000)⟩⟩,
    .regular ⟨.polynomial 26,[27,
    430,
    9],⟨areaIndex (1,2,9),true,(319363/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[43,
    445,
    34],⟨areaIndex (1,3,4),true,(398863/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (1,3,4),true,(398863/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(319363/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(186073/500000)⟩,
    ⟨areaIndex (0,7,8),true,(43737/125000)⟩,
    ⟨areaIndex (0,5,8),true,(15517/40000)⟩,
    ⟨areaIndex (0,4,8),true,(85111/250000)⟩,
    ⟨areaIndex (0,3,9),true,(161647/500000)⟩,
    ⟨areaIndex (0,3,8),true,(171177/500000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 28,[43,
    446,
    33],⟨areaIndex (1,3,5),true,(408107/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[447,
    433,
    32],⟨areaIndex (1,3,9),true,(161647/500000)⟩⟩,
    .regular ⟨.polynomial 30,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(428779/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[31,
    435,
    28],⟨areaIndex (1,7,9),true,(372421/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[437,
    436,
    46],⟨areaIndex (1,8,9),true,(299653/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    422,
    402],⟨areaIndex (2,4,8),true,(62407/200000)⟩⟩,
    .regular ⟨.polynomial 34,[56,
    18,
    398],⟨areaIndex (2,5,8),true,(9357/25000)⟩⟩,
    .regular ⟨.polynomial 35,[53,
    415,
    404],⟨areaIndex (3,4,8),true,(151697/500000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (3,4,8),true,(151697/500000)⟩,
    ⟨areaIndex (2,5,8),true,(9357/25000)⟩,
    ⟨areaIndex (2,4,8),true,(62407/200000)⟩,
    ⟨areaIndex (1,8,9),true,(299653/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(372421/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(428779/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(161647/500000)⟩,
    ⟨areaIndex (1,3,5),true,(408107/1000000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 36,[54,
    57,
    400],⟨areaIndex (3,5,8),true,(318101/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[406,
    33,
    51],⟨areaIndex (4,6,8),true,(315943/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[402,
    20,
    52],⟨areaIndex (5,6,8),true,(179061/500000)⟩⟩,
    .regular ⟨.polynomial 39,[403,
    20,
    52],⟨areaIndex (5,7,8),true,(23959/62500)⟩⟩,
    .regular ⟨.polynomial 0,[451,
    409,
    7],⟨areaIndex (1,4,9),false,(62533/125000)⟩⟩,
    .regular ⟨.polynomial 1,[448,
    405,
    8],⟨areaIndex (1,5,9),false,(121189/200000)⟩⟩,
    .regular ⟨.polynomial 40,[20,
    416,
    29,
    422,
    34],⟨areaIndex (0,4,9),true,(9659/62500)⟩⟩,
    .regular ⟨.polynomial 2,[468,
    55,
    12,
    439,
    460],⟨areaIndex (2,4,7),true,(110311/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (2,4,7),true,(110311/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(9659/62500)⟩,
    ⟨areaIndex (1,5,9),false,(121189/200000)⟩,
    ⟨areaIndex (1,4,9),false,(62533/125000)⟩,
    ⟨areaIndex (5,7,8),true,(23959/62500)⟩,
    ⟨areaIndex (5,6,8),true,(179061/500000)⟩,
    ⟨areaIndex (4,6,8),true,(315943/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(318101/1000000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.polynomial 47,[53,
    456,
    18,
    64,
    465],⟨areaIndex (1,2,8),true,(148869/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[470,
    36,
    13,
    441,
    429],⟨areaIndex (1,3,7),true,(20901/200000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    410,
    13,
    11,
    453],⟨areaIndex (2,8,9),true,(5047/40000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    421,
    33,
    427,
    6],⟨areaIndex (3,5,9),true,(107751/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[460,
    424,
    56,
    12,
    419],⟨areaIndex (1,3,8),true,(150449/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    418,
    461,
    429,
    430],⟨areaIndex (1,4,9),true,(24363/125000)⟩⟩,
    .regular ⟨.polynomial 8,[1,
    419,
    17,
    14,
    461],⟨areaIndex (3,8,9),true,(23497/200000)⟩⟩,
    .regular ⟨.polynomial 9,[465,
    421,
    20,
    425,
    10],⟨areaIndex (4,5,7),true,(96999/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (4,5,7),true,(96999/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(23497/200000)⟩,
    ⟨areaIndex (1,4,9),true,(24363/125000)⟩,
    ⟨areaIndex (1,3,8),true,(150449/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(107751/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(5047/40000)⟩,
    ⟨areaIndex (1,3,7),true,(20901/200000)⟩,
    ⟨areaIndex (1,2,8),true,(148869/1000000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 10,[464,
    456,
    2,
    457,
    37],⟨areaIndex (1,4,6),true,(75433/500000)⟩⟩,
    .regular ⟨.polynomial 42,[461,
    457,
    39,
    458,
    38],⟨areaIndex (1,5,6),true,(161303/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[459,
    36,
    458,
    15,
    463],⟨areaIndex (6,8,9),true,(113711/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[23,
    419,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(134379/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[62,
    432,
    452,
    20,
    450],⟨areaIndex (3,4,7),true,(34037/250000)⟩⟩,
    .regular ⟨.polynomial 14,[61,
    433,
    453,
    20,
    451],⟨areaIndex (3,5,7),true,(71409/500000)⟩⟩,
    .support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    452] ⟨areaIndex (2,6,8),true,(108701/1000000)⟩,
    .support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    474] ⟨areaIndex (1,2,3),true,(27777/250000)⟩]
def state52 : List Endpoint := [⟨areaIndex (1,2,3),true,(27777/250000)⟩,
    ⟨areaIndex (2,6,8),true,(108701/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(71409/500000)⟩,
    ⟨areaIndex (3,4,7),true,(34037/250000)⟩,
    ⟨areaIndex (7,8,9),true,(134379/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(113711/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(161303/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(75433/500000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(173197/1000000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    442] ⟨areaIndex (3,4,6),true,(155063/1000000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    443] ⟨areaIndex (2,3,4),true,(30629/200000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    441] ⟨areaIndex (3,5,6),true,(30779/200000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    442] ⟨areaIndex (2,3,5),true,(80419/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[509,
    453,
    53,
    508,
    43,
    60,
    17],⟨areaIndex (3,6,9),true,(34337/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[510,
    454,
    54,
    509,
    41,
    452,
    26],⟨areaIndex (6,7,8),true,(163979/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[505,
    1,
    496,
    508,
    515,
    7,
    40],⟨areaIndex (1,2,6),true,(64149/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (1,2,6),true,(64149/500000)⟩,
    ⟨areaIndex (6,7,8),true,(163979/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(34337/250000)⟩,
    ⟨areaIndex (2,3,5),true,(80419/500000)⟩,
    ⟨areaIndex (3,5,6),true,(30779/200000)⟩,
    ⟨areaIndex (2,3,4),true,(30629/200000)⟩,
    ⟨areaIndex (3,4,6),true,(155063/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(173197/1000000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[506,
    2,
    497,
    509,
    513,
    22,
    36],⟨areaIndex (1,6,7),true,(27001/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[504,
    67,
    500,
    58,
    48,
    33,
    445],⟨areaIndex (3,6,8),true,(156421/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[496,
    458,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(143027/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[497,
    459,
    17,
    3,
    39,
    65,
    52],⟨areaIndex (6,7,9),true,(72271/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[491,
    8,
    18,
    490,
    22,
    452,
    446],⟨areaIndex (4,6,9),true,(54651/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[484,
    442,
    40,
    23,
    13,
    10,
    468],⟨areaIndex (2,3,9),true,(115069/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[485,
    443,
    41,
    24,
    499,
    30,
    460],⟨areaIndex (2,7,9),true,(98809/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[482,
    36,
    480,
    21,
    15,
    10,
    470],⟨areaIndex (2,3,6),true,(105811/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (2,3,6),true,(105811/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(98809/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(115069/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(54651/500000)⟩,
    ⟨areaIndex (6,7,9),true,(72271/500000)⟩,
    ⟨areaIndex (4,6,7),true,(143027/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(156421/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(27001/200000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[483,
    440,
    43,
    62,
    47,
    454],⟨areaIndex (3,5,9),false,(315991/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[484,
    441,
    44,
    63,
    31,
    19,
    453],⟨areaIndex (3,7,9),true,(5451/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[479,
    6,
    482,
    9,
    492,
    26,
    452],⟨areaIndex (4,5,6),true,(9349/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    483,
    484,
    526,
    56,
    36],⟨areaIndex (0,4,6),true,(145509/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    484,
    485,
    526,
    56,
    67],⟨areaIndex (0,5,6),true,(161631/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[462,
    450,
    30,
    461,
    61,
    518,
    57],⟨areaIndex (0,5,9),true,(100983/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[463,
    451,
    31,
    462,
    53,
    496,
    490],⟨areaIndex (1,5,9),true,(64087/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[464,
    452,
    32,
    463,
    34,
    494],⟨areaIndex (1,8,9),false,(54723/100000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (1,8,9),false,(54723/100000)⟩,
    ⟨areaIndex (1,5,9),true,(64087/250000)⟩,
    ⟨areaIndex (0,5,9),true,(100983/500000)⟩,
    ⟨areaIndex (0,5,6),true,(161631/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(145509/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(9349/100000)⟩,
    ⟨areaIndex (3,7,9),true,(5451/50000)⟩,
    ⟨areaIndex (3,5,9),false,(315991/1000000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[465,
    453,
    33,
    464,
    19,
    476,
    49],⟨areaIndex (2,5,9),true,(2427/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[466,
    454,
    34,
    465,
    9,
    476,
    26],⟨areaIndex (2,6,9),true,(9809/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[467,
    455,
    35,
    466,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(151519/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[468,
    456,
    36,
    467,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(1563/10000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    529,
    24],⟨areaIndex (0,3,5),true,(204263/500000)⟩⟩,
    .regular ⟨.polynomial 22,[530,
    519,
    19],⟨areaIndex (0,3,8),true,(342421/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[531,
    519,
    24],⟨areaIndex (0,3,9),true,(80837/250000)⟩⟩,
    .regular ⟨.polynomial 44,[518,
    48,
    460],⟨areaIndex (0,4,8),true,(5321/15625)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,4,8),true,(5321/15625)⟩,
    ⟨areaIndex (0,3,9),true,(80837/250000)⟩,
    ⟨areaIndex (0,3,8),true,(342421/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(204263/500000)⟩,
    ⟨areaIndex (5,7,9),true,(1563/10000)⟩,
    ⟨areaIndex (5,6,9),true,(151519/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(9809/100000)⟩,
    ⟨areaIndex (2,5,9),true,(2427/15625)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 24,[519,
    10,
    456],⟨areaIndex (0,5,8),true,(193983/500000)⟩⟩,
    .regular ⟨.polynomial 25,[524,
    523,
    26],⟨areaIndex (0,7,8),true,(349979/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[41,
    26,
    485],⟨areaIndex (1,2,4),true,(93041/250000)⟩⟩,
    .regular ⟨.polynomial 26,[27,
    499,
    9],⟨areaIndex (1,2,9),true,(79847/250000)⟩⟩,
    .regular ⟨.polynomial 27,[43,
    514,
    34],⟨areaIndex (1,3,4),true,(398929/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[43,
    515,
    33],⟨areaIndex (1,3,5),true,(204099/500000)⟩⟩,
    .regular ⟨.polynomial 29,[516,
    502,
    32],⟨areaIndex (1,3,9),true,(80837/250000)⟩⟩,
    .regular ⟨.polynomial 30,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(214449/500000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (1,4,7),true,(214449/500000)⟩,
    ⟨areaIndex (1,3,9),true,(80837/250000)⟩,
    ⟨areaIndex (1,3,5),true,(204099/500000)⟩,
    ⟨areaIndex (1,3,4),true,(398929/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(79847/250000)⟩,
    ⟨areaIndex (1,2,4),true,(93041/250000)⟩,
    ⟨areaIndex (0,7,8),true,(349979/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(193983/500000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 31,[31,
    504,
    28],⟨areaIndex (1,7,9),true,(372547/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[506,
    505,
    46],⟨areaIndex (1,8,9),true,(299711/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    491,
    471],⟨areaIndex (2,4,8),true,(12487/40000)⟩⟩,
    .regular ⟨.polynomial 34,[56,
    18,
    467],⟨areaIndex (2,5,8),true,(374503/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[53,
    484,
    473],⟨areaIndex (3,4,8),true,(60697/200000)⟩⟩,
    .regular ⟨.polynomial 36,[54,
    57,
    469],⟨areaIndex (3,5,8),true,(79559/250000)⟩⟩,
    .regular ⟨.polynomial 37,[475,
    33,
    51],⟨areaIndex (4,6,8),true,(316013/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[471,
    20,
    52],⟨areaIndex (5,6,8),true,(35823/100000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (5,6,8),true,(35823/100000)⟩,
    ⟨areaIndex (4,6,8),true,(316013/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(79559/250000)⟩,
    ⟨areaIndex (3,4,8),true,(60697/200000)⟩,
    ⟨areaIndex (2,5,8),true,(374503/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(12487/40000)⟩,
    ⟨areaIndex (1,8,9),true,(299711/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(372547/1000000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 39,[472,
    20,
    52],⟨areaIndex (5,7,8),true,(383679/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[520,
    478,
    7],⟨areaIndex (1,4,9),false,(250103/500000)⟩⟩,
    .regular ⟨.polynomial 1,[517,
    474,
    8],⟨areaIndex (1,5,9),false,(605887/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[20,
    485,
    29,
    491,
    34],⟨areaIndex (0,4,9),true,(77303/500000)⟩⟩,
    .regular ⟨.polynomial 2,[537,
    55,
    12,
    508,
    529],⟨areaIndex (2,4,7),true,(110351/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[53,
    525,
    18,
    64,
    534],⟨areaIndex (1,2,8),true,(148919/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[539,
    36,
    13,
    510,
    498],⟨areaIndex (1,3,7),true,(52271/500000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    479,
    13,
    11,
    522],⟨areaIndex (2,8,9),true,(126269/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (2,8,9),true,(126269/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(52271/500000)⟩,
    ⟨areaIndex (1,2,8),true,(148919/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(110351/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(77303/500000)⟩,
    ⟨areaIndex (1,5,9),false,(605887/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(250103/500000)⟩,
    ⟨areaIndex (5,7,8),true,(383679/1000000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.polynomial 5,[17,
    490,
    33,
    496,
    6],⟨areaIndex (3,5,9),true,(107779/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[529,
    493,
    56,
    12,
    488],⟨areaIndex (1,3,8),true,(37627/250000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    487,
    530,
    498,
    499],⟨areaIndex (1,4,9),true,(48729/250000)⟩⟩,
    .regular ⟨.polynomial 8,[1,
    488,
    17,
    14,
    530],⟨areaIndex (3,8,9),true,(117541/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[534,
    490,
    20,
    494,
    10],⟨areaIndex (4,5,7),true,(97033/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[533,
    525,
    2,
    526,
    37],⟨areaIndex (1,4,6),true,(150873/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[530,
    526,
    39,
    527,
    38],⟨areaIndex (1,5,6),true,(161313/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[528,
    36,
    527,
    15,
    532],⟨areaIndex (6,8,9),true,(56873/500000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (6,8,9),true,(56873/500000)⟩,
    ⟨areaIndex (1,5,6),true,(161313/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(150873/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(97033/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(117541/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(48729/250000)⟩,
    ⟨areaIndex (1,3,8),true,(37627/250000)⟩,
    ⟨areaIndex (3,5,9),true,(107779/1000000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 12,[23,
    488,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(134499/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[62,
    501,
    521,
    20,
    519],⟨areaIndex (3,4,7),true,(27241/200000)⟩⟩,
    .regular ⟨.polynomial 14,[61,
    502,
    522,
    20,
    520],⟨areaIndex (3,5,7),true,(1429/10000)⟩⟩,
    .support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    521] ⟨areaIndex (2,6,8),true,(27187/250000)⟩,
    .support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    543] ⟨areaIndex (1,2,3),true,(111117/1000000)⟩,
    .support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(173261/1000000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    511] ⟨areaIndex (3,4,6),true,(155097/1000000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    512] ⟨areaIndex (2,3,4),true,(153213/1000000)⟩]
def state61 : List Endpoint := [⟨areaIndex (2,3,4),true,(153213/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(155097/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(173261/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(111117/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(27187/250000)⟩,
    ⟨areaIndex (3,5,7),true,(1429/10000)⟩,
    ⟨areaIndex (3,4,7),true,(27241/200000)⟩,
    ⟨areaIndex (7,8,9),true,(134499/1000000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    510] ⟨areaIndex (3,5,6),true,(153941/1000000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    511] ⟨areaIndex (2,3,5),true,(80467/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[578,
    522,
    53,
    577,
    43,
    60,
    17],⟨areaIndex (3,6,9),true,(68691/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[579,
    523,
    54,
    578,
    41,
    521,
    26],⟨areaIndex (6,7,8),true,(164033/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[574,
    1,
    565,
    577,
    584,
    7,
    40],⟨areaIndex (1,2,6),true,(128303/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[575,
    2,
    566,
    578,
    582,
    22,
    36],⟨areaIndex (1,6,7),true,(135029/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[573,
    67,
    569,
    58,
    48,
    33,
    514],⟨areaIndex (3,6,8),true,(78231/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[565,
    527,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(143073/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (4,6,7),true,(143073/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(78231/500000)⟩,
    ⟨areaIndex (1,6,7),true,(135029/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128303/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(164033/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(68691/500000)⟩,
    ⟨areaIndex (2,3,5),true,(80467/500000)⟩,
    ⟨areaIndex (3,5,6),true,(153941/1000000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[566,
    528,
    17,
    3,
    39,
    65,
    52],⟨areaIndex (6,7,9),true,(144601/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[560,
    8,
    18,
    559,
    22,
    521,
    515],⟨areaIndex (4,6,9),true,(27327/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[553,
    511,
    40,
    23,
    13,
    10,
    537],⟨areaIndex (2,3,9),true,(115097/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[554,
    512,
    41,
    24,
    568,
    30,
    529],⟨areaIndex (2,7,9),true,(98823/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[551,
    36,
    549,
    21,
    15,
    10,
    539],⟨areaIndex (2,3,6),true,(4233/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[552,
    509,
    43,
    62,
    47,
    523],⟨areaIndex (3,5,9),false,(78987/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[553,
    510,
    44,
    63,
    31,
    19,
    522],⟨areaIndex (3,7,9),true,(109051/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[548,
    6,
    551,
    9,
    561,
    26,
    521],⟨areaIndex (4,5,6),true,(46747/500000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (4,5,6),true,(46747/500000)⟩,
    ⟨areaIndex (3,7,9),true,(109051/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(78987/250000)⟩,
    ⟨areaIndex (2,3,6),true,(4233/40000)⟩,
    ⟨areaIndex (2,7,9),true,(98823/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(115097/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(27327/250000)⟩,
    ⟨areaIndex (6,7,9),true,(144601/1000000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    552,
    553,
    595,
    56,
    36],⟨areaIndex (0,4,6),true,(145539/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    553,
    554,
    595,
    56,
    67],⟨areaIndex (0,5,6),true,(80823/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[531,
    519,
    30,
    530,
    61,
    587,
    57],⟨areaIndex (0,5,9),true,(201991/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[532,
    520,
    31,
    531,
    53,
    565,
    559],⟨areaIndex (1,5,9),true,(64091/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[533,
    521,
    32,
    532,
    34,
    563],⟨areaIndex (1,8,9),false,(27361/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[534,
    522,
    33,
    533,
    19,
    545,
    49],⟨areaIndex (2,5,9),true,(31077/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[535,
    523,
    34,
    534,
    9,
    545,
    26],⟨areaIndex (2,6,9),true,(98101/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[536,
    524,
    35,
    535,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(151549/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (5,6,9),true,(151549/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(98101/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(31077/200000)⟩,
    ⟨areaIndex (1,8,9),false,(27361/50000)⟩,
    ⟨areaIndex (1,5,9),true,(64091/250000)⟩,
    ⟨areaIndex (0,5,9),true,(201991/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(80823/500000)⟩,
    ⟨areaIndex (0,4,6),true,(145539/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[537,
    525,
    36,
    536,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(39099/250000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    598,
    24],⟨areaIndex (0,3,5),true,(408587/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[599,
    588,
    19],⟨areaIndex (0,3,8),true,(171231/500000)⟩⟩,
    .regular ⟨.polynomial 23,[600,
    588,
    24],⟨areaIndex (0,3,9),true,(161691/500000)⟩⟩,
    .regular ⟨.polynomial 44,[587,
    48,
    529],⟨areaIndex (0,4,8),true,(170303/500000)⟩⟩,
    .regular ⟨.polynomial 24,[588,
    10,
    525],⟨areaIndex (0,5,8),true,(387991/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[593,
    592,
    26],⟨areaIndex (0,7,8),true,(350033/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[41,
    26,
    554],⟨areaIndex (1,2,4),true,(23261/62500)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (1,2,4),true,(23261/62500)⟩,
    ⟨areaIndex (0,7,8),true,(350033/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(387991/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(170303/500000)⟩,
    ⟨areaIndex (0,3,9),true,(161691/500000)⟩,
    ⟨areaIndex (0,3,8),true,(171231/500000)⟩,
    ⟨areaIndex (0,3,5),true,(408587/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(39099/250000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.polynomial 26,[27,
    568,
    9],⟨areaIndex (1,2,9),true,(79851/250000)⟩⟩,
    .regular ⟨.polynomial 27,[43,
    583,
    34],⟨areaIndex (1,3,4),true,(39897/100000)⟩⟩,
    .regular ⟨.polynomial 28,[43,
    584,
    33],⟨areaIndex (1,3,5),true,(204127/500000)⟩⟩,
    .regular ⟨.polynomial 29,[585,
    571,
    32],⟨areaIndex (1,3,9),true,(161691/500000)⟩⟩,
    .regular ⟨.polynomial 30,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(17159/40000)⟩⟩,
    .regular ⟨.polynomial 31,[31,
    573,
    28],⟨areaIndex (1,7,9),true,(37263/100000)⟩⟩,
    .regular ⟨.polynomial 32,[575,
    574,
    46],⟨areaIndex (1,8,9),true,(149873/500000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    560,
    540],⟨areaIndex (2,4,8),true,(312269/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (2,4,8),true,(312269/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(149873/500000)⟩,
    ⟨areaIndex (1,7,9),true,(37263/100000)⟩,
    ⟨areaIndex (1,4,7),true,(17159/40000)⟩,
    ⟨areaIndex (1,3,9),true,(161691/500000)⟩,
    ⟨areaIndex (1,3,5),true,(204127/500000)⟩,
    ⟨areaIndex (1,3,4),true,(39897/100000)⟩,
    ⟨areaIndex (1,2,9),true,(79851/250000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 34,[56,
    18,
    536],⟨areaIndex (2,5,8),true,(187327/500000)⟩⟩,
    .regular ⟨.polynomial 35,[53,
    553,
    542],⟨areaIndex (3,4,8),true,(303541/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[54,
    57,
    538],⟨areaIndex (3,5,8),true,(3979/12500)⟩⟩,
    .regular ⟨.polynomial 37,[544,
    33,
    51],⟨areaIndex (4,6,8),true,(158027/500000)⟩⟩,
    .regular ⟨.polynomial 38,[540,
    20,
    52],⟨areaIndex (5,6,8),true,(71659/200000)⟩⟩,
    .regular ⟨.polynomial 39,[541,
    20,
    52],⟨areaIndex (5,7,8),true,(76779/200000)⟩⟩,
    .regular ⟨.polynomial 0,[589,
    547,
    7],⟨areaIndex (1,4,9),false,(500171/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[586,
    543,
    8],⟨areaIndex (1,5,9),false,(151463/250000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (1,5,9),false,(151463/250000)⟩,
    ⟨areaIndex (1,4,9),false,(500171/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(76779/200000)⟩,
    ⟨areaIndex (5,6,8),true,(71659/200000)⟩,
    ⟨areaIndex (4,6,8),true,(158027/500000)⟩,
    ⟨areaIndex (3,5,8),true,(3979/12500)⟩,
    ⟨areaIndex (3,4,8),true,(303541/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(187327/500000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.polynomial 40,[20,
    554,
    29,
    560,
    34],⟨areaIndex (0,4,9),true,(38661/250000)⟩⟩,
    .regular ⟨.polynomial 2,[606,
    55,
    12,
    577,
    598],⟨areaIndex (2,4,7),true,(55189/500000)⟩⟩,
    .regular ⟨.polynomial 47,[53,
    594,
    18,
    64,
    603],⟨areaIndex (1,2,8),true,(148953/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[608,
    36,
    13,
    579,
    567],⟨areaIndex (1,3,7),true,(104567/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    548,
    13,
    11,
    591],⟨areaIndex (2,8,9),true,(12633/100000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    559,
    33,
    565,
    6],⟨areaIndex (3,5,9),true,(21559/200000)⟩⟩,
    .regular ⟨.polynomial 6,[598,
    562,
    56,
    12,
    557],⟨areaIndex (1,3,8),true,(75273/500000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    556,
    599,
    567,
    568],⟨areaIndex (1,4,9),true,(48731/250000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (1,4,9),true,(48731/250000)⟩,
    ⟨areaIndex (1,3,8),true,(75273/500000)⟩,
    ⟨areaIndex (3,5,9),true,(21559/200000)⟩,
    ⟨areaIndex (2,8,9),true,(12633/100000)⟩,
    ⟨areaIndex (1,3,7),true,(104567/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(148953/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(55189/500000)⟩,
    ⟨areaIndex (0,4,9),true,(38661/250000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.polynomial 8,[1,
    557,
    17,
    14,
    599],⟨areaIndex (3,8,9),true,(14697/125000)⟩⟩,
    .regular ⟨.polynomial 9,[603,
    559,
    20,
    563,
    10],⟨areaIndex (4,5,7),true,(48527/500000)⟩⟩,
    .regular ⟨.polynomial 10,[602,
    594,
    2,
    595,
    37],⟨areaIndex (1,4,6),true,(150877/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[599,
    595,
    39,
    596,
    38],⟨areaIndex (1,5,6),true,(80659/500000)⟩⟩,
    .regular ⟨.polynomial 11,[597,
    36,
    596,
    15,
    601],⟨areaIndex (6,8,9),true,(113767/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[23,
    557,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(8411/62500)⟩⟩,
    .regular ⟨.polynomial 13,[62,
    570,
    590,
    20,
    588],⟨areaIndex (3,4,7),true,(68121/500000)⟩⟩,
    .regular ⟨.polynomial 14,[61,
    571,
    591,
    20,
    589],⟨areaIndex (3,5,7),true,(71477/500000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,5,7),true,(71477/500000)⟩,
    ⟨areaIndex (3,4,7),true,(68121/500000)⟩,
    ⟨areaIndex (7,8,9),true,(8411/62500)⟩,
    ⟨areaIndex (6,8,9),true,(113767/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(80659/500000)⟩,
    ⟨areaIndex (1,4,6),true,(150877/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(48527/500000)⟩,
    ⟨areaIndex (3,8,9),true,(14697/125000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    590] ⟨areaIndex (2,6,8),true,(13597/125000)⟩,
    .support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    612] ⟨areaIndex (1,2,3),true,(55561/500000)⟩,
    .support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(173303/1000000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    580] ⟨areaIndex (3,4,6),true,(155117/1000000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    581] ⟨areaIndex (2,3,4),true,(153259/1000000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    579] ⟨areaIndex (3,5,6),true,(153969/1000000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    580] ⟨areaIndex (2,3,5),true,(160999/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[647,
    591,
    53,
    646,
    43,
    60,
    17],⟨areaIndex (3,6,9),true,(137403/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (3,6,9),true,(137403/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(160999/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(153969/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(153259/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(155117/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(173303/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(55561/500000)⟩,
    ⟨areaIndex (2,6,8),true,(13597/125000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[648,
    592,
    54,
    647,
    41,
    590,
    26],⟨areaIndex (6,7,8),true,(41017/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[643,
    1,
    634,
    646,
    653,
    7,
    40],⟨areaIndex (1,2,6),true,(64153/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[644,
    2,
    635,
    647,
    651,
    22,
    36],⟨areaIndex (1,6,7),true,(33761/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[642,
    67,
    638,
    58,
    48,
    33,
    583],⟨areaIndex (3,6,8),true,(19561/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[634,
    596,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(143103/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[635,
    597,
    17,
    3,
    39,
    65,
    52],⟨areaIndex (6,7,9),true,(144639/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[629,
    8,
    18,
    628,
    22,
    590,
    584],⟨areaIndex (4,6,9),true,(109313/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[622,
    580,
    40,
    23,
    13,
    10,
    606],⟨areaIndex (2,3,9),true,(23023/200000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (2,3,9),true,(23023/200000)⟩,
    ⟨areaIndex (4,6,9),true,(109313/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(144639/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(143103/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(19561/125000)⟩,
    ⟨areaIndex (1,6,7),true,(33761/250000)⟩,
    ⟨areaIndex (1,2,6),true,(64153/500000)⟩,
    ⟨areaIndex (6,7,8),true,(41017/250000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[623,
    581,
    41,
    24,
    637,
    30,
    598],⟨areaIndex (2,7,9),true,(98833/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[620,
    36,
    618,
    21,
    15,
    10,
    608],⟨areaIndex (2,3,6),true,(52917/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[621,
    578,
    43,
    62,
    47,
    592],⟨areaIndex (3,5,9),false,(315923/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[622,
    579,
    44,
    63,
    31,
    19,
    591],⟨areaIndex (3,7,9),true,(109071/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[617,
    6,
    620,
    9,
    630,
    26,
    590],⟨areaIndex (4,5,6),true,(11687/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    621,
    622,
    664,
    56,
    36],⟨areaIndex (0,4,6),true,(145557/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    622,
    623,
    664,
    56,
    67],⟨areaIndex (0,5,6),true,(20207/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[600,
    588,
    30,
    599,
    61,
    656,
    57],⟨areaIndex (0,5,9),true,(202007/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,5,9),true,(202007/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(20207/125000)⟩,
    ⟨areaIndex (0,4,6),true,(145557/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(11687/125000)⟩,
    ⟨areaIndex (3,7,9),true,(109071/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(315923/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(52917/500000)⟩,
    ⟨areaIndex (2,7,9),true,(98833/1000000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[601,
    589,
    31,
    600,
    53,
    634,
    628],⟨areaIndex (1,5,9),true,(128187/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[602,
    590,
    32,
    601,
    34,
    632],⟨areaIndex (1,8,9),false,(547213/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[603,
    591,
    33,
    602,
    19,
    614,
    49],⟨areaIndex (2,5,9),true,(4857/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[604,
    592,
    34,
    603,
    9,
    614,
    26],⟨areaIndex (2,6,9),true,(98107/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[605,
    593,
    35,
    604,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(151567/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[606,
    594,
    36,
    605,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(78229/500000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    667,
    24],⟨areaIndex (0,3,5),true,(3269/8000)⟩⟩,
    .regular ⟨.polynomial 22,[668,
    657,
    19],⟨areaIndex (0,3,8),true,(42811/125000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,3,8),true,(42811/125000)⟩,
    ⟨areaIndex (0,3,5),true,(3269/8000)⟩,
    ⟨areaIndex (5,7,9),true,(78229/500000)⟩,
    ⟨areaIndex (5,6,9),true,(151567/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(98107/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(4857/31250)⟩,
    ⟨areaIndex (1,8,9),false,(547213/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(128187/500000)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.polynomial 23,[669,
    657,
    24],⟨areaIndex (0,3,9),true,(323403/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[656,
    48,
    598],⟨areaIndex (0,4,8),true,(85161/250000)⟩⟩,
    .regular ⟨.polynomial 24,[657,
    10,
    594],⟨areaIndex (0,5,8),true,(388007/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[662,
    661,
    26],⟨areaIndex (0,7,8),true,(87517/250000)⟩⟩,
    .regular ⟨.polynomial 46,[41,
    26,
    623],⟨areaIndex (1,2,4),true,(372183/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[27,
    637,
    9],⟨areaIndex (1,2,9),true,(319413/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[43,
    652,
    34],⟨areaIndex (1,3,4),true,(199497/500000)⟩⟩,
    .regular ⟨.polynomial 28,[43,
    653,
    33],⟨areaIndex (1,3,5),true,(408287/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (1,3,5),true,(408287/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(199497/500000)⟩,
    ⟨areaIndex (1,2,9),true,(319413/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(372183/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(87517/250000)⟩,
    ⟨areaIndex (0,5,8),true,(388007/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(85161/250000)⟩,
    ⟨areaIndex (0,3,9),true,(323403/1000000)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step := [.regular ⟨.polynomial 29,[654,
    640,
    32],⟨areaIndex (1,3,9),true,(323403/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(13407/31250)⟩⟩,
    .regular ⟨.polynomial 31,[31,
    642,
    28],⟨areaIndex (1,7,9),true,(372683/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[644,
    643,
    46],⟨areaIndex (1,8,9),true,(299767/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    629,
    609],⟨areaIndex (2,4,8),true,(31233/100000)⟩⟩,
    .regular ⟨.polynomial 34,[56,
    18,
    605],⟨areaIndex (2,5,8),true,(187377/500000)⟩⟩,
    .regular ⟨.polynomial 35,[53,
    622,
    611],⟨areaIndex (3,4,8),true,(37947/125000)⟩⟩,
    .regular ⟨.polynomial 36,[54,
    57,
    607],⟨areaIndex (3,5,8),true,(318371/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (3,5,8),true,(318371/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(37947/125000)⟩,
    ⟨areaIndex (2,5,8),true,(187377/500000)⟩,
    ⟨areaIndex (2,4,8),true,(31233/100000)⟩,
    ⟨areaIndex (1,8,9),true,(299767/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(372683/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(13407/31250)⟩,
    ⟨areaIndex (1,3,9),true,(323403/1000000)⟩] ++ state74
theorem checked75 : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step := [.regular ⟨.polynomial 37,[613,
    33,
    51],⟨areaIndex (4,6,8),true,(3951/12500)⟩⟩,
    .regular ⟨.polynomial 38,[609,
    20,
    52],⟨areaIndex (5,6,8),true,(179167/500000)⟩⟩,
    .regular ⟨.polynomial 39,[610,
    20,
    52],⟨areaIndex (5,7,8),true,(192017/500000)⟩⟩,
    .regular ⟨.polynomial 0,[658,
    616,
    7],⟨areaIndex (1,4,9),false,(10003/20000)⟩⟩,
    .regular ⟨.polynomial 1,[655,
    612,
    8],⟨areaIndex (1,5,9),false,(605831/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[20,
    623,
    29,
    629,
    34],⟨areaIndex (0,4,9),true,(154667/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[675,
    55,
    12,
    646,
    667],⟨areaIndex (2,4,7),true,(55197/500000)⟩⟩,
    .regular ⟨.polynomial 47,[53,
    663,
    18,
    64,
    672],⟨areaIndex (1,2,8),true,(74487/500000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (1,2,8),true,(74487/500000)⟩,
    ⟨areaIndex (2,4,7),true,(55197/500000)⟩,
    ⟨areaIndex (0,4,9),true,(154667/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(605831/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(10003/20000)⟩,
    ⟨areaIndex (5,7,8),true,(192017/500000)⟩,
    ⟨areaIndex (5,6,8),true,(179167/500000)⟩,
    ⟨areaIndex (4,6,8),true,(3951/12500)⟩] ++ state75
theorem checked76 : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step := [.regular ⟨.polynomial 3,[677,
    36,
    13,
    648,
    636],⟨areaIndex (1,3,7),true,(104583/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    617,
    13,
    11,
    660],⟨areaIndex (2,8,9),true,(12637/100000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    628,
    33,
    634,
    6],⟨areaIndex (3,5,9),true,(53903/500000)⟩⟩,
    .regular ⟨.polynomial 6,[667,
    631,
    56,
    12,
    626],⟨areaIndex (1,3,8),true,(15057/100000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    625,
    668,
    636,
    637],⟨areaIndex (1,4,9),true,(12183/62500)⟩⟩,
    .regular ⟨.polynomial 8,[1,
    626,
    17,
    14,
    668],⟨areaIndex (3,8,9),true,(117597/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[672,
    628,
    20,
    632,
    10],⟨areaIndex (4,5,7),true,(97067/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[671,
    663,
    2,
    664,
    37],⟨areaIndex (1,4,6),true,(150879/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (1,4,6),true,(150879/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(97067/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(117597/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(12183/62500)⟩,
    ⟨areaIndex (1,3,8),true,(15057/100000)⟩,
    ⟨areaIndex (3,5,9),true,(53903/500000)⟩,
    ⟨areaIndex (2,8,9),true,(12637/100000)⟩,
    ⟨areaIndex (1,3,7),true,(104583/1000000)⟩] ++ state76
theorem checked77 : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step := [.regular ⟨.polynomial 42,[668,
    664,
    39,
    665,
    38],⟨areaIndex (1,5,6),true,(80661/500000)⟩⟩,
    .regular ⟨.polynomial 11,[666,
    36,
    665,
    15,
    670],⟨areaIndex (6,8,9),true,(5689/50000)⟩⟩,
    .regular ⟨.polynomial 12,[23,
    626,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(1077/8000)⟩⟩,
    .regular ⟨.polynomial 13,[62,
    639,
    659,
    20,
    657],⟨areaIndex (3,4,7),true,(136267/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[61,
    640,
    660,
    20,
    658],⟨areaIndex (3,5,7),true,(35747/250000)⟩⟩,
    .support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    659] ⟨areaIndex (2,6,8),true,(54397/500000)⟩,
    .support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    681] ⟨areaIndex (1,2,3),true,(55563/500000)⟩,
    .support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(173331/1000000)⟩]
def state78 : List Endpoint := [⟨areaIndex (1,7,8),true,(173331/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(55563/500000)⟩,
    ⟨areaIndex (2,6,8),true,(54397/500000)⟩,
    ⟨areaIndex (3,5,7),true,(35747/250000)⟩,
    ⟨areaIndex (3,4,7),true,(136267/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(1077/8000)⟩,
    ⟨areaIndex (6,8,9),true,(5689/50000)⟩,
    ⟨areaIndex (1,5,6),true,(80661/500000)⟩] ++ state77
theorem checked78 : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step := [.support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    649] ⟨areaIndex (3,4,6),true,(15513/100000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    650] ⟨areaIndex (2,3,4),true,(153289/1000000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    648] ⟨areaIndex (3,5,6),true,(76993/500000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    649] ⟨areaIndex (2,3,5),true,(80521/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[716,
    660,
    53,
    715,
    43,
    60,
    17],⟨areaIndex (3,6,9),true,(137417/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[717,
    661,
    54,
    716,
    41,
    659,
    26],⟨areaIndex (6,7,8),true,(164091/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[712,
    1,
    703,
    715,
    722,
    7,
    40],⟨areaIndex (1,2,6),true,(32077/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[713,
    2,
    704,
    716,
    720,
    22,
    36],⟨areaIndex (1,6,7),true,(67527/500000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (1,6,7),true,(67527/500000)⟩,
    ⟨areaIndex (1,2,6),true,(32077/250000)⟩,
    ⟨areaIndex (6,7,8),true,(164091/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(137417/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(80521/500000)⟩,
    ⟨areaIndex (3,5,6),true,(76993/500000)⟩,
    ⟨areaIndex (2,3,4),true,(153289/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(15513/100000)⟩] ++ state78
theorem checked79 : replayFast facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[711,
    67,
    707,
    58,
    48,
    33,
    652],⟨areaIndex (3,6,8),true,(31301/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[703,
    665,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(143121/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[704,
    666,
    17,
    3,
    39,
    65,
    52],⟨areaIndex (6,7,9),true,(18083/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[698,
    8,
    18,
    697,
    22,
    659,
    653],⟨areaIndex (4,6,9),true,(21863/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[691,
    649,
    40,
    23,
    13,
    10,
    675],⟨areaIndex (2,3,9),true,(115127/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[692,
    650,
    41,
    24,
    706,
    30,
    667],⟨areaIndex (2,7,9),true,(98839/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[689,
    36,
    687,
    21,
    15,
    10,
    677],⟨areaIndex (2,3,6),true,(105841/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[690,
    647,
    43,
    62,
    47,
    661],⟨areaIndex (3,5,9),false,(315907/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (3,5,9),false,(315907/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(105841/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(98839/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(115127/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(21863/200000)⟩,
    ⟨areaIndex (6,7,9),true,(18083/125000)⟩,
    ⟨areaIndex (4,6,7),true,(143121/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(31301/200000)⟩] ++ state79
theorem checked80 : replayFast facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[691,
    648,
    44,
    63,
    31,
    19,
    660],⟨areaIndex (3,7,9),true,(27271/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[686,
    6,
    689,
    9,
    699,
    26,
    659],⟨areaIndex (4,5,6),true,(46749/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    690,
    691,
    733,
    56,
    36],⟨areaIndex (0,4,6),true,(4549/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    691,
    692,
    733,
    56,
    67],⟨areaIndex (0,5,6),true,(161663/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[669,
    657,
    30,
    668,
    61,
    725,
    57],⟨areaIndex (0,5,9),true,(6313/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[670,
    658,
    31,
    669,
    53,
    703,
    697],⟨areaIndex (1,5,9),true,(12819/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[671,
    659,
    32,
    670,
    34,
    701],⟨areaIndex (1,8,9),false,(547209/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[672,
    660,
    33,
    671,
    19,
    683,
    49],⟨areaIndex (2,5,9),true,(155449/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (2,5,9),true,(155449/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(547209/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(12819/50000)⟩,
    ⟨areaIndex (0,5,9),true,(6313/31250)⟩,
    ⟨areaIndex (0,5,6),true,(161663/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(4549/31250)⟩,
    ⟨areaIndex (4,5,6),true,(46749/500000)⟩,
    ⟨areaIndex (3,7,9),true,(27271/250000)⟩] ++ state80
theorem checked81 : replayFast facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[673,
    661,
    34,
    672,
    9,
    683,
    26],⟨areaIndex (2,6,9),true,(1533/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[674,
    662,
    35,
    673,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(75789/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[675,
    663,
    36,
    674,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(156497/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    736,
    24],⟨areaIndex (0,3,5),true,(408649/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[737,
    726,
    19],⟨areaIndex (0,3,8),true,(68501/200000)⟩⟩,
    .regular ⟨.polynomial 23,[738,
    726,
    24],⟨areaIndex (0,3,9),true,(323417/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[725,
    48,
    667],⟨areaIndex (0,4,8),true,(340667/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[726,
    10,
    663],⟨areaIndex (0,5,8),true,(24251/62500)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (0,5,8),true,(24251/62500)⟩,
    ⟨areaIndex (0,4,8),true,(340667/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(323417/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(68501/200000)⟩,
    ⟨areaIndex (0,3,5),true,(408649/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(156497/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(75789/500000)⟩,
    ⟨areaIndex (2,6,9),true,(1533/15625)⟩] ++ state81
theorem checked82 : replayFast facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step := [.regular ⟨.polynomial 25,[731,
    730,
    26],⟨areaIndex (0,7,8),true,(350091/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[41,
    26,
    692],⟨areaIndex (1,2,4),true,(372187/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[27,
    706,
    9],⟨areaIndex (1,2,9),true,(15971/50000)⟩⟩,
    .regular ⟨.polynomial 27,[43,
    721,
    34],⟨areaIndex (1,3,4),true,(399009/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[43,
    722,
    33],⟨areaIndex (1,3,5),true,(102077/250000)⟩⟩,
    .regular ⟨.polynomial 29,[723,
    709,
    32],⟨areaIndex (1,3,9),true,(323417/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(214527/500000)⟩⟩,
    .regular ⟨.polynomial 31,[31,
    711,
    28],⟨areaIndex (1,7,9),true,(186359/500000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (1,7,9),true,(186359/500000)⟩,
    ⟨areaIndex (1,4,7),true,(214527/500000)⟩,
    ⟨areaIndex (1,3,9),true,(323417/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(102077/250000)⟩,
    ⟨areaIndex (1,3,4),true,(399009/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(15971/50000)⟩,
    ⟨areaIndex (1,2,4),true,(372187/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(350091/1000000)⟩] ++ state82
theorem checked83 : replayFast facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step := [.regular ⟨.polynomial 32,[713,
    712,
    46],⟨areaIndex (1,8,9),true,(14989/50000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    698,
    678],⟨areaIndex (2,4,8),true,(31237/100000)⟩⟩,
    .regular ⟨.polynomial 34,[56,
    18,
    674],⟨areaIndex (2,5,8),true,(374819/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[53,
    691,
    680],⟨areaIndex (3,4,8),true,(303597/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[54,
    57,
    676],⟨areaIndex (3,5,8),true,(318403/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[682,
    33,
    51],⟨areaIndex (4,6,8),true,(63219/200000)⟩⟩,
    .regular ⟨.polynomial 38,[678,
    20,
    52],⟨areaIndex (5,6,8),true,(179179/500000)⟩⟩,
    .regular ⟨.polynomial 39,[679,
    20,
    52],⟨areaIndex (5,7,8),true,(192061/500000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (5,7,8),true,(192061/500000)⟩,
    ⟨areaIndex (5,6,8),true,(179179/500000)⟩,
    ⟨areaIndex (4,6,8),true,(63219/200000)⟩,
    ⟨areaIndex (3,5,8),true,(318403/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(303597/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(374819/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(31237/100000)⟩,
    ⟨areaIndex (1,8,9),true,(14989/50000)⟩] ++ state83
theorem checked84 : replayFast facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step := [.regular ⟨.polynomial 0,[727,
    685,
    7],⟨areaIndex (1,4,9),false,(500137/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[724,
    681,
    8],⟨areaIndex (1,5,9),false,(302909/500000)⟩⟩,
    .regular ⟨.polynomial 40,[20,
    692,
    29,
    698,
    34],⟨areaIndex (0,4,9),true,(77341/500000)⟩⟩,
    .regular ⟨.polynomial 2,[744,
    55,
    12,
    715,
    736],⟨areaIndex (2,4,7),true,(22081/200000)⟩⟩,
    .regular ⟨.polynomial 47,[53,
    732,
    18,
    64,
    741],⟨areaIndex (1,2,8),true,(148987/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[746,
    36,
    13,
    717,
    705],⟨areaIndex (1,3,7),true,(104593/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    686,
    13,
    11,
    729],⟨areaIndex (2,8,9),true,(31599/250000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    697,
    33,
    703,
    6],⟨areaIndex (3,5,9),true,(26953/250000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (3,5,9),true,(26953/250000)⟩,
    ⟨areaIndex (2,8,9),true,(31599/250000)⟩,
    ⟨areaIndex (1,3,7),true,(104593/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(148987/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(22081/200000)⟩,
    ⟨areaIndex (0,4,9),true,(77341/500000)⟩,
    ⟨areaIndex (1,5,9),false,(302909/500000)⟩,
    ⟨areaIndex (1,4,9),false,(500137/1000000)⟩] ++ state84
theorem checked85 : replayFast facts clauses state84 steps85 = some state85 := by decide +kernel

def steps86 : List Step := [.regular ⟨.polynomial 6,[736,
    700,
    56,
    12,
    695],⟨areaIndex (1,3,8),true,(75293/500000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    694,
    737,
    705,
    706],⟨areaIndex (1,4,9),true,(194931/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[1,
    695,
    17,
    14,
    737],⟨areaIndex (3,8,9),true,(11761/100000)⟩⟩,
    .regular ⟨.polynomial 9,[741,
    697,
    20,
    701,
    10],⟨areaIndex (4,5,7),true,(3883/40000)⟩⟩,
    .regular ⟨.polynomial 10,[740,
    732,
    2,
    733,
    37],⟨areaIndex (1,4,6),true,(150881/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[737,
    733,
    39,
    734,
    38],⟨areaIndex (1,5,6),true,(40331/250000)⟩⟩,
    .regular ⟨.polynomial 11,[735,
    36,
    734,
    15,
    739],⟨areaIndex (6,8,9),true,(28447/250000)⟩⟩,
    .regular ⟨.polynomial 12,[23,
    695,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(2104/15625)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (7,8,9),true,(2104/15625)⟩,
    ⟨areaIndex (6,8,9),true,(28447/250000)⟩,
    ⟨areaIndex (1,5,6),true,(40331/250000)⟩,
    ⟨areaIndex (1,4,6),true,(150881/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(3883/40000)⟩,
    ⟨areaIndex (3,8,9),true,(11761/100000)⟩,
    ⟨areaIndex (1,4,9),true,(194931/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(75293/500000)⟩] ++ state85
theorem checked86 : replayFast facts clauses state85 steps86 = some state86 := by decide +kernel

def steps87 : List Step := [.regular ⟨.polynomial 13,[62,
    708,
    728,
    20,
    726],⟨areaIndex (3,4,7),true,(68141/500000)⟩⟩,
    .regular ⟨.polynomial 14,[61,
    709,
    729,
    20,
    727],⟨areaIndex (3,5,7),true,(143011/1000000)⟩⟩,
    .support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    728] ⟨areaIndex (2,6,8),true,(54403/500000)⟩,
    .support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    750] ⟨areaIndex (1,2,3),true,(13891/125000)⟩,
    .support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(43337/250000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    718] ⟨areaIndex (3,4,6),true,(155137/1000000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    719] ⟨areaIndex (2,3,4),true,(153309/1000000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    717] ⟨areaIndex (3,5,6),true,(38499/250000)⟩]
def state87 : List Endpoint := [⟨areaIndex (3,5,6),true,(38499/250000)⟩,
    ⟨areaIndex (2,3,4),true,(153309/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(155137/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(43337/250000)⟩,
    ⟨areaIndex (1,2,3),true,(13891/125000)⟩,
    ⟨areaIndex (2,6,8),true,(54403/500000)⟩,
    ⟨areaIndex (3,5,7),true,(143011/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(68141/500000)⟩] ++ state86
theorem checked87 : replayFast facts clauses state86 steps87 = some state87 := by decide +kernel

def steps88 : List Step := [.support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    718] ⟨areaIndex (2,3,5),true,(16107/100000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[785,
    729,
    53,
    784,
    43,
    60,
    17],⟨areaIndex (3,6,9),true,(68713/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[786,
    730,
    54,
    785,
    41,
    728,
    26],⟨areaIndex (6,7,8),true,(32821/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[781,
    1,
    772,
    784,
    791,
    7,
    40],⟨areaIndex (1,2,6),true,(128309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[782,
    2,
    773,
    785,
    789,
    22,
    36],⟨areaIndex (1,6,7),true,(135061/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[780,
    67,
    776,
    58,
    48,
    33,
    721],⟨areaIndex (3,6,8),true,(31303/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[772,
    734,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(143133/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[773,
    735,
    17,
    3,
    39,
    65,
    52],⟨areaIndex (6,7,9),true,(3617/25000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (6,7,9),true,(3617/25000)⟩,
    ⟨areaIndex (4,6,7),true,(143133/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(31303/200000)⟩,
    ⟨areaIndex (1,6,7),true,(135061/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128309/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(32821/200000)⟩,
    ⟨areaIndex (3,6,9),true,(68713/500000)⟩,
    ⟨areaIndex (2,3,5),true,(16107/100000)⟩] ++ state87
theorem checked88 : replayFast facts clauses state87 steps88 = some state88 := by decide +kernel

def steps89 : List Step := [.regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[767,
    8,
    18,
    766,
    22,
    728,
    722],⟨areaIndex (4,6,9),true,(109317/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[760,
    718,
    40,
    23,
    13,
    10,
    744],⟨areaIndex (2,3,9),true,(23027/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[761,
    719,
    41,
    24,
    775,
    30,
    736],⟨areaIndex (2,7,9),true,(98843/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[758,
    36,
    756,
    21,
    15,
    10,
    746],⟨areaIndex (2,3,6),true,(26461/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[759,
    716,
    43,
    62,
    47,
    730],⟨areaIndex (3,5,9),false,(157949/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[760,
    717,
    44,
    63,
    31,
    19,
    729],⟨areaIndex (3,7,9),true,(109093/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[755,
    6,
    758,
    9,
    768,
    26,
    728],⟨areaIndex (4,5,6),true,(93499/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    759,
    760,
    802,
    56,
    36],⟨areaIndex (0,4,6),true,(72787/500000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (0,4,6),true,(72787/500000)⟩,
    ⟨areaIndex (4,5,6),true,(93499/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(109093/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(157949/500000)⟩,
    ⟨areaIndex (2,3,6),true,(26461/250000)⟩,
    ⟨areaIndex (2,7,9),true,(98843/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(23027/200000)⟩,
    ⟨areaIndex (4,6,9),true,(109317/1000000)⟩] ++ state88
theorem checked89 : replayFast facts clauses state88 steps89 = some state89 := by decide +kernel

def steps90 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    760,
    761,
    802,
    56,
    67],⟨areaIndex (0,5,6),true,(80833/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[738,
    726,
    30,
    737,
    61,
    794,
    57],⟨areaIndex (0,5,9),true,(101011/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[739,
    727,
    31,
    738,
    53,
    772,
    766],⟨areaIndex (1,5,9),true,(4006/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[740,
    728,
    32,
    739,
    34,
    770],⟨areaIndex (1,8,9),false,(273603/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[741,
    729,
    33,
    740,
    19,
    752,
    49],⟨areaIndex (2,5,9),true,(77733/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[742,
    730,
    34,
    741,
    9,
    752,
    26],⟨areaIndex (2,6,9),true,(49057/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[743,
    731,
    35,
    742,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(30317/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[744,
    732,
    36,
    743,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(78261/500000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (5,7,9),true,(78261/500000)⟩,
    ⟨areaIndex (5,6,9),true,(30317/200000)⟩,
    ⟨areaIndex (2,6,9),true,(49057/500000)⟩,
    ⟨areaIndex (2,5,9),true,(77733/500000)⟩,
    ⟨areaIndex (1,8,9),false,(273603/500000)⟩,
    ⟨areaIndex (1,5,9),true,(4006/15625)⟩,
    ⟨areaIndex (0,5,9),true,(101011/500000)⟩,
    ⟨areaIndex (0,5,6),true,(80833/500000)⟩] ++ state89
theorem checked90 : replayFast facts clauses state89 steps90 = some state90 := by decide +kernel

def steps91 : List Step := [.regular ⟨.polynomial 21,[7,
    805,
    24],⟨areaIndex (0,3,5),true,(204331/500000)⟩⟩,
    .regular ⟨.polynomial 22,[806,
    795,
    19],⟨areaIndex (0,3,8),true,(68503/200000)⟩⟩,
    .regular ⟨.polynomial 23,[807,
    795,
    24],⟨areaIndex (0,3,9),true,(161713/500000)⟩⟩,
    .regular ⟨.polynomial 44,[794,
    48,
    736],⟨areaIndex (0,4,8),true,(170341/500000)⟩⟩,
    .regular ⟨.polynomial 24,[795,
    10,
    732],⟨areaIndex (0,5,8),true,(194011/500000)⟩⟩,
    .regular ⟨.polynomial 25,[800,
    799,
    26],⟨areaIndex (0,7,8),true,(70021/200000)⟩⟩,
    .regular ⟨.polynomial 46,[41,
    26,
    761],⟨areaIndex (1,2,4),true,(37219/100000)⟩⟩,
    .regular ⟨.polynomial 26,[27,
    775,
    9],⟨areaIndex (1,2,9),true,(319423/1000000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (1,2,9),true,(319423/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(37219/100000)⟩,
    ⟨areaIndex (0,7,8),true,(70021/200000)⟩,
    ⟨areaIndex (0,5,8),true,(194011/500000)⟩,
    ⟨areaIndex (0,4,8),true,(170341/500000)⟩,
    ⟨areaIndex (0,3,9),true,(161713/500000)⟩,
    ⟨areaIndex (0,3,8),true,(68503/200000)⟩,
    ⟨areaIndex (0,3,5),true,(204331/500000)⟩] ++ state90
theorem checked91 : replayFast facts clauses state90 steps91 = some state91 := by decide +kernel

def steps92 : List Step := [.regular ⟨.polynomial 27,[43,
    790,
    34],⟨areaIndex (1,3,4),true,(199509/500000)⟩⟩,
    .regular ⟨.polynomial 28,[43,
    791,
    33],⟨areaIndex (1,3,5),true,(1276/3125)⟩⟩,
    .regular ⟨.polynomial 29,[792,
    778,
    32],⟨areaIndex (1,3,9),true,(161713/500000)⟩⟩,
    .regular ⟨.polynomial 30,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(17163/40000)⟩⟩,
    .regular ⟨.polynomial 31,[31,
    780,
    28],⟨areaIndex (1,7,9),true,(372741/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[782,
    781,
    46],⟨areaIndex (1,8,9),true,(74947/250000)⟩⟩,
    .regular ⟨.polynomial 33,[55,
    767,
    747],⟨areaIndex (2,4,8),true,(78099/250000)⟩⟩,
    .regular ⟨.polynomial 34,[56,
    18,
    743],⟨areaIndex (2,5,8),true,(187431/500000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (2,5,8),true,(187431/500000)⟩,
    ⟨areaIndex (2,4,8),true,(78099/250000)⟩,
    ⟨areaIndex (1,8,9),true,(74947/250000)⟩,
    ⟨areaIndex (1,7,9),true,(372741/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(17163/40000)⟩,
    ⟨areaIndex (1,3,9),true,(161713/500000)⟩,
    ⟨areaIndex (1,3,5),true,(1276/3125)⟩,
    ⟨areaIndex (1,3,4),true,(199509/500000)⟩] ++ state91
theorem checked92 : replayFast facts clauses state91 steps92 = some state92 := by decide +kernel

def steps93 : List Step := [.regular ⟨.polynomial 35,[53,
    760,
    749],⟨areaIndex (3,4,8),true,(30361/100000)⟩⟩,
    .regular ⟨.polynomial 36,[54,
    57,
    745],⟨areaIndex (3,5,8),true,(159211/500000)⟩⟩,
    .regular ⟨.polynomial 37,[751,
    33,
    51],⟨areaIndex (4,6,8),true,(63221/200000)⟩⟩,
    .regular ⟨.polynomial 38,[747,
    20,
    52],⟨areaIndex (5,6,8),true,(358373/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[748,
    20,
    52],⟨areaIndex (5,7,8),true,(192089/500000)⟩⟩,
    .regular ⟨.polynomial 0,[796,
    754,
    7],⟨areaIndex (1,4,9),false,(500129/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[793,
    750,
    8],⟨areaIndex (1,5,9),false,(60581/100000)⟩⟩,
    .regular ⟨.polynomial 40,[20,
    761,
    29,
    767,
    34],⟨areaIndex (0,4,9),true,(154691/1000000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (0,4,9),true,(154691/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(60581/100000)⟩,
    ⟨areaIndex (1,4,9),false,(500129/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(192089/500000)⟩,
    ⟨areaIndex (5,6,8),true,(358373/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(63221/200000)⟩,
    ⟨areaIndex (3,5,8),true,(159211/500000)⟩,
    ⟨areaIndex (3,4,8),true,(30361/100000)⟩] ++ state92
theorem checked93 : replayFast facts clauses state92 steps93 = some state93 := by decide +kernel

def steps94 : List Step := [.regular ⟨.polynomial 2,[813,
    55,
    12,
    784,
    805],⟨areaIndex (2,4,7),true,(27603/250000)⟩⟩,
    .regular ⟨.polynomial 47,[53,
    801,
    18,
    64,
    810],⟨areaIndex (1,2,8),true,(37249/250000)⟩⟩,
    .regular ⟨.polynomial 3,[815,
    36,
    13,
    786,
    774],⟨areaIndex (1,3,7),true,(523/5000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    755,
    13,
    11,
    798],⟨areaIndex (2,8,9),true,(126413/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    766,
    33,
    772,
    6],⟨areaIndex (3,5,9),true,(13477/125000)⟩⟩,
    .regular ⟨.polynomial 6,[805,
    769,
    56,
    12,
    764],⟨areaIndex (1,3,8),true,(30119/200000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    763,
    806,
    774,
    775],⟨areaIndex (1,4,9),true,(48733/250000)⟩⟩,
    .regular ⟨.polynomial 8,[1,
    764,
    17,
    14,
    806],⟨areaIndex (3,8,9),true,(58809/500000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (3,8,9),true,(58809/500000)⟩,
    ⟨areaIndex (1,4,9),true,(48733/250000)⟩,
    ⟨areaIndex (1,3,8),true,(30119/200000)⟩,
    ⟨areaIndex (3,5,9),true,(13477/125000)⟩,
    ⟨areaIndex (2,8,9),true,(126413/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(523/5000)⟩,
    ⟨areaIndex (1,2,8),true,(37249/250000)⟩,
    ⟨areaIndex (2,4,7),true,(27603/250000)⟩] ++ state93
theorem checked94 : replayFast facts clauses state93 steps94 = some state94 := by decide +kernel

def steps95 : List Step := [.regular ⟨.polynomial 9,[810,
    766,
    20,
    770,
    10],⟨areaIndex (4,5,7),true,(2427/25000)⟩⟩,
    .regular ⟨.polynomial 10,[809,
    801,
    2,
    802,
    37],⟨areaIndex (1,4,6),true,(75441/500000)⟩⟩,
    .regular ⟨.polynomial 42,[806,
    802,
    39,
    803,
    38],⟨areaIndex (1,5,6),true,(80663/500000)⟩⟩,
    .regular ⟨.polynomial 11,[804,
    36,
    803,
    15,
    808],⟨areaIndex (6,8,9),true,(113793/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[23,
    764,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(33669/250000)⟩⟩,
    .regular ⟨.polynomial 13,[62,
    777,
    797,
    20,
    795],⟨areaIndex (3,4,7),true,(34073/250000)⟩⟩,
    .regular ⟨.polynomial 14,[61,
    778,
    798,
    20,
    796],⟨areaIndex (3,5,7),true,(5721/40000)⟩⟩,
    .support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    797] ⟨areaIndex (2,6,8),true,(108813/1000000)⟩]
def state95 : List Endpoint := [⟨areaIndex (2,6,8),true,(108813/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(5721/40000)⟩,
    ⟨areaIndex (3,4,7),true,(34073/250000)⟩,
    ⟨areaIndex (7,8,9),true,(33669/250000)⟩,
    ⟨areaIndex (6,8,9),true,(113793/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(80663/500000)⟩,
    ⟨areaIndex (1,4,6),true,(75441/500000)⟩,
    ⟨areaIndex (4,5,7),true,(2427/25000)⟩] ++ state94
theorem checked95 : replayFast facts clauses state94 steps95 = some state95 := by decide +kernel

def steps96 : List Step := [.support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    819] ⟨areaIndex (1,2,3),true,(111129/1000000)⟩,
    .support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(2167/12500)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    787] ⟨areaIndex (3,4,6),true,(77571/500000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    788] ⟨areaIndex (2,3,4),true,(76661/500000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    786] ⟨areaIndex (3,5,6),true,(154003/1000000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    787] ⟨areaIndex (2,3,5),true,(2517/15625)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[854,
    798,
    53,
    853,
    43,
    60,
    17],⟨areaIndex (3,6,9),true,(137431/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[855,
    799,
    54,
    854,
    41,
    797,
    26],⟨areaIndex (6,7,8),true,(82057/500000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (6,7,8),true,(82057/500000)⟩,
    ⟨areaIndex (3,6,9),true,(137431/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(2517/15625)⟩,
    ⟨areaIndex (3,5,6),true,(154003/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(76661/500000)⟩,
    ⟨areaIndex (3,4,6),true,(77571/500000)⟩,
    ⟨areaIndex (1,7,8),true,(2167/12500)⟩,
    ⟨areaIndex (1,2,3),true,(111129/1000000)⟩] ++ state95
theorem checked96 : replayFast facts clauses state95 steps96 = some state96 := by decide +kernel

def steps97 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[850,
    1,
    841,
    853,
    857,
    21,
    35],⟨areaIndex (1,6,7),true,(27013/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[848,
    66,
    844,
    57,
    47,
    32,
    789],⟨areaIndex (3,6,8),true,(78261/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[840,
    802,
    15,
    70,
    38,
    25,
    17],⟨areaIndex (4,6,7),true,(7157/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[841,
    803,
    16,
    71,
    38,
    64,
    51],⟨areaIndex (6,7,9),true,(14469/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[827,
    785,
    38,
    21,
    11,
    8,
    811],⟨areaIndex (2,3,9),true,(5757/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[828,
    786,
    39,
    22,
    842,
    28,
    803],⟨areaIndex (2,7,9),true,(19769/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[825,
    34,
    823,
    19,
    13,
    8,
    813],⟨areaIndex (2,3,6),true,(105847/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[826,
    783,
    41,
    60,
    45,
    797],⟨areaIndex (3,5,9),false,(78973/250000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (3,5,9),false,(78973/250000)⟩,
    ⟨areaIndex (2,3,6),true,(105847/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(19769/200000)⟩,
    ⟨areaIndex (2,3,9),true,(5757/50000)⟩,
    ⟨areaIndex (6,7,9),true,(14469/100000)⟩,
    ⟨areaIndex (4,6,7),true,(7157/50000)⟩,
    ⟨areaIndex (3,6,8),true,(78261/500000)⟩,
    ⟨areaIndex (1,6,7),true,(27013/200000)⟩] ++ state96
theorem checked97 : replayFast facts clauses state96 steps97 = some state97 := by decide +kernel

def steps98 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[827,
    784,
    42,
    61,
    29,
    17,
    796],⟨areaIndex (3,7,9),true,(54549/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[822,
    5,
    825,
    8,
    835,
    24,
    795],⟨areaIndex (4,5,6),true,(187/2000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[62,
    22,
    826,
    827,
    869,
    54,
    34],⟨areaIndex (0,4,6),true,(145579/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[63,
    23,
    827,
    828,
    869,
    54,
    65],⟨areaIndex (0,5,6),true,(161669/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[805,
    793,
    28,
    804,
    59,
    861,
    55],⟨areaIndex (0,5,9),true,(101013/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[806,
    794,
    29,
    805,
    51,
    839,
    833],⟨areaIndex (1,5,9),true,(128193/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[807,
    795,
    30,
    806,
    32,
    837],⟨areaIndex (1,8,9),false,(136801/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[808,
    796,
    31,
    807,
    17,
    819,
    47],⟨areaIndex (2,5,9),true,(155477/1000000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (2,5,9),true,(155477/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(136801/250000)⟩,
    ⟨areaIndex (1,5,9),true,(128193/500000)⟩,
    ⟨areaIndex (0,5,9),true,(101013/500000)⟩,
    ⟨areaIndex (0,5,6),true,(161669/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(145579/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(187/2000)⟩,
    ⟨areaIndex (3,7,9),true,(54549/500000)⟩] ++ state97
theorem checked98 : replayFast facts clauses state97 steps98 = some state98 := by decide +kernel

def steps99 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[809,
    797,
    32,
    808,
    9,
    819,
    24],⟨areaIndex (2,6,9),true,(24529/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[810,
    798,
    33,
    809,
    20,
    7,
    45],⟨areaIndex (5,6,9),true,(151589/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[811,
    799,
    34,
    810,
    27,
    33,
    45],⟨areaIndex (5,7,9),true,(78269/500000)⟩⟩,
    .regular ⟨.polynomial 21,[7,
    872,
    22],⟨areaIndex (0,3,5),true,(12771/31250)⟩⟩,
    .regular ⟨.polynomial 22,[873,
    862,
    18],⟨areaIndex (0,3,8),true,(171261/500000)⟩⟩,
    .regular ⟨.polynomial 23,[874,
    862,
    22],⟨areaIndex (0,3,9),true,(323431/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[861,
    46,
    803],⟨areaIndex (0,4,8),true,(340691/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[862,
    10,
    799],⟨areaIndex (0,5,8),true,(194013/500000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (0,5,8),true,(194013/500000)⟩,
    ⟨areaIndex (0,4,8),true,(340691/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(323431/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(171261/500000)⟩,
    ⟨areaIndex (0,3,5),true,(12771/31250)⟩,
    ⟨areaIndex (5,7,9),true,(78269/500000)⟩,
    ⟨areaIndex (5,6,9),true,(151589/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(24529/250000)⟩] ++ state98
theorem checked99 : replayFast facts clauses state98 steps99 = some state99 := by decide +kernel

def steps100 : List Step := [.regular ⟨.polynomial 25,[867,
    866,
    24],⟨areaIndex (0,7,8),true,(175057/500000)⟩⟩,
    .regular ⟨.polynomial 46,[39,
    93,
    828],⟨areaIndex (1,2,4),true,(372191/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[94,
    842,
    9],⟨areaIndex (1,2,9),true,(12777/40000)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    857,
    32],⟨areaIndex (1,3,4),true,(24939/62500)⟩⟩,
    .regular ⟨.polynomial 28,[41,
    858,
    31],⟨areaIndex (1,3,5),true,(408329/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[859,
    845,
    30],⟨areaIndex (1,3,9),true,(323431/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[44,
    29,
    27],⟨areaIndex (1,4,7),true,(429087/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[30,
    847,
    27],⟨areaIndex (1,7,9),true,(74551/200000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (1,7,9),true,(74551/200000)⟩,
    ⟨areaIndex (1,4,7),true,(429087/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(323431/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(408329/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(24939/62500)⟩,
    ⟨areaIndex (1,2,9),true,(12777/40000)⟩,
    ⟨areaIndex (1,2,4),true,(372191/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(175057/500000)⟩] ++ state99
theorem checked100 : replayFast facts clauses state99 steps100 = some state100 := by decide +kernel

def steps101 : List Step := [.regular ⟨.polynomial 32,[849,
    848,
    44],⟨areaIndex (1,8,9),true,(299793/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[53,
    834,
    814],⟨areaIndex (2,4,8),true,(312413/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[54,
    18,
    810],⟨areaIndex (2,5,8),true,(37489/100000)⟩⟩,
    .regular ⟨.polynomial 35,[51,
    827,
    816],⟨areaIndex (3,4,8),true,(151809/500000)⟩⟩,
    .regular ⟨.polynomial 36,[52,
    55,
    812],⟨areaIndex (3,5,8),true,(159217/500000)⟩⟩,
    .regular ⟨.polynomial 37,[818,
    100,
    49],⟨areaIndex (4,6,8),true,(31611/100000)⟩⟩,
    .regular ⟨.polynomial 38,[814,
    20,
    50],⟨areaIndex (5,6,8),true,(179191/500000)⟩⟩,
    .regular ⟨.polynomial 39,[815,
    20,
    50],⟨areaIndex (5,7,8),true,(192107/500000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (5,7,8),true,(192107/500000)⟩,
    ⟨areaIndex (5,6,8),true,(179191/500000)⟩,
    ⟨areaIndex (4,6,8),true,(31611/100000)⟩,
    ⟨areaIndex (3,5,8),true,(159217/500000)⟩,
    ⟨areaIndex (3,4,8),true,(151809/500000)⟩,
    ⟨areaIndex (2,5,8),true,(37489/100000)⟩,
    ⟨areaIndex (2,4,8),true,(312413/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(299793/1000000)⟩] ++ state100
theorem checked101 : replayFast facts clauses state100 steps101 = some state101 := by decide +kernel

def steps102 : List Step := [.regular ⟨.polynomial 0,[863,
    821,
    7],⟨areaIndex (1,4,9),false,(125031/250000)⟩⟩,
    .regular ⟨.polynomial 1,[860,
    817,
    8],⟨areaIndex (1,5,9),false,(121161/200000)⟩⟩,
    .regular ⟨.polynomial 40,[20,
    828,
    29,
    834,
    34],⟨areaIndex (0,4,9),true,(19337/125000)⟩⟩,
    .regular ⟨.polynomial 2,[880,
    53,
    12,
    851,
    872],⟨areaIndex (2,4,7),true,(6901/62500)⟩⟩,
    .regular ⟨.polynomial 47,[51,
    868,
    18,
    62,
    877],⟨areaIndex (1,2,8),true,(149001/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[882,
    36,
    13,
    853,
    841],⟨areaIndex (1,3,7),true,(26151/250000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    822,
    13,
    11,
    865],⟨areaIndex (2,8,9),true,(126423/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    833,
    33,
    839,
    6],⟨areaIndex (3,5,9),true,(107819/1000000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (3,5,9),true,(107819/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(126423/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(26151/250000)⟩,
    ⟨areaIndex (1,2,8),true,(149001/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(6901/62500)⟩,
    ⟨areaIndex (0,4,9),true,(19337/125000)⟩,
    ⟨areaIndex (1,5,9),false,(121161/200000)⟩,
    ⟨areaIndex (1,4,9),false,(125031/250000)⟩] ++ state101
theorem checked102 : replayFast facts clauses state101 steps102 = some state102 := by decide +kernel

def steps103 : List Step := [.regular ⟨.polynomial 6,[872,
    836,
    54,
    12,
    831],⟨areaIndex (1,3,8),true,(75301/500000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    830,
    873,
    841,
    842],⟨areaIndex (1,4,9),true,(194933/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[1,
    831,
    17,
    14,
    873],⟨areaIndex (3,8,9),true,(14703/125000)⟩⟩,
    .regular ⟨.polynomial 9,[877,
    833,
    20,
    837,
    10],⟨areaIndex (4,5,7),true,(24271/250000)⟩⟩,
    .regular ⟨.polynomial 10,[876,
    868,
    2,
    869,
    37],⟨areaIndex (1,4,6),true,(150883/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[873,
    869,
    39,
    870,
    38],⟨areaIndex (1,5,6),true,(161327/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[871,
    36,
    870,
    15,
    875],⟨areaIndex (6,8,9),true,(28449/250000)⟩⟩,
    .regular ⟨.polynomial 12,[23,
    831,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(4209/31250)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (7,8,9),true,(4209/31250)⟩,
    ⟨areaIndex (6,8,9),true,(28449/250000)⟩,
    ⟨areaIndex (1,5,6),true,(161327/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(150883/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(24271/250000)⟩,
    ⟨areaIndex (3,8,9),true,(14703/125000)⟩,
    ⟨areaIndex (1,4,9),true,(194933/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(75301/500000)⟩] ++ state102
theorem checked103 : replayFast facts clauses state102 steps103 = some state103 := by decide +kernel

def steps104 : List Step := [.regular ⟨.polynomial 13,[60,
    844,
    864,
    20,
    862],⟨areaIndex (3,4,7),true,(68149/500000)⟩⟩,
    .regular ⟨.polynomial 14,[59,
    845,
    865,
    20,
    863],⟨areaIndex (3,5,7),true,(71517/500000)⟩⟩,
    .support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [31,
    885] ⟨areaIndex (1,2,3),true,(11113/100000)⟩,
    .support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [27,
    44] ⟨areaIndex (1,7,8),true,(173367/1000000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [22,
    853] ⟨areaIndex (3,4,6),true,(31029/200000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    854] ⟨areaIndex (2,3,4),true,(15333/100000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    852] ⟨areaIndex (3,5,6),true,(77003/500000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    853] ⟨areaIndex (2,3,5),true,(1611/10000)⟩]
def state104 : List Endpoint := [⟨areaIndex (2,3,5),true,(1611/10000)⟩,
    ⟨areaIndex (3,5,6),true,(77003/500000)⟩,
    ⟨areaIndex (2,3,4),true,(15333/100000)⟩,
    ⟨areaIndex (3,4,6),true,(31029/200000)⟩,
    ⟨areaIndex (1,7,8),true,(173367/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(11113/100000)⟩,
    ⟨areaIndex (3,5,7),true,(71517/500000)⟩,
    ⟨areaIndex (3,4,7),true,(68149/500000)⟩] ++ state103
theorem checked104 : replayFast facts clauses state103 steps104 = some state104 := by decide +kernel

def steps105 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[920,
    864,
    52,
    919,
    42,
    59,
    16],⟨areaIndex (3,6,9),true,(27487/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[921,
    865,
    53,
    920,
    40,
    863,
    25],⟨areaIndex (6,7,8),true,(4103/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[916,
    1,
    907,
    919,
    926,
    7,
    39],⟨areaIndex (1,2,6),true,(12831/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[917,
    2,
    908,
    920,
    924,
    21,
    35],⟨areaIndex (1,6,7),true,(33767/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[915,
    65,
    911,
    57,
    47,
    32,
    856],⟨areaIndex (3,6,8),true,(78263/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[907,
    869,
    15,
    2,
    38,
    25,
    17],⟨areaIndex (4,6,7),true,(28629/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[908,
    870,
    16,
    3,
    38,
    64,
    51],⟨areaIndex (6,7,9),true,(18087/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[894,
    852,
    38,
    21,
    12,
    9,
    878],⟨areaIndex (2,3,9),true,(115143/1000000)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (2,3,9),true,(115143/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(18087/125000)⟩,
    ⟨areaIndex (4,6,7),true,(28629/200000)⟩,
    ⟨areaIndex (3,6,8),true,(78263/500000)⟩,
    ⟨areaIndex (1,6,7),true,(33767/250000)⟩,
    ⟨areaIndex (1,2,6),true,(12831/100000)⟩,
    ⟨areaIndex (6,7,8),true,(4103/25000)⟩,
    ⟨areaIndex (3,6,9),true,(27487/200000)⟩] ++ state104
theorem checked105 : replayFast facts clauses state104 steps105 = some state105 := by decide +kernel

def steps106 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[895,
    853,
    39,
    22,
    909,
    28,
    870],⟨areaIndex (2,7,9),true,(98847/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[892,
    849,
    40,
    59,
    44,
    863],⟨areaIndex (3,5,9),false,(19743/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[893,
    850,
    41,
    60,
    28,
    16,
    862],⟨areaIndex (3,7,9),true,(109101/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[60,
    20,
    891,
    892,
    934,
    52,
    32],⟨areaIndex (0,4,6),true,(145581/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[61,
    21,
    892,
    893,
    934,
    52,
    63],⟨areaIndex (0,5,6),true,(16167/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[870,
    858,
    26,
    869,
    57,
    926,
    53],⟨areaIndex (0,5,9),true,(50507/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[871,
    859,
    27,
    870,
    49,
    904,
    898],⟨areaIndex (1,5,9),true,(64097/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[872,
    860,
    28,
    871,
    30,
    902],⟨areaIndex (1,8,9),false,(547203/1000000)⟩⟩]
def state106 : List Endpoint := [⟨areaIndex (1,8,9),false,(547203/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(64097/250000)⟩,
    ⟨areaIndex (0,5,9),true,(50507/250000)⟩,
    ⟨areaIndex (0,5,6),true,(16167/100000)⟩,
    ⟨areaIndex (0,4,6),true,(145581/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(109101/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(19743/62500)⟩,
    ⟨areaIndex (2,7,9),true,(98847/1000000)⟩] ++ state105
theorem checked106 : replayFast facts clauses state105 steps106 = some state106 := by decide +kernel

def steps107 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[873,
    861,
    29,
    872,
    16,
    884,
    45],⟨areaIndex (2,5,9),true,(38871/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[874,
    862,
    30,
    873,
    18,
    71,
    42],⟨areaIndex (5,6,9),true,(151591/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[875,
    863,
    31,
    874,
    24,
    30,
    42],⟨areaIndex (5,7,9),true,(156549/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[6,
    936,
    20],⟨areaIndex (0,3,5),true,(102169/250000)⟩⟩,
    .regular ⟨.polynomial 22,[937,
    926,
    15],⟨areaIndex (0,3,8),true,(171263/500000)⟩⟩,
    .regular ⟨.polynomial 23,[938,
    926,
    20],⟨areaIndex (0,3,9),true,(64687/200000)⟩⟩,
    .regular ⟨.polynomial 44,[925,
    43,
    867],⟨areaIndex (0,4,8),true,(42587/125000)⟩⟩,
    .regular ⟨.polynomial 24,[926,
    9,
    863],⟨areaIndex (0,5,8),true,(97007/250000)⟩⟩]
def state107 : List Endpoint := [⟨areaIndex (0,5,8),true,(97007/250000)⟩,
    ⟨areaIndex (0,4,8),true,(42587/125000)⟩,
    ⟨areaIndex (0,3,9),true,(64687/200000)⟩,
    ⟨areaIndex (0,3,8),true,(171263/500000)⟩,
    ⟨areaIndex (0,3,5),true,(102169/250000)⟩,
    ⟨areaIndex (5,7,9),true,(156549/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(151591/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(38871/250000)⟩] ++ state106
theorem checked107 : replayFast facts clauses state106 steps107 = some state107 := by decide +kernel

def steps108 : List Step := [.regular ⟨.polynomial 25,[931,
    930,
    22],⟨areaIndex (0,7,8),true,(8753/25000)⟩⟩,
    .regular ⟨.polynomial 46,[36,
    22,
    892],⟨areaIndex (1,2,4),true,(372193/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[37,
    920,
    29],⟨areaIndex (1,3,4),true,(99757/250000)⟩⟩,
    .regular ⟨.polynomial 28,[37,
    921,
    28],⟨areaIndex (1,3,5),true,(408333/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[922,
    908,
    27],⟨areaIndex (1,3,9),true,(64687/200000)⟩⟩,
    .regular ⟨.polynomial 30,[40,
    25,
    23],⟨areaIndex (1,4,7),true,(53637/125000)⟩⟩,
    .regular ⟨.polynomial 31,[26,
    910,
    23],⟨areaIndex (1,7,9),true,(93191/250000)⟩⟩,
    .regular ⟨.polynomial 32,[912,
    911,
    40],⟨areaIndex (1,8,9),true,(74949/250000)⟩⟩]
def state108 : List Endpoint := [⟨areaIndex (1,8,9),true,(74949/250000)⟩,
    ⟨areaIndex (1,7,9),true,(93191/250000)⟩,
    ⟨areaIndex (1,4,7),true,(53637/125000)⟩,
    ⟨areaIndex (1,3,9),true,(64687/200000)⟩,
    ⟨areaIndex (1,3,5),true,(408333/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(99757/250000)⟩,
    ⟨areaIndex (1,2,4),true,(372193/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(8753/25000)⟩] ++ state107
theorem checked108 : replayFast facts clauses state107 steps108 = some state108 := by decide +kernel

def steps109 : List Step := [.regular ⟨.polynomial 33,[49,
    897,
    877],⟨areaIndex (2,4,8),true,(312423/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[50,
    16,
    873],⟨areaIndex (2,5,8),true,(374907/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[47,
    890,
    879],⟨areaIndex (3,4,8),true,(37953/125000)⟩⟩,
    .regular ⟨.polynomial 36,[48,
    51,
    875],⟨areaIndex (3,5,8),true,(318443/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[876,
    18,
    45],⟨areaIndex (5,6,8),true,(358387/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[877,
    18,
    45],⟨areaIndex (5,7,8),true,(384237/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[925,
    883,
    6],⟨areaIndex (1,4,9),false,(500121/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[922,
    879,
    7],⟨areaIndex (1,5,9),false,(302901/500000)⟩⟩]
def state109 : List Endpoint := [⟨areaIndex (1,5,9),false,(302901/500000)⟩,
    ⟨areaIndex (1,4,9),false,(500121/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(384237/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(358387/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(318443/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(37953/125000)⟩,
    ⟨areaIndex (2,5,8),true,(374907/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(312423/1000000)⟩] ++ state108
theorem checked109 : replayFast facts clauses state108 steps109 = some state109 := by decide +kernel

def steps110 : List Step := [.regular ⟨.polynomial 40,[18,
    890,
    26,
    896,
    30],⟨areaIndex (0,4,9),true,(1547/10000)⟩⟩,
    .regular ⟨.polynomial 2,[942,
    48,
    11,
    913,
    934],⟨areaIndex (2,4,7),true,(110419/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[47,
    930,
    16,
    57,
    939],⟨areaIndex (1,2,8),true,(29801/200000)⟩⟩,
    .regular ⟨.polynomial 3,[944,
    32,
    12,
    915,
    903],⟨areaIndex (1,3,7),true,(104607/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    884,
    12,
    10,
    927],⟨areaIndex (2,8,9),true,(12643/100000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    895,
    30,
    901,
    6],⟨areaIndex (3,5,9),true,(5391/50000)⟩⟩,
    .regular ⟨.polynomial 6,[934,
    898,
    50,
    11,
    893],⟨areaIndex (1,3,8),true,(75303/500000)⟩⟩,
    .regular ⟨.polynomial 7,[20,
    892,
    935,
    903,
    904],⟨areaIndex (1,4,9),true,(97467/500000)⟩⟩]
def state110 : List Endpoint := [⟨areaIndex (1,4,9),true,(97467/500000)⟩,
    ⟨areaIndex (1,3,8),true,(75303/500000)⟩,
    ⟨areaIndex (3,5,9),true,(5391/50000)⟩,
    ⟨areaIndex (2,8,9),true,(12643/100000)⟩,
    ⟨areaIndex (1,3,7),true,(104607/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(29801/200000)⟩,
    ⟨areaIndex (2,4,7),true,(110419/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(1547/10000)⟩] ++ state109
theorem checked110 : replayFast facts clauses state109 steps110 = some state110 := by decide +kernel

def steps111 : List Step := [.regular ⟨.polynomial 8,[1,
    893,
    16,
    13,
    935],⟨areaIndex (3,8,9),true,(117627/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[939,
    895,
    19,
    899,
    10],⟨areaIndex (4,5,7),true,(48543/500000)⟩⟩,
    .regular ⟨.polynomial 11,[931,
    32,
    930,
    13,
    935],⟨areaIndex (6,8,9),true,(113797/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[20,
    891,
    19,
    32,
    11],⟨areaIndex (7,8,9),true,(134697/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[54,
    904,
    924,
    17,
    922],⟨areaIndex (3,4,7),true,(68151/500000)⟩⟩,
    .regular ⟨.polynomial 14,[53,
    905,
    925,
    17,
    923],⟨areaIndex (3,5,7),true,(447/3125)⟩⟩,
    .support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [49,
    924] ⟨areaIndex (2,6,8),true,(108821/1000000)⟩,
    .support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [24,
    39] ⟨areaIndex (1,7,8),true,(43343/250000)⟩]
def state111 : List Endpoint := [⟨areaIndex (1,7,8),true,(43343/250000)⟩,
    ⟨areaIndex (2,6,8),true,(108821/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(447/3125)⟩,
    ⟨areaIndex (3,4,7),true,(68151/500000)⟩,
    ⟨areaIndex (7,8,9),true,(134697/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(113797/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(48543/500000)⟩,
    ⟨areaIndex (3,8,9),true,(117627/1000000)⟩] ++ state110
theorem checked111 : replayFast facts clauses state110 steps111 = some state111 := by decide +kernel

def steps112 : List Step := [.support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [23,
    913] ⟨areaIndex (2,3,4),true,(30667/200000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [20,
    911] ⟨areaIndex (3,5,6),true,(154009/1000000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [24,
    912] ⟨areaIndex (2,3,5),true,(40277/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[979,
    923,
    46,
    978,
    37,
    51,
    13],⟨areaIndex (3,6,9),true,(137437/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[980,
    924,
    47,
    979,
    35,
    922,
    22],⟨areaIndex (6,7,8),true,(41031/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[975,
    1,
    966,
    978,
    982,
    17,
    30],⟨areaIndex (1,6,7),true,(135069/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[973,
    56,
    969,
    50,
    41,
    27,
    914],⟨areaIndex (3,6,8),true,(9783/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[965,
    927,
    73,
    60,
    33,
    21,
    13],⟨areaIndex (4,6,7),true,(143149/1000000)⟩⟩]
def state112 : List Endpoint := [⟨areaIndex (4,6,7),true,(143149/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(9783/62500)⟩,
    ⟨areaIndex (1,6,7),true,(135069/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(41031/250000)⟩,
    ⟨areaIndex (3,6,9),true,(137437/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(40277/250000)⟩,
    ⟨areaIndex (3,5,6),true,(154009/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(30667/200000)⟩] ++ state111
theorem checked112 : replayFast facts clauses state111 steps112 = some state112 := by decide +kernel

def steps113 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[966,
    928,
    74,
    61,
    33,
    55,
    45],⟨areaIndex (6,7,9),true,(1447/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[952,
    910,
    33,
    17,
    70,
    8,
    936],⟨areaIndex (2,3,9),true,(23029/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[953,
    911,
    34,
    18,
    967,
    24,
    928],⟨areaIndex (2,7,9),true,(3089/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[950,
    30,
    948,
    77,
    72,
    8,
    938],⟨areaIndex (2,3,6),true,(105849/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[951,
    908,
    36,
    53,
    40,
    922],⟨areaIndex (3,5,9),false,(157943/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[952,
    909,
    37,
    54,
    25,
    15,
    921],⟨areaIndex (3,7,9),true,(109103/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[54,
    19,
    950,
    951,
    993,
    47,
    29],⟨areaIndex (0,4,6),true,(145583/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[55,
    20,
    951,
    952,
    993,
    47,
    57],⟨areaIndex (0,5,6),true,(161671/1000000)⟩⟩]
def state113 : List Endpoint := [⟨areaIndex (0,5,6),true,(161671/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(145583/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(109103/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(157943/500000)⟩,
    ⟨areaIndex (2,3,6),true,(105849/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(3089/31250)⟩,
    ⟨areaIndex (2,3,9),true,(23029/200000)⟩,
    ⟨areaIndex (6,7,9),true,(1447/10000)⟩] ++ state112
theorem checked113 : replayFast facts clauses state112 steps113 = some state113 := by decide +kernel

def steps114 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[929,
    917,
    23,
    928,
    52,
    985,
    48],⟨areaIndex (0,5,9),true,(202029/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[930,
    918,
    24,
    929,
    26,
    960],⟨areaIndex (1,8,9),false,(273601/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[931,
    919,
    25,
    930,
    15,
    942,
    40],⟨areaIndex (2,5,9),true,(4859/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[932,
    920,
    26,
    931,
    7,
    942,
    20],⟨areaIndex (2,6,9),true,(49059/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[933,
    921,
    27,
    932,
    18,
    130,
    39],⟨areaIndex (5,6,9),true,(151593/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[934,
    922,
    28,
    933,
    23,
    27,
    39],⟨areaIndex (5,7,9),true,(31311/200000)⟩⟩,
    .regular ⟨.polynomial 21,[6,
    995,
    20],⟨areaIndex (0,3,5),true,(10217/25000)⟩⟩,
    .regular ⟨.polynomial 22,[996,
    985,
    16],⟨areaIndex (0,3,8),true,(5352/15625)⟩⟩]
def state114 : List Endpoint := [⟨areaIndex (0,3,8),true,(5352/15625)⟩,
    ⟨areaIndex (0,3,5),true,(10217/25000)⟩,
    ⟨areaIndex (5,7,9),true,(31311/200000)⟩,
    ⟨areaIndex (5,6,9),true,(151593/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(49059/500000)⟩,
    ⟨areaIndex (2,5,9),true,(4859/31250)⟩,
    ⟨areaIndex (1,8,9),false,(273601/500000)⟩,
    ⟨areaIndex (0,5,9),true,(202029/1000000)⟩] ++ state113
theorem checked114 : replayFast facts clauses state113 steps114 = some state114 := by decide +kernel

def steps115 : List Step := [.regular ⟨.polynomial 23,[997,
    985,
    20],⟨areaIndex (0,3,9),true,(323437/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[984,
    40,
    926],⟨areaIndex (0,4,8),true,(3407/10000)⟩⟩,
    .regular ⟨.polynomial 24,[985,
    9,
    922],⟨areaIndex (0,5,8),true,(388029/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[990,
    989,
    22],⟨areaIndex (0,7,8),true,(87531/250000)⟩⟩,
    .regular ⟨.polynomial 26,[81,
    964,
    8],⟨areaIndex (1,2,9),true,(79857/250000)⟩⟩,
    .regular ⟨.polynomial 28,[95,
    979,
    27],⟨areaIndex (1,3,5),true,(25521/62500)⟩⟩,
    .regular ⟨.polynomial 29,[980,
    966,
    26],⟨areaIndex (1,3,9),true,(323437/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[98,
    25,
    23],⟨areaIndex (1,4,7),true,(429101/1000000)⟩⟩]
def state115 : List Endpoint := [⟨areaIndex (1,4,7),true,(429101/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(323437/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(25521/62500)⟩,
    ⟨areaIndex (1,2,9),true,(79857/250000)⟩,
    ⟨areaIndex (0,7,8),true,(87531/250000)⟩,
    ⟨areaIndex (0,5,8),true,(388029/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(3407/10000)⟩,
    ⟨areaIndex (0,3,9),true,(323437/1000000)⟩] ++ state114
theorem checked115 : replayFast facts clauses state114 steps115 = some state115 := by decide +kernel

def steps116 : List Step := [.regular ⟨.polynomial 31,[26,
    968,
    23],⟨areaIndex (1,7,9),true,(372769/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[970,
    969,
    38],⟨areaIndex (1,8,9),true,(299797/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[45,
    955,
    935],⟨areaIndex (2,4,8),true,(31243/100000)⟩⟩,
    .regular ⟨.polynomial 34,[46,
    16,
    931],⟨areaIndex (2,5,8),true,(187459/500000)⟩⟩,
    .regular ⟨.polynomial 35,[43,
    948,
    937],⟨areaIndex (3,4,8),true,(303627/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[44,
    47,
    933],⟨areaIndex (3,5,8),true,(318447/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[934,
    17,
    43],⟨areaIndex (5,6,8),true,(35839/100000)⟩⟩,
    .regular ⟨.polynomial 39,[935,
    17,
    43],⟨areaIndex (5,7,8),true,(96063/250000)⟩⟩]
def state116 : List Endpoint := [⟨areaIndex (5,7,8),true,(96063/250000)⟩,
    ⟨areaIndex (5,6,8),true,(35839/100000)⟩,
    ⟨areaIndex (3,5,8),true,(318447/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(303627/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(187459/500000)⟩,
    ⟨areaIndex (2,4,8),true,(31243/100000)⟩,
    ⟨areaIndex (1,8,9),true,(299797/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(372769/1000000)⟩] ++ state115
theorem checked116 : replayFast facts clauses state115 steps116 = some state116 := by decide +kernel

def steps117 : List Step := [.regular ⟨.polynomial 0,[983,
    941,
    6],⟨areaIndex (1,4,9),false,(12503/25000)⟩⟩,
    .regular ⟨.polynomial 1,[980,
    937,
    7],⟨areaIndex (1,5,9),false,(605801/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[17,
    948,
    25,
    954,
    29],⟨areaIndex (0,4,9),true,(77351/500000)⟩⟩,
    .regular ⟨.polynomial 2,[1000,
    46,
    11,
    971,
    992],⟨areaIndex (2,4,7),true,(110421/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[105,
    988,
    74,
    53,
    997],⟨areaIndex (1,2,8),true,(149007/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[1002,
    31,
    12,
    973,
    961],⟨areaIndex (1,3,7),true,(104609/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    942,
    12,
    10,
    985],⟨areaIndex (2,8,9),true,(63217/500000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    953,
    88,
    959,
    6],⟨areaIndex (3,5,9),true,(107821/1000000)⟩⟩]
def state117 : List Endpoint := [⟨areaIndex (3,5,9),true,(107821/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(63217/500000)⟩,
    ⟨areaIndex (1,3,7),true,(104609/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149007/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(110421/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(77351/500000)⟩,
    ⟨areaIndex (1,5,9),false,(605801/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(12503/25000)⟩] ++ state116
theorem checked117 : replayFast facts clauses state116 steps117 = some state117 := by decide +kernel

def steps118 : List Step := [.regular ⟨.polynomial 6,[992,
    956,
    48,
    11,
    951],⟨areaIndex (1,3,8),true,(9413/62500)⟩⟩,
    .regular ⟨.polynomial 8,[0,
    950,
    15,
    12,
    992],⟨areaIndex (3,8,9),true,(117629/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[996,
    952,
    18,
    956,
    9],⟨areaIndex (4,5,7),true,(97087/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[991,
    987,
    92,
    988,
    33],⟨areaIndex (1,5,6),true,(10083/62500)⟩⟩,
    .regular ⟨.polynomial 11,[989,
    31,
    988,
    13,
    993],⟨areaIndex (6,8,9),true,(56899/500000)⟩⟩,
    .regular ⟨.polynomial 12,[20,
    949,
    19,
    31,
    11],⟨areaIndex (7,8,9),true,(134701/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[53,
    962,
    982,
    17,
    980],⟨areaIndex (3,4,7),true,(8519/62500)⟩⟩,
    .regular ⟨.polynomial 14,[52,
    963,
    983,
    17,
    981],⟨areaIndex (3,5,7),true,(35761/250000)⟩⟩]
def state118 : List Endpoint := [⟨areaIndex (3,5,7),true,(35761/250000)⟩,
    ⟨areaIndex (3,4,7),true,(8519/62500)⟩,
    ⟨areaIndex (7,8,9),true,(134701/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(56899/500000)⟩,
    ⟨areaIndex (1,5,6),true,(10083/62500)⟩,
    ⟨areaIndex (4,5,7),true,(97087/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(117629/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(9413/62500)⟩] ++ state117
theorem checked118 : replayFast facts clauses state117 steps118 = some state118 := by decide +kernel

def steps119 : List Step := [.support 16 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [27,
    1003] ⟨areaIndex (1,2,3),true,(111131/1000000)⟩,
    .support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [24,
    39] ⟨areaIndex (1,7,8),true,(1387/8000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [23,
    971] ⟨areaIndex (2,3,4),true,(76669/500000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [20,
    969] ⟨areaIndex (3,5,6),true,(15401/100000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [24,
    970] ⟨areaIndex (2,3,5),true,(20139/125000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[1037,
    981,
    45,
    1036,
    36,
    51,
    13],⟨areaIndex (3,6,9),true,(68719/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1038,
    982,
    46,
    1037,
    34,
    980,
    22],⟨areaIndex (6,7,8),true,(82063/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[1033,
    1,
    1024,
    1036,
    1040,
    17,
    30],⟨areaIndex (1,6,7),true,(13507/100000)⟩⟩]
def state119 : List Endpoint := [⟨areaIndex (1,6,7),true,(13507/100000)⟩,
    ⟨areaIndex (6,7,8),true,(82063/500000)⟩,
    ⟨areaIndex (3,6,9),true,(68719/500000)⟩,
    ⟨areaIndex (2,3,5),true,(20139/125000)⟩,
    ⟨areaIndex (3,5,6),true,(15401/100000)⟩,
    ⟨areaIndex (2,3,4),true,(76669/500000)⟩,
    ⟨areaIndex (1,7,8),true,(1387/8000)⟩,
    ⟨areaIndex (1,2,3),true,(111131/1000000)⟩] ++ state118
theorem checked119 : replayFast facts clauses state118 steps119 = some state119 := by decide +kernel

def steps120 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[1031,
    56,
    1027,
    49,
    40,
    27,
    972],⟨areaIndex (3,6,8),true,(15653/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[1023,
    985,
    13,
    118,
    33,
    21,
    14],⟨areaIndex (4,6,7),true,(2863/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[1024,
    986,
    14,
    119,
    33,
    55,
    44],⟨areaIndex (6,7,9),true,(144703/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[1018,
    7,
    15,
    1017,
    75,
    979,
    973],⟨areaIndex (4,6,9),true,(109319/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[1011,
    969,
    34,
    76,
    11,
    9,
    995],⟨areaIndex (2,3,9),true,(57573/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[1012,
    970,
    35,
    77,
    1026,
    25,
    987],⟨areaIndex (2,7,9),true,(98849/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[1009,
    31,
    1007,
    18,
    13,
    9,
    997],⟨areaIndex (2,3,6),true,(2117/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[1010,
    967,
    37,
    112,
    41,
    981],⟨areaIndex (3,5,9),false,(63177/200000)⟩⟩]
def state120 : List Endpoint := [⟨areaIndex (3,5,9),false,(63177/200000)⟩,
    ⟨areaIndex (2,3,6),true,(2117/20000)⟩,
    ⟨areaIndex (2,7,9),true,(98849/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(57573/500000)⟩,
    ⟨areaIndex (4,6,9),true,(109319/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(144703/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(2863/20000)⟩,
    ⟨areaIndex (3,6,8),true,(15653/100000)⟩] ++ state119
theorem checked120 : replayFast facts clauses state119 steps120 = some state120 := by decide +kernel

def steps121 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[1011,
    968,
    38,
    113,
    26,
    16,
    980],⟨areaIndex (3,7,9),true,(21821/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[1006,
    6,
    1009,
    9,
    1019,
    22,
    979],⟨areaIndex (4,5,6),true,(93501/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[56,
    21,
    1010,
    1011,
    1053,
    48,
    31],⟨areaIndex (0,4,6),true,(9099/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[988,
    976,
    25,
    987,
    52,
    1044,
    48],⟨areaIndex (0,5,9),true,(20203/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[989,
    977,
    26,
    988,
    46,
    1022,
    1016],⟨areaIndex (1,5,9),true,(256389/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[990,
    978,
    27,
    989,
    16,
    1001,
    41],⟨areaIndex (2,5,9),true,(155491/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[991,
    979,
    28,
    990,
    18,
    4,
    39],⟨areaIndex (5,6,9),true,(75797/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[992,
    980,
    29,
    991,
    23,
    28,
    39],⟨areaIndex (5,7,9),true,(156559/1000000)⟩⟩]
def state121 : List Endpoint := [⟨areaIndex (5,7,9),true,(156559/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(75797/500000)⟩,
    ⟨areaIndex (2,5,9),true,(155491/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(256389/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(20203/100000)⟩,
    ⟨areaIndex (0,4,6),true,(9099/62500)⟩,
    ⟨areaIndex (4,5,6),true,(93501/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(21821/200000)⟩] ++ state120
theorem checked121 : replayFast facts clauses state120 steps121 = some state121 := by decide +kernel

def steps122 : List Step := [.regular ⟨.polynomial 21,[64,
    1053,
    20],⟨areaIndex (0,3,5),true,(408681/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[1054,
    1043,
    16],⟨areaIndex (0,3,8),true,(34253/100000)⟩⟩,
    .regular ⟨.polynomial 23,[1055,
    1043,
    20],⟨areaIndex (0,3,9),true,(161719/500000)⟩⟩,
    .regular ⟨.polynomial 44,[1042,
    40,
    984],⟨areaIndex (0,4,8),true,(170351/500000)⟩⟩,
    .regular ⟨.polynomial 24,[1043,
    8,
    980],⟨areaIndex (0,5,8),true,(38803/100000)⟩⟩,
    .regular ⟨.polynomial 25,[1048,
    1047,
    22],⟨areaIndex (0,7,8),true,(175063/500000)⟩⟩,
    .regular ⟨.polynomial 29,[1036,
    1022,
    24],⟨areaIndex (1,3,9),true,(161719/500000)⟩⟩,
    .regular ⟨.polynomial 30,[154,
    23,
    21],⟨areaIndex (1,4,7),true,(429103/1000000)⟩⟩]
def state122 : List Endpoint := [⟨areaIndex (1,4,7),true,(429103/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(161719/500000)⟩,
    ⟨areaIndex (0,7,8),true,(175063/500000)⟩,
    ⟨areaIndex (0,5,8),true,(38803/100000)⟩,
    ⟨areaIndex (0,4,8),true,(170351/500000)⟩,
    ⟨areaIndex (0,3,9),true,(161719/500000)⟩,
    ⟨areaIndex (0,3,8),true,(34253/100000)⟩,
    ⟨areaIndex (0,3,5),true,(408681/1000000)⟩] ++ state121
theorem checked122 : replayFast facts clauses state121 steps122 = some state122 := by decide +kernel

def steps123 : List Step := [.regular ⟨.polynomial 31,[24,
    1024,
    21],⟨areaIndex (1,7,9),true,(372773/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[1026,
    1025,
    36],⟨areaIndex (1,8,9),true,(149899/500000)⟩⟩,
    .regular ⟨.polynomial 33,[43,
    1011,
    991],⟨areaIndex (2,4,8),true,(156217/500000)⟩⟩,
    .regular ⟨.polynomial 34,[44,
    13,
    987],⟨areaIndex (2,5,8),true,(14997/40000)⟩⟩,
    .regular ⟨.polynomial 35,[42,
    1004,
    993],⟨areaIndex (3,4,8),true,(303629/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[43,
    45,
    989],⟨areaIndex (3,5,8),true,(6369/20000)⟩⟩,
    .regular ⟨.polynomial 38,[990,
    15,
    41],⟨areaIndex (5,6,8),true,(44799/125000)⟩⟩,
    .regular ⟨.polynomial 39,[991,
    15,
    41],⟨areaIndex (5,7,8),true,(19213/50000)⟩⟩]
def state123 : List Endpoint := [⟨areaIndex (5,7,8),true,(19213/50000)⟩,
    ⟨areaIndex (5,6,8),true,(44799/125000)⟩,
    ⟨areaIndex (3,5,8),true,(6369/20000)⟩,
    ⟨areaIndex (3,4,8),true,(303629/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(14997/40000)⟩,
    ⟨areaIndex (2,4,8),true,(156217/500000)⟩,
    ⟨areaIndex (1,8,9),true,(149899/500000)⟩,
    ⟨areaIndex (1,7,9),true,(372773/1000000)⟩] ++ state122
theorem checked123 : replayFast facts clauses state122 steps123 = some state123 := by decide +kernel

def steps124 : List Step := [.regular ⟨.polynomial 0,[1039,
    997,
    6],⟨areaIndex (1,4,9),false,(500119/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[1036,
    993,
    7],⟨areaIndex (1,5,9),false,(3029/5000)⟩⟩,
    .regular ⟨.polynomial 40,[15,
    1004,
    22,
    1010,
    26],⟨areaIndex (0,4,9),true,(154703/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[1056,
    44,
    11,
    1027,
    1048],⟨areaIndex (2,4,7),true,(55211/500000)⟩⟩,
    .regular ⟨.polynomial 47,[43,
    1044,
    130,
    51,
    1053],⟨areaIndex (1,2,8),true,(9313/62500)⟩⟩,
    .regular ⟨.polynomial 3,[1058,
    28,
    12,
    1029,
    1017],⟨areaIndex (1,3,7),true,(10461/100000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    998,
    12,
    10,
    1041],⟨areaIndex (2,8,9),true,(31609/250000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    1009,
    26,
    1015,
    6],⟨areaIndex (3,5,9),true,(53911/500000)⟩⟩]
def state124 : List Endpoint := [⟨areaIndex (3,5,9),true,(53911/500000)⟩,
    ⟨areaIndex (2,8,9),true,(31609/250000)⟩,
    ⟨areaIndex (1,3,7),true,(10461/100000)⟩,
    ⟨areaIndex (1,2,8),true,(9313/62500)⟩,
    ⟨areaIndex (2,4,7),true,(55211/500000)⟩,
    ⟨areaIndex (0,4,9),true,(154703/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(3029/5000)⟩,
    ⟨areaIndex (1,4,9),false,(500119/1000000)⟩] ++ state123
theorem checked124 : replayFast facts clauses state123 steps124 = some state124 := by decide +kernel

def steps125 : List Step := [.regular ⟨.polynomial 6,[1048,
    1012,
    46,
    11,
    1007],⟨areaIndex (1,3,8),true,(15061/100000)⟩⟩,
    .regular ⟨.polynomial 8,[0,
    1006,
    15,
    12,
    1048],⟨areaIndex (3,8,9),true,(11763/100000)⟩⟩,
    .regular ⟨.polynomial 9,[1052,
    1008,
    18,
    1012,
    9],⟨areaIndex (4,5,7),true,(1517/15625)⟩⟩,
    .regular ⟨.polynomial 11,[1044,
    28,
    1043,
    12,
    1048],⟨areaIndex (6,8,9),true,(113799/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[19,
    1004,
    18,
    28,
    10],⟨areaIndex (7,8,9),true,(8419/62500)⟩⟩,
    .regular ⟨.polynomial 13,[50,
    1017,
    1037,
    16,
    1035],⟨areaIndex (3,4,7),true,(68153/500000)⟩⟩,
    .regular ⟨.polynomial 14,[49,
    1018,
    1038,
    16,
    1036],⟨areaIndex (3,5,7),true,(71523/500000)⟩⟩,
    .support 15 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [46,
    1037] ⟨areaIndex (2,6,8),true,(108823/1000000)⟩]
def state125 : List Endpoint := [⟨areaIndex (2,6,8),true,(108823/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(71523/500000)⟩,
    ⟨areaIndex (3,4,7),true,(68153/500000)⟩,
    ⟨areaIndex (7,8,9),true,(8419/62500)⟩,
    ⟨areaIndex (6,8,9),true,(113799/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(1517/15625)⟩,
    ⟨areaIndex (3,8,9),true,(11763/100000)⟩,
    ⟨areaIndex (1,3,8),true,(15061/100000)⟩] ++ state124
theorem checked125 : replayFast facts clauses state124 steps125 = some state125 := by decide +kernel

def steps126 : List Step := [.support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [23,
    94] ⟨areaIndex (1,7,8),true,(2709/15625)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [22,
    1026] ⟨areaIndex (2,3,4),true,(7667/50000)⟩,
    .support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [19,
    1024] ⟨areaIndex (3,5,6),true,(154011/1000000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [23,
    1025] ⟨areaIndex (2,3,5),true,(32223/200000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[1092,
    1036,
    100,
    1091,
    33,
    47,
    12],⟨areaIndex (3,6,9),true,(137439/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1093,
    1037,
    101,
    1092,
    31,
    1035,
    21],⟨areaIndex (6,7,8),true,(5129/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[1088,
    1,
    1079,
    1091,
    1095,
    16,
    29],⟨areaIndex (1,6,7),true,(135071/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[1086,
    53,
    1082,
    44,
    37,
    26,
    1027],⟨areaIndex (3,6,8),true,(156531/1000000)⟩⟩]
def state126 : List Endpoint := [⟨areaIndex (3,6,8),true,(156531/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(135071/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(5129/31250)⟩,
    ⟨areaIndex (3,6,9),true,(137439/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(32223/200000)⟩,
    ⟨areaIndex (3,5,6),true,(154011/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(7667/50000)⟩,
    ⟨areaIndex (1,7,8),true,(2709/15625)⟩] ++ state125
theorem checked126 : replayFast facts clauses state125 steps126 = some state126 := by decide +kernel

def steps127 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[1078,
    1040,
    68,
    173,
    32,
    20,
    13],⟨areaIndex (4,6,7),true,(143151/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[1079,
    1041,
    69,
    174,
    32,
    51,
    41],⟨areaIndex (6,7,9),true,(28941/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[1065,
    1023,
    32,
    130,
    65,
    8,
    1049],⟨areaIndex (2,3,9),true,(115147/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[1062,
    1019,
    33,
    46,
    21,
    12,
    1031],⟨areaIndex (3,7,9),true,(54553/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[106,
    16,
    1060,
    1061,
    1103,
    40,
    25],⟨areaIndex (0,4,6),true,(29117/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[107,
    17,
    1061,
    1062,
    1103,
    40,
    49],⟨areaIndex (0,5,6),true,(20209/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[1039,
    1027,
    20,
    1038,
    45,
    1095,
    41],⟨areaIndex (0,5,9),true,(202031/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1040,
    1028,
    21,
    1039,
    11,
    1051,
    35],⟨areaIndex (2,5,9),true,(155493/1000000)⟩⟩]
def state127 : List Endpoint := [⟨areaIndex (2,5,9),true,(155493/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(202031/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(20209/125000)⟩,
    ⟨areaIndex (0,4,6),true,(29117/200000)⟩,
    ⟨areaIndex (3,7,9),true,(54553/500000)⟩,
    ⟨areaIndex (2,3,9),true,(115147/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(28941/200000)⟩,
    ⟨areaIndex (4,6,7),true,(143151/1000000)⟩] ++ state126
theorem checked127 : replayFast facts clauses state126 steps127 = some state127 := by decide +kernel

def steps128 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1041,
    1029,
    22,
    1040,
    57,
    1051,
    16],⟨areaIndex (2,6,9),true,(98119/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1042,
    1030,
    23,
    1041,
    14,
    55,
    34],⟨areaIndex (5,6,9),true,(30319/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1043,
    1031,
    24,
    1042,
    19,
    23,
    34],⟨areaIndex (5,7,9),true,(78281/500000)⟩⟩,
    .regular ⟨.polynomial 22,[1104,
    1093,
    11],⟨areaIndex (0,3,8),true,(342531/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[1105,
    1093,
    15],⟨areaIndex (0,3,9),true,(323439/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[1092,
    6,
    1029],⟨areaIndex (0,5,8),true,(388031/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[1097,
    1096,
    16],⟨areaIndex (0,7,8),true,(21883/62500)⟩⟩,
    .regular ⟨.polynomial 26,[188,
    1071,
    6],⟨areaIndex (1,2,9),true,(319429/1000000)⟩⟩]
def state128 : List Endpoint := [⟨areaIndex (1,2,9),true,(319429/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(21883/62500)⟩,
    ⟨areaIndex (0,5,8),true,(388031/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(323439/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(342531/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(78281/500000)⟩,
    ⟨areaIndex (5,6,9),true,(30319/200000)⟩,
    ⟨areaIndex (2,6,9),true,(98119/1000000)⟩] ++ state127
theorem checked128 : replayFast facts clauses state127 steps128 = some state128 := by decide +kernel

def steps129 : List Step := [.regular ⟨.polynomial 30,[203,
    17,
    15],⟨areaIndex (1,4,7),true,(85821/200000)⟩⟩,
    .regular ⟨.polynomial 31,[18,
    1073,
    15],⟨areaIndex (1,7,9),true,(46597/125000)⟩⟩,
    .regular ⟨.polynomial 32,[1075,
    1074,
    30],⟨areaIndex (1,8,9),true,(299799/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[36,
    1060,
    1040],⟨areaIndex (2,4,8),true,(78109/250000)⟩⟩,
    .regular ⟨.polynomial 34,[37,
    12,
    1036],⟨areaIndex (2,5,8),true,(374929/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[35,
    1053,
    1042],⟨areaIndex (3,4,8),true,(30363/100000)⟩⟩,
    .regular ⟨.polynomial 36,[36,
    38,
    1038],⟨areaIndex (3,5,8),true,(79613/250000)⟩⟩,
    .regular ⟨.polynomial 37,[1044,
    75,
    35],⟨areaIndex (4,6,8),true,(158059/500000)⟩⟩]
def state129 : List Endpoint := [⟨areaIndex (4,6,8),true,(158059/500000)⟩,
    ⟨areaIndex (3,5,8),true,(79613/250000)⟩,
    ⟨areaIndex (3,4,8),true,(30363/100000)⟩,
    ⟨areaIndex (2,5,8),true,(374929/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(78109/250000)⟩,
    ⟨areaIndex (1,8,9),true,(299799/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(46597/125000)⟩,
    ⟨areaIndex (1,4,7),true,(85821/200000)⟩] ++ state128
theorem checked129 : replayFast facts clauses state128 steps129 = some state129 := by decide +kernel

def steps130 : List Step := [.regular ⟨.polynomial 38,[1040,
    14,
    36],⟨areaIndex (5,6,8),true,(179197/500000)⟩⟩,
    .regular ⟨.polynomial 39,[1041,
    14,
    36],⟨areaIndex (5,7,8),true,(192133/500000)⟩⟩,
    .regular ⟨.polynomial 1,[1085,
    1042,
    7],⟨areaIndex (1,5,9),false,(605799/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[1104,
    37,
    10,
    1075,
    1096],⟨areaIndex (2,4,7),true,(110423/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[91,
    1092,
    178,
    43,
    1101],⟨areaIndex (1,2,8),true,(149009/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[1106,
    25,
    11,
    1077,
    1065],⟨areaIndex (1,3,7),true,(104611/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    1046,
    11,
    9,
    1089],⟨areaIndex (2,8,9),true,(63219/500000)⟩⟩,
    .regular ⟨.polynomial 6,[1095,
    1059,
    38,
    9,
    1054],⟨areaIndex (1,3,8),true,(150611/1000000)⟩⟩]
def state130 : List Endpoint := [⟨areaIndex (1,3,8),true,(150611/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(63219/500000)⟩,
    ⟨areaIndex (1,3,7),true,(104611/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149009/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(110423/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(605799/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(192133/500000)⟩,
    ⟨areaIndex (5,6,8),true,(179197/500000)⟩] ++ state129
theorem checked130 : replayFast facts clauses state129 steps130 = some state130 := by decide +kernel

def steps131 : List Step := [.regular ⟨.polynomial 8,[0,
    1053,
    13,
    10,
    1095],⟨areaIndex (3,8,9),true,(117631/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[1090,
    23,
    1089,
    8,
    1094],⟨areaIndex (6,8,9),true,(569/5000)⟩⟩,
    .regular ⟨.polynomial 12,[16,
    1050,
    15,
    23,
    7],⟨areaIndex (7,8,9),true,(67353/500000)⟩⟩,
    .regular ⟨.polynomial 13,[41,
    1063,
    1083,
    13,
    1081],⟨areaIndex (3,4,7),true,(136307/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[40,
    1064,
    1084,
    13,
    1082],⟨areaIndex (3,5,7),true,(143047/1000000)⟩⟩,
    .support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [19,
    139] ⟨areaIndex (1,7,8),true,(86689/500000)⟩,
    .support 17 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [14,
    1071] ⟨areaIndex (3,4,6),true,(155149/1000000)⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [19,
    1072] ⟨areaIndex (2,3,4),true,(153341/1000000)⟩]
def state131 : List Endpoint := [⟨areaIndex (2,3,4),true,(153341/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(155149/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(86689/500000)⟩,
    ⟨areaIndex (3,5,7),true,(143047/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(136307/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(67353/500000)⟩,
    ⟨areaIndex (6,8,9),true,(569/5000)⟩,
    ⟨areaIndex (3,8,9),true,(117631/1000000)⟩] ++ state130
theorem checked131 : replayFast facts clauses state130 steps131 = some state131 := by decide +kernel

def steps132 : List Step := [.support 19 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [15,
    1070] ⟨areaIndex (3,5,6),true,(38503/250000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [20,
    1071] ⟨areaIndex (2,3,5),true,(161117/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[1138,
    1082,
    36,
    1137,
    29,
    39,
    58],⟨areaIndex (3,6,9),true,(859/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1139,
    1083,
    37,
    1138,
    28,
    1081,
    17],⟨areaIndex (6,7,8),true,(164129/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[1134,
    1,
    1125,
    1137,
    1144,
    107,
    28],⟨areaIndex (1,2,6),true,(128311/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[1135,
    2,
    1126,
    1138,
    1142,
    15,
    27],⟨areaIndex (1,6,7),true,(4221/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[1133,
    45,
    1129,
    41,
    34,
    24,
    1074],⟨areaIndex (3,6,8),true,(39133/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[1125,
    1087,
    115,
    2,
    30,
    19,
    60],⟨areaIndex (4,6,7),true,(8947/62500)⟩⟩]
def state132 : List Endpoint := [⟨areaIndex (4,6,7),true,(8947/62500)⟩,
    ⟨areaIndex (3,6,8),true,(39133/250000)⟩,
    ⟨areaIndex (1,6,7),true,(4221/31250)⟩,
    ⟨areaIndex (1,2,6),true,(128311/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(164129/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(859/6250)⟩,
    ⟨areaIndex (2,3,5),true,(161117/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(38503/250000)⟩] ++ state131
theorem checked132 : replayFast facts clauses state131 steps132 = some state132 := by decide +kernel

def steps133 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[1126,
    1088,
    116,
    3,
    30,
    98,
    37],⟨areaIndex (6,7,9),true,(72353/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,3,false⟩,[1112,
    1070,
    30,
    177,
    112,
    9,
    1096],⟨areaIndex (2,3,9),true,(28787/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[1083,
    1071,
    17,
    1082,
    18,
    1113],⟨areaIndex (1,8,9),false,(547201/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1084,
    1072,
    18,
    1083,
    9,
    1095,
    30],⟨areaIndex (2,5,9),true,(77747/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1085,
    1073,
    19,
    1084,
    15,
    65,
    26],⟨areaIndex (5,7,9),true,(156563/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[47,
    1146,
    12],⟨areaIndex (0,3,5),true,(102171/250000)⟩⟩,
    .regular ⟨.polynomial 22,[1147,
    1136,
    7],⟨areaIndex (0,3,8),true,(85633/250000)⟩⟩,
    .regular ⟨.polynomial 23,[1148,
    1136,
    12],⟨areaIndex (0,3,9),true,(4043/12500)⟩⟩]
def state133 : List Endpoint := [⟨areaIndex (0,3,9),true,(4043/12500)⟩,
    ⟨areaIndex (0,3,8),true,(85633/250000)⟩,
    ⟨areaIndex (0,3,5),true,(102171/250000)⟩,
    ⟨areaIndex (5,7,9),true,(156563/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(77747/500000)⟩,
    ⟨areaIndex (1,8,9),false,(547201/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(28787/250000)⟩,
    ⟨areaIndex (6,7,9),true,(72353/500000)⟩] ++ state132
theorem checked133 : replayFast facts clauses state132 steps133 = some state133 := by decide +kernel

def steps134 : List Step := [.regular ⟨.polynomial 25,[1139,
    1138,
    12],⟨areaIndex (0,7,8),true,(350129/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[244,
    12,
    1100],⟨areaIndex (1,2,4),true,(186097/500000)⟩⟩,
    .regular ⟨.polynomial 26,[13,
    1114,
    49],⟨areaIndex (1,2,9),true,(31943/100000)⟩⟩,
    .regular ⟨.polynomial 27,[246,
    1129,
    20],⟨areaIndex (1,3,4),true,(49879/125000)⟩⟩,
    .regular ⟨.polynomial 28,[128,
    1130,
    19],⟨areaIndex (1,3,5),true,(20417/50000)⟩⟩,
    .regular ⟨.polynomial 29,[1131,
    1117,
    18],⟨areaIndex (1,3,9),true,(4043/12500)⟩⟩,
    .regular ⟨.polynomial 30,[249,
    16,
    14],⟨areaIndex (1,4,7),true,(429107/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[17,
    1119,
    14],⟨areaIndex (1,7,9),true,(186389/500000)⟩⟩]
def state134 : List Endpoint := [⟨areaIndex (1,7,9),true,(186389/500000)⟩,
    ⟨areaIndex (1,4,7),true,(429107/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(4043/12500)⟩,
    ⟨areaIndex (1,3,5),true,(20417/50000)⟩,
    ⟨areaIndex (1,3,4),true,(49879/125000)⟩,
    ⟨areaIndex (1,2,9),true,(31943/100000)⟩,
    ⟨areaIndex (1,2,4),true,(186097/500000)⟩,
    ⟨areaIndex (0,7,8),true,(350129/1000000)⟩] ++ state133
theorem checked134 : replayFast facts clauses state133 steps134 = some state134 := by decide +kernel

def steps135 : List Step := [.regular ⟨.polynomial 32,[1121,
    1120,
    30],⟨areaIndex (1,8,9),true,(1499/5000)⟩⟩,
    .regular ⟨.polynomial 33,[34,
    1106,
    1086],⟨areaIndex (2,4,8),true,(156219/500000)⟩⟩,
    .regular ⟨.polynomial 34,[35,
    14,
    1082],⟨areaIndex (2,5,8),true,(93733/250000)⟩⟩,
    .regular ⟨.polynomial 35,[34,
    1099,
    1088],⟨areaIndex (3,4,8),true,(303631/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[35,
    84,
    1084],⟨areaIndex (3,5,8),true,(318453/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[1090,
    121,
    35],⟨areaIndex (4,6,8),true,(316119/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[1086,
    60,
    36],⟨areaIndex (5,6,8),true,(71679/200000)⟩⟩,
    .regular ⟨.polynomial 39,[1087,
    18,
    36],⟨areaIndex (5,7,8),true,(384269/1000000)⟩⟩]
def state135 : List Endpoint := [⟨areaIndex (5,7,8),true,(384269/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(71679/200000)⟩,
    ⟨areaIndex (4,6,8),true,(316119/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(318453/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(303631/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(93733/250000)⟩,
    ⟨areaIndex (2,4,8),true,(156219/500000)⟩,
    ⟨areaIndex (1,8,9),true,(1499/5000)⟩] ++ state134
theorem checked135 : replayFast facts clauses state134 steps135 = some state135 := by decide +kernel

def steps136 : List Step := [.regular ⟨.polynomial 0,[1135,
    1093,
    7],⟨areaIndex (1,4,9),false,(500117/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[1132,
    1089,
    8],⟨areaIndex (1,5,9),false,(302899/500000)⟩⟩,
    .regular ⟨.polynomial 47,[137,
    1138,
    16,
    42,
    1147],⟨areaIndex (1,2,8),true,(14901/100000)⟩⟩,
    .regular ⟨.polynomial 4,[0,
    1091,
    10,
    8,
    1134],⟨areaIndex (2,8,9),true,(126439/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[1140,
    1104,
    38,
    8,
    1099],⟨areaIndex (1,3,8),true,(37653/250000)⟩⟩,
    .regular ⟨.polynomial 7,[17,
    1098,
    1141,
    1109,
    1110],⟨areaIndex (1,4,9),true,(38987/200000)⟩⟩,
    .regular ⟨.polynomial 9,[1144,
    1100,
    15,
    1104,
    5],⟨areaIndex (4,5,7),true,(97089/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[1143,
    1135,
    1,
    1136,
    28],⟨areaIndex (1,4,6),true,(37721/250000)⟩⟩]
def state136 : List Endpoint := [⟨areaIndex (1,4,6),true,(37721/250000)⟩,
    ⟨areaIndex (4,5,7),true,(97089/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(38987/200000)⟩,
    ⟨areaIndex (1,3,8),true,(37653/250000)⟩,
    ⟨areaIndex (2,8,9),true,(126439/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(14901/100000)⟩,
    ⟨areaIndex (1,5,9),false,(302899/500000)⟩,
    ⟨areaIndex (1,4,9),false,(500117/1000000)⟩] ++ state135
theorem checked136 : replayFast facts clauses state135 steps136 = some state136 := by decide +kernel

def steps137 : List Step := [.regular ⟨.polynomial 12,[16,
    1096,
    15,
    27,
    6],⟨areaIndex (7,8,9),true,(33677/250000)⟩⟩,
    .regular ⟨.polynomial 14,[39,
    1109,
    1129,
    12,
    1127],⟨areaIndex (3,5,7),true,(17881/125000)⟩⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [16,
    1115] ⟨areaIndex (2,3,4),true,(76671/500000)⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[1161,
    1123,
    151,
    38,
    20,
    55,
    4],⟨areaIndex (4,6,7),true,(143153/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[1143,
    1100,
    19,
    127,
    23,
    1114],⟨areaIndex (3,5,9),false,(315883/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1118,
    1106,
    52,
    1117,
    24,
    1151,
    1145],⟨areaIndex (1,5,9),true,(25639/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1119,
    1107,
    53,
    1118,
    4,
    7,
    14],⟨areaIndex (5,7,9),true,(39141/250000)⟩⟩,
    .regular ⟨.polynomial 46,[7,
    42,
    1130],⟨areaIndex (1,2,4),true,(74439/200000)⟩⟩]
def state137 : List Endpoint := [⟨areaIndex (1,2,4),true,(74439/200000)⟩,
    ⟨areaIndex (5,7,9),true,(39141/250000)⟩,
    ⟨areaIndex (1,5,9),true,(25639/100000)⟩,
    ⟨areaIndex (3,5,9),false,(315883/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(143153/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(76671/500000)⟩,
    ⟨areaIndex (3,5,7),true,(17881/125000)⟩,
    ⟨areaIndex (7,8,9),true,(33677/250000)⟩] ++ state136
theorem checked137 : replayFast facts clauses state136 steps137 = some state137 := by decide +kernel

def steps138 : List Step := [.regular ⟨.polynomial 27,[8,
    1158,
    49],⟨areaIndex (1,3,4),true,(399033/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[9,
    43,
    5],⟨areaIndex (1,4,7),true,(429109/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[14,
    1131,
    1111],⟨areaIndex (2,4,8),true,(312439/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[15,
    39,
    1107],⟨areaIndex (2,5,8),true,(374933/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[1108,
    5,
    11],⟨areaIndex (5,7,8),true,(24017/62500)⟩⟩,
    .regular ⟨.polynomial 40,[37,
    1119,
    86,
    1125,
    8],⟨areaIndex (0,4,9),true,(30941/200000)⟩⟩,
    .regular ⟨.polynomial 2,[1171,
    58,
    4,
    1142,
    1163],⟨areaIndex (2,4,7),true,(13803/125000)⟩⟩,
    .regular ⟨.polynomial 4,[20,
    1111,
    30,
    3,
    1154],⟨areaIndex (2,8,9),true,(3161/25000)⟩⟩]
def state138 : List Endpoint := [⟨areaIndex (2,8,9),true,(3161/25000)⟩,
    ⟨areaIndex (2,4,7),true,(13803/125000)⟩,
    ⟨areaIndex (0,4,9),true,(30941/200000)⟩,
    ⟨areaIndex (5,7,8),true,(24017/62500)⟩,
    ⟨areaIndex (2,5,8),true,(374933/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(312439/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(429109/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(399033/1000000)⟩] ++ state137
theorem checked138 : replayFast facts clauses state137 steps138 = some state138 := by decide +kernel

def steps139 : List Step := [.regular ⟨.polynomial 5,[34,
    1122,
    10,
    1128,
    23],⟨areaIndex (3,5,9),true,(107823/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[14,
    1125,
    1145,
    29,
    1143],⟨areaIndex (3,4,7),true,(34077/250000)⟩⟩,
    .support 18 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [7,
    1131] ⟨areaIndex (2,3,4),true,(153343/1000000)⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [7,
    1129] ⟨areaIndex (2,3,5),true,(161119/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[1196,
    1140,
    94,
    1195,
    44,
    50,
    3],⟨areaIndex (3,6,9),true,(137441/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[1197,
    1141,
    95,
    1196,
    44,
    1139,
    8],⟨areaIndex (6,7,8),true,(16413/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[1165,
    1123,
    37,
    24,
    1179,
    7,
    1140],⟨areaIndex (2,7,9),true,(1977/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1136,
    1124,
    70,
    1135,
    3,
    1147,
    11],⟨areaIndex (2,5,9),true,(31099/200000)⟩⟩]
def state139 : List Endpoint := [⟨areaIndex (2,5,9),true,(31099/200000)⟩,
    ⟨areaIndex (2,7,9),true,(1977/20000)⟩,
    ⟨areaIndex (6,7,8),true,(16413/100000)⟩,
    ⟨areaIndex (3,6,9),true,(137441/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(161119/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(153343/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(34077/250000)⟩,
    ⟨areaIndex (3,5,9),true,(107823/1000000)⟩] ++ state138
theorem checked139 : replayFast facts clauses state138 steps139 = some state139 := by decide +kernel

def steps140 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1137,
    1125,
    71,
    1136,
    22,
    25,
    11],⟨areaIndex (5,7,9),true,(31313/200000)⟩⟩,
    .regular ⟨.polynomial 23,[1198,
    1186,
    4],⟨areaIndex (0,3,9),true,(323441/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[1185,
    12,
    1127],⟨areaIndex (0,4,8),true,(68141/200000)⟩⟩,
    .regular ⟨.polynomial 25,[1190,
    1189,
    5],⟨areaIndex (0,7,8),true,(35013/100000)⟩⟩,
    .regular ⟨.polynomial 29,[1178,
    1164,
    7],⟨areaIndex (1,3,9),true,(323441/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[13,
    1150,
    1130],⟨areaIndex (2,4,8),true,(7811/25000)⟩⟩,
    .regular ⟨.polynomial 34,[14,
    6,
    1126],⟨areaIndex (2,5,8),true,(74987/200000)⟩⟩,
    .regular ⟨.polynomial 36,[78,
    14,
    1127],⟨areaIndex (3,5,8),true,(159227/500000)⟩⟩]
def state140 : List Endpoint := [⟨areaIndex (3,5,8),true,(159227/500000)⟩,
    ⟨areaIndex (2,5,8),true,(74987/200000)⟩,
    ⟨areaIndex (2,4,8),true,(7811/25000)⟩,
    ⟨areaIndex (1,3,9),true,(323441/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(35013/100000)⟩,
    ⟨areaIndex (0,4,8),true,(68141/200000)⟩,
    ⟨areaIndex (0,3,9),true,(323441/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(31313/200000)⟩] ++ state139
theorem checked140 : replayFast facts clauses state139 steps140 = some state140 := by decide +kernel

def steps141 : List Step := [.regular ⟨.polynomial 12,[48,
    1128,
    47,
    7,
    38],⟨areaIndex (7,8,9),true,(134709/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[13,
    1141,
    1161,
    1,
    1159],⟨areaIndex (3,5,7),true,(143049/1000000)⟩⟩,
    .support 20 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [3,
    1144] ⟨areaIndex (2,3,5),true,(1007/6250)⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[1193,
    1155,
    183,
    70,
    51,
    12,
    10],⟨areaIndex (6,7,9),true,(144707/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[1175,
    1132,
    51,
    30,
    86,
    2,
    1144],⟨areaIndex (3,7,9),true,(109107/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[66,
    83,
    1173,
    1174,
    1216,
    10,
    23],⟨areaIndex (0,4,6),true,(72793/500000)⟩⟩,
    .regular ⟨.polynomial 31,[72,
    1174,
    2],⟨areaIndex (1,7,9),true,(372779/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[1135,
    14,
    6],⟨areaIndex (5,7,8),true,(192137/500000)⟩⟩]
def state141 : List Endpoint := [⟨areaIndex (5,7,8),true,(192137/500000)⟩,
    ⟨areaIndex (1,7,9),true,(372779/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(72793/500000)⟩,
    ⟨areaIndex (3,7,9),true,(109107/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(144707/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(1007/6250)⟩,
    ⟨areaIndex (3,5,7),true,(143049/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(134709/1000000)⟩] ++ state140
theorem checked141 : replayFast facts clauses state140 steps141 = some state141 := by decide +kernel

def steps142 : List Step := [.support 43 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [1,
    69] ⟨areaIndex (1,7,8),true,(8669/50000)⟩]
def state142 : List Endpoint := [⟨areaIndex (1,7,8),true,(8669/50000)⟩] ++ state141
theorem checked142 : replayFast facts clauses state141 steps142 = some state142 := by decide +kernel

def bounds : List Endpoint := state142

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage44Coordinates.final_holds S ht hg
  have hs := Context16.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed84 S ht hg hbox hs,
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
  exact h143

theorem bound1695 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,6),true,(10083/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1702 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,3),true,(111131/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1809 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,6),true,(20209/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1814 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,9),true,(30319/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1829 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,8),true,(388031/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1874 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,6,8),true,(39133/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1879 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,9),true,(28787/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1889 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),false,(547201/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1895 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,5),true,(102171/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1896 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,8),true,(85633/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1904 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,9),true,(31943/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1906 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,5),true,(20417/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1911 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),true,(1499/5000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1914 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,8),true,(303631/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1916 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,6,8),true,(316119/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1918 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,8),true,(71679/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1926 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,8),true,(37653/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1937 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,6,7),true,(143153/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1954 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,9),true,(25639/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1958 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,4),true,(74439/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1959 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,4),true,(399033/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1960 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,7),true,(429109/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1969 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,7),true,(34077/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1971 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,4),true,(153343/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1975 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,7,9),true,(1977/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1977 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,9),true,(31313/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1978 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,9),true,(323441/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1979 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,8),true,(68141/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1980 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,7,8),true,(35013/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1981 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,9),true,(323441/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1982 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,4,8),true,(7811/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1983 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,5,8),true,(74987/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1984 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,5,8),true,(159227/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1989 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,5),true,(1007/6250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1991 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,7,9),true,(109107/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1992 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,6),true,(72793/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1997 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,9),true,(372779/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1999 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,8),true,(192137/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2001 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,8),true,(8669/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage44Areas
