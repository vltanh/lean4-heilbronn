module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage49Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage50Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 50 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage50Areas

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

theorem previous49 (hg : AllHold (SFact.Holds W) Context16.given) :
    AllHold (SFact.Holds W) Context16.given := by
  have hn : Context16.given.all (Context16.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(26083/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound258 S ht (previous49 hg)

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(142479101609/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (142479101609/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(16417/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound853 S ht (previous49 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(171667/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound817 S ht (previous49 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(81119/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound790 S ht (previous49 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(643558105041/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (643558105041/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(36549/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound779 S ht (previous49 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(870189/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (870189/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(171137/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound818 S ht (previous49 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(161943/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound718 S ht (previous49 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(388533/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound793 S ht (previous49 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(175689/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound870 S ht (previous49 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(1393/12500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound618 S ht (previous49 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(372621/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound667 S ht (previous49 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(3561979129/5000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (3561979129/5000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(25687/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound627 S ht (previous49 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(319773/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound854 S ht (previous49 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(200371/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound855 S ht (previous49 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(55777/62500)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (55777/62500)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(3281/8000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound856 S ht (previous49 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(59888382029/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (59888382029/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(7367974369/15625000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (7367974369/15625000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(151529/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound828 S ht (previous49 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(81119/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound797 S ht (previous49 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(13329649809/20000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (13329649809/20000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(75593/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound610 S ht (previous49 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(6744/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound798 S ht (previous49 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(55777/62500)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (55777/62500)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(161643/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound611 S ht (previous49 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),false,(25750417537/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,6) false false [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])] (25750417537/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(124530052233/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,8) false false [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5])] (124530052233/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(12843/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound721 S ht (previous49 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(8727/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound811 S ht (previous49 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(46831/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound799 S ht (previous49 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),false,(758029465073/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,9) true false [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9])] (758029465073/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(302061/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound819 S ht (previous49 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(154527/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound833 S ht (previous49 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(162463/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound866 S ht (previous49 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(154870942481/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (154870942481/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(57891/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound840 S ht (previous49 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(377867/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound858 S ht (previous49 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(156317/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound848 S ht (previous49 hg)

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(49771/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound635 S ht (previous49 hg)

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),false,(425478870053/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,9) true false [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9])] (425478870053/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(137979/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound863 S ht (previous49 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(61007/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound859 S ht (previous49 hg)

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(16263513437/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (16263513437/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(77741/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound834 S ht (previous49 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(160367/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound860 S ht (previous49 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(291581/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (291581/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(21999/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound777 S ht (previous49 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(23807/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound829 S ht (previous49 hg)

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(48536531853/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (48536531853/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(36163/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound823 S ht (previous49 hg)

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(152569/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound783 S ht (previous49 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(389067/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound862 S ht (previous49 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(39621/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage49Areas.bound816 S ht (previous49 hg)

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage50Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(39621/250000)⟩,
    ⟨areaIndex (5,7,8),true,(389067/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(152569/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(36163/100000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(48536531853/62500000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(23807/200000)⟩,
    ⟨areaIndex (3,7,9),true,(21999/200000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(291581/500000)⟩,
    ⟨areaIndex (3,5,8),true,(160367/500000)⟩,
    ⟨areaIndex (3,5,6),true,(77741/500000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(16263513437/31250000000)⟩,
    ⟨areaIndex (3,4,8),true,(61007/200000)⟩,
    ⟨areaIndex (3,4,7),true,(137979/1000000)⟩,
    ⟨areaIndex (2,7,9),false,(425478870053/1000000000000)⟩,
    ⟨areaIndex (2,7,9),true,(49771/500000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,9),true,(156317/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(377867/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(57891/500000)⟩,
    ⟨areaIndex (2,3,8),false,(154870942481/500000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(162463/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(154527/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(302061/1000000)⟩,
    ⟨areaIndex (1,7,9),false,(758029465073/1000000000000)⟩,
    ⟨areaIndex (1,7,9),true,(46831/125000)⟩,
    ⟨areaIndex (1,7,8),true,(8727/50000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),true,(12843/50000)⟩,
    ⟨areaIndex (1,5,8),false,(124530052233/125000000000)⟩,
    ⟨areaIndex (1,5,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,5,6),false,(25750417537/62500000000)⟩,
    ⟨areaIndex (1,5,6),true,(161643/1000000)⟩,
    ⟨areaIndex (1,4,8),false,(55777/62500)⟩,
    ⟨areaIndex (1,4,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,4,7),true,(6744/15625)⟩,
    ⟨areaIndex (1,4,6),true,(75593/500000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),false,(13329649809/20000000000)⟩,
    ⟨areaIndex (1,3,9),true,(81119/250000)⟩,
    ⟨areaIndex (1,3,8),true,(151529/1000000)⟩,
    ⟨areaIndex (1,3,7),false,(7367974369/15625000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),false,(59888382029/62500000000)⟩,
    ⟨areaIndex (1,3,5),true,(3281/8000)⟩,
    ⟨areaIndex (1,3,4),false,(55777/62500)⟩,
    ⟨areaIndex (1,3,4),true,(200371/500000)⟩,
    ⟨areaIndex (1,2,9),true,(319773/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(25687/200000)⟩,
    ⟨areaIndex (1,2,5),false,(3561979129/5000000000)⟩,
    ⟨areaIndex (1,2,4),true,(372621/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(1393/12500)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(175689/500000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(388533/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(161943/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(171137/500000)⟩,
    ⟨areaIndex (0,4,7),false,(870189/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(36549/250000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(643558105041/1000000000000)⟩,
    ⟨areaIndex (0,3,9),true,(81119/250000)⟩,
    ⟨areaIndex (0,3,8),true,(171667/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(16417/40000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(142479101609/200000000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),true,(26083/250000)⟩]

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

def relation9 : Relation := .plucker ⟨4,1,5,7,9⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨6,1,5,8,9⟩
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨9,1,5,7,8⟩
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨3,2,4,7,8⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def terms14 : SignedPoly := [((1),[(1,2,9),
    (1,3,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,3)])]
def clause14 : Clause := [(terms14.index facts).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation15 : Relation := .affine (0,3,6,9)
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def relation16 : Relation := .affine (0,5,8,9)
def clause16 : Clause := [(relation16.index facts false).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel)

def relation17 : Relation := .affine (0,6,7,8)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (1,3,6,9)
def clause18 : Clause := [(relation18.index facts false).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel)

def relation19 : Relation := .affine (1,4,6,7)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (1,6,7,9)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (1,6,8,9)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (2,4,8,9)
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .affine (2,5,8,9)
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .affine (3,5,8,9)
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .affine (4,6,8,9)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .affine (5,6,8,9)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .affine (5,7,8,9)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .plucker ⟨9,0,3,4,5⟩
def clause28 : Clause := [(relation28.index facts false).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel)

def relation29 : Relation := .plucker ⟨8,1,3,4,9⟩
def clause29 : Clause := [(relation29.index facts false).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel)

def relation30 : Relation := .plucker ⟨1,4,6,8,9⟩
def clause30 : Clause := [(relation30.index facts false).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel)

def relation31 : Relation := .plucker ⟨1,5,6,8,9⟩
def clause31 : Clause := [(relation31.index facts false).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel)

def terms32 : SignedPoly := [((1),[(1,7,9),
    (1,8,9)]),
    ((-1023/1000),[(1,7,9)]),
    ((1023/1000),[(1,7,8)])]
def clause32 : Clause := [(terms32.index facts).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause33 : Clause := [(terms33.index facts).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause34 : Clause := [(terms34.index facts).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause35 : Clause := [(terms35.index facts).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause36 : Clause := [(terms36.index facts).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .affine (0,3,6,8)
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def relation38 : Relation := .affine (0,4,8,9)
def clause38 : Clause := [(relation38.index facts false).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel)

def relation39 : Relation := .affine (1,2,4,6)
def clause39 : Clause := [(relation39.index facts true).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel)

def relation40 : Relation := .affine (1,3,4,6)
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

def relation41 : Relation := .affine (1,3,5,6)
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .affine (3,4,8,9)
def clause42 : Clause := [(relation42.index facts false).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel)

def relation43 : Relation := .affine (0,3,5,6)
def clause43 : Clause := [(relation43.index facts true).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel)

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
    clause43]

def steps0 : List Step := [.regular ⟨.polynomial 0,[45,
    5,
    34],⟨areaIndex (1,4,9),false,(497371/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[42,
    1,
    35],⟨areaIndex (1,5,9),false,(30059/50000)⟩⟩,
    .regular ⟨.polynomial 2,[62,
    20,
    49,
    33,
    55],⟨areaIndex (2,4,7),true,(7021/62500)⟩⟩,
    .regular ⟨.polynomial 3,[67,
    49,
    66,
    55,
    60],⟨areaIndex (1,2,8),true,(74893/500000)⟩⟩,
    .regular ⟨.polynomial 4,[64,
    14,
    40,
    35,
    23],⟨areaIndex (1,3,7),true,(105931/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    5,
    39,
    28,
    46],⟨areaIndex (2,8,9),true,(16069/125000)⟩⟩,
    .regular ⟨.polynomial 6,[57,
    14,
    46,
    21,
    5],⟨areaIndex (3,5,9),true,(1087/10000)⟩⟩,
    .regular ⟨.polynomial 7,[53,
    18,
    44,
    24,
    14],⟨areaIndex (1,3,8),true,(15153/100000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,3,8),true,(15153/100000)⟩,
    ⟨areaIndex (3,5,9),true,(1087/10000)⟩,
    ⟨areaIndex (2,8,9),true,(16069/125000)⟩,
    ⟨areaIndex (1,3,7),true,(105931/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(74893/500000)⟩,
    ⟨areaIndex (2,4,7),true,(7021/62500)⟩,
    ⟨areaIndex (1,5,9),false,(30059/50000)⟩,
    ⟨areaIndex (1,4,9),false,(497371/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[66,
    13,
    54,
    23,
    24],⟨areaIndex (1,4,9),true,(97711/500000)⟩⟩,
    .regular ⟨.polynomial 9,[58,
    15,
    56,
    17,
    8],⟨areaIndex (4,5,7),true,(49047/500000)⟩⟩,
    .regular ⟨.polynomial 10,[49,
    13,
    48,
    14,
    53],⟨areaIndex (6,8,9),true,(116067/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[47,
    11,
    45,
    12,
    9],⟨areaIndex (7,8,9),true,(68793/500000)⟩⟩,
    .regular ⟨.polynomial 12,[45,
    23,
    43,
    29,
    41],⟨areaIndex (3,4,7),true,(137983/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[45,
    24,
    44,
    26,
    42],⟨areaIndex (3,5,7),true,(145079/1000000)⟩⟩,
    .support 14 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [73,
    64] ⟨areaIndex (1,2,3),true,(111441/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[97,
    39,
    86,
    96,
    92,
    43,
    8],⟨areaIndex (3,6,9),true,(69239/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,6,9),true,(69239/500000)⟩,
    ⟨areaIndex (1,2,3),true,(111441/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(145079/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(137983/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(68793/500000)⟩,
    ⟨areaIndex (6,8,9),true,(116067/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(49047/500000)⟩,
    ⟨areaIndex (1,4,9),true,(97711/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[98,
    40,
    87,
    97,
    82,
    37,
    18],⟨areaIndex (6,7,8),true,(8269/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[93,
    1,
    84,
    96,
    100,
    12,
    53],⟨areaIndex (1,6,7),true,(135569/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[80,
    42,
    62,
    79,
    65,
    15,
    8],⟨areaIndex (4,6,7),true,(28973/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[81,
    43,
    63,
    80,
    55,
    39,
    20],⟨areaIndex (6,7,9),true,(73041/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[75,
    34,
    64,
    74,
    11,
    35,
    28],⟨areaIndex (4,6,9),true,(109619/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[66,
    26,
    55,
    12,
    81,
    18,
    42],⟨areaIndex (2,7,9),true,(12443/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[63,
    22,
    56,
    62,
    78,
    34],⟨areaIndex (3,5,9),false,(313623/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[64,
    23,
    57,
    63,
    18,
    9,
    34],⟨areaIndex (3,7,9),true,(109997/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,7,9),true,(109997/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(313623/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(12443/125000)⟩,
    ⟨areaIndex (4,6,9),true,(109619/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(73041/500000)⟩,
    ⟨areaIndex (4,6,7),true,(28973/200000)⟩,
    ⟨areaIndex (1,6,7),true,(135569/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(8269/50000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[40,
    29,
    33,
    39,
    104,
    99,
    94],⟨areaIndex (0,5,9),true,(101267/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[41,
    30,
    34,
    40,
    81,
    74,
    67],⟨areaIndex (1,5,9),true,(256861/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[42,
    31,
    35,
    41,
    18,
    71],⟨areaIndex (1,8,9),false,(136601/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[43,
    32,
    36,
    42,
    13,
    17,
    29],⟨areaIndex (5,7,9),true,(79243/500000)⟩⟩,
    .regular ⟨.polynomial 15,[107,
    95,
    12],⟨areaIndex (0,3,9),true,(162239/500000)⟩⟩,
    .regular ⟨.polynomial 16,[94,
    4,
    29],⟨areaIndex (0,5,8),true,(194267/500000)⟩⟩,
    .regular ⟨.polynomial 17,[99,
    98,
    13],⟨areaIndex (0,7,8),true,(17569/50000)⟩⟩,
    .regular ⟨.polynomial 18,[85,
    69,
    15],⟨areaIndex (1,3,9),true,(162239/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,3,9),true,(162239/500000)⟩,
    ⟨areaIndex (0,7,8),true,(17569/50000)⟩,
    ⟨areaIndex (0,5,8),true,(194267/500000)⟩,
    ⟨areaIndex (0,3,9),true,(162239/500000)⟩,
    ⟨areaIndex (5,7,9),true,(79243/500000)⟩,
    ⟨areaIndex (1,8,9),false,(136601/250000)⟩,
    ⟨areaIndex (1,5,9),true,(256861/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(101267/500000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 19,[80,
    14,
    13],⟨areaIndex (1,4,7),true,(21581/50000)⟩⟩,
    .regular ⟨.polynomial 20,[15,
    71,
    13],⟨areaIndex (1,7,9),true,(374651/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[73,
    72,
    23],⟨areaIndex (1,8,9),true,(302067/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[29,
    60,
    40],⟨areaIndex (2,4,8),true,(39319/125000)⟩⟩,
    .regular ⟨.polynomial 23,[30,
    58,
    36],⟨areaIndex (2,5,8),true,(377869/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[46,
    30,
    37],⟨areaIndex (3,5,8),true,(64147/200000)⟩⟩,
    .regular ⟨.polynomial 25,[43,
    17,
    27],⟨areaIndex (4,6,8),true,(159343/500000)⟩⟩,
    .regular ⟨.polynomial 26,[39,
    42,
    28],⟨areaIndex (5,6,8),true,(90409/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,6,8),true,(90409/250000)⟩,
    ⟨areaIndex (4,6,8),true,(159343/500000)⟩,
    ⟨areaIndex (3,5,8),true,(64147/200000)⟩,
    ⟨areaIndex (2,5,8),true,(377869/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(39319/125000)⟩,
    ⟨areaIndex (1,8,9),true,(302067/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(374651/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(21581/50000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 27,[40,
    12,
    28],⟨areaIndex (5,7,8),true,(24317/62500)⟩⟩,
    .regular ⟨.polynomial 0,[86,
    46,
    6],⟨areaIndex (1,4,9),false,(99473/200000)⟩⟩,
    .regular ⟨.polynomial 1,[83,
    42,
    7],⟨areaIndex (1,5,9),false,(300587/500000)⟩⟩,
    .regular ⟨.polynomial 28,[14,
    51,
    18,
    58,
    20],⟨areaIndex (0,4,9),true,(156277/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[104,
    31,
    11,
    75,
    97],⟨areaIndex (2,4,7),true,(56169/500000)⟩⟩,
    .regular ⟨.polynomial 3,[30,
    91,
    108,
    37,
    102],⟨areaIndex (1,2,8),true,(149787/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[106,
    22,
    12,
    77,
    65],⟨areaIndex (1,3,7),true,(105933/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    47,
    12,
    10,
    88],⟨areaIndex (2,8,9),true,(25711/200000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,8,9),true,(25711/200000)⟩,
    ⟨areaIndex (1,3,7),true,(105933/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149787/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(56169/500000)⟩,
    ⟨areaIndex (0,4,9),true,(156277/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(300587/500000)⟩,
    ⟨areaIndex (1,4,9),false,(99473/200000)⟩,
    ⟨areaIndex (5,7,8),true,(24317/62500)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 6,[16,
    56,
    22,
    63,
    6],⟨areaIndex (3,5,9),true,(108701/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[41,
    54,
    14,
    66,
    94],⟨areaIndex (3,8,9),true,(119037/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[99,
    56,
    17,
    58,
    8],⟨areaIndex (4,5,7),true,(6131/62500)⟩⟩,
    .regular ⟨.polynomial 30,[97,
    89,
    42,
    90,
    24],⟨areaIndex (1,4,6),true,(151187/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[94,
    90,
    26,
    91,
    25],⟨areaIndex (1,5,6),true,(40411/250000)⟩⟩,
    .regular ⟨.polynomial 10,[92,
    56,
    91,
    13,
    96],⟨areaIndex (6,8,9),true,(29017/250000)⟩⟩,
    .regular ⟨.polynomial 11,[20,
    54,
    19,
    26,
    11],⟨areaIndex (7,8,9),true,(13759/100000)⟩⟩,
    .regular ⟨.polynomial 13,[87,
    66,
    86,
    17,
    84],⟨areaIndex (3,5,7),true,(3627/25000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (3,5,7),true,(3627/25000)⟩,
    ⟨areaIndex (7,8,9),true,(13759/100000)⟩,
    ⟨areaIndex (6,8,9),true,(29017/250000)⟩,
    ⟨areaIndex (1,5,6),true,(40411/250000)⟩,
    ⟨areaIndex (1,4,6),true,(151187/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(6131/62500)⟩,
    ⟨areaIndex (3,8,9),true,(119037/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(108701/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.support 32 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [22,
    29] ⟨areaIndex (1,7,8),true,(87271/500000)⟩,
    .support 33 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [18,
    73] ⟨areaIndex (3,4,6),true,(1957/12500)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [22,
    74] ⟨areaIndex (2,3,4),true,(154529/1000000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [19,
    71] ⟨areaIndex (3,5,6),true,(31097/200000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [23,
    72] ⟨areaIndex (2,3,5),true,(5077/31250)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[143,
    85,
    132,
    142,
    32,
    89,
    12],⟨areaIndex (3,6,9),true,(138479/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[144,
    86,
    133,
    143,
    31,
    83,
    21],⟨areaIndex (6,7,8),true,(165381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[139,
    1,
    130,
    142,
    146,
    16,
    29],⟨areaIndex (1,6,7),true,(13557/100000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,6,7),true,(13557/100000)⟩,
    ⟨areaIndex (6,7,8),true,(165381/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(138479/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(5077/31250)⟩,
    ⟨areaIndex (3,5,6),true,(31097/200000)⟩,
    ⟨areaIndex (2,3,4),true,(154529/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(1957/12500)⟩,
    ⟨areaIndex (1,7,8),true,(87271/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[137,
    45,
    133,
    138,
    142,
    81,
    75],⟨areaIndex (3,6,8),true,(31467/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[127,
    89,
    12,
    126,
    32,
    20,
    14],⟨areaIndex (4,6,7),true,(144867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[128,
    90,
    13,
    127,
    32,
    44,
    38],⟨areaIndex (6,7,9),true,(36521/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[112,
    72,
    32,
    58,
    127,
    22,
    88],⟨areaIndex (2,7,9),true,(19909/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[109,
    68,
    33,
    42,
    53,
    7,
    98],⟨areaIndex (2,3,9),true,(115783/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[110,
    69,
    34,
    43,
    125,
    81],⟨areaIndex (3,5,9),false,(313619/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[111,
    70,
    35,
    44,
    23,
    14,
    81],⟨areaIndex (3,7,9),true,(54999/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[106,
    4,
    109,
    7,
    120,
    20,
    79],⟨areaIndex (4,5,6),true,(749/8000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,5,6),true,(749/8000)⟩,
    ⟨areaIndex (3,7,9),true,(54999/500000)⟩,
    ⟨areaIndex (3,5,9),false,(313619/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(115783/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(19909/200000)⟩,
    ⟨areaIndex (6,7,9),true,(36521/250000)⟩,
    ⟨areaIndex (4,6,7),true,(144867/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(31467/200000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[45,
    18,
    110,
    111,
    157,
    144,
    28],⟨areaIndex (0,4,6),true,(146197/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[46,
    19,
    111,
    112,
    157,
    43,
    48],⟨areaIndex (0,5,6),true,(20243/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[90,
    79,
    24,
    89,
    13,
    101,
    37],⟨areaIndex (2,5,9),true,(78159/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[91,
    80,
    25,
    90,
    15,
    3,
    35],⟨areaIndex (5,6,9),true,(38143/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[92,
    81,
    26,
    91,
    20,
    25,
    35],⟨areaIndex (5,7,9),true,(19811/125000)⟩⟩,
    .regular ⟨.polynomial 37,[156,
    145,
    12],⟨areaIndex (0,3,8),true,(68667/200000)⟩⟩,
    .regular ⟨.polynomial 15,[157,
    145,
    16],⟨areaIndex (0,3,9),true,(324479/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[144,
    35,
    84],⟨areaIndex (0,4,8),true,(342277/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,8),true,(342277/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324479/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(68667/200000)⟩,
    ⟨areaIndex (5,7,9),true,(19811/125000)⟩,
    ⟨areaIndex (5,6,9),true,(38143/250000)⟩,
    ⟨areaIndex (2,5,9),true,(78159/500000)⟩,
    ⟨areaIndex (0,5,6),true,(20243/125000)⟩,
    ⟨areaIndex (0,4,6),true,(146197/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 17,[149,
    148,
    17],⟨areaIndex (0,7,8),true,(351381/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[29,
    142,
    107],⟨areaIndex (1,2,4),true,(186311/500000)⟩⟩,
    .regular ⟨.polynomial 40,[30,
    136,
    24],⟨areaIndex (1,3,4),true,(400747/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[30,
    137,
    23],⟨areaIndex (1,3,5),true,(410129/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[138,
    122,
    22],⟨areaIndex (1,3,9),true,(324479/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[33,
    21,
    19],⟨areaIndex (1,4,7),true,(53953/125000)⟩⟩,
    .regular ⟨.polynomial 20,[22,
    124,
    19],⟨areaIndex (1,7,9),true,(187327/500000)⟩⟩,
    .regular ⟨.polynomial 21,[126,
    125,
    33],⟨areaIndex (1,8,9),true,(75517/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,8,9),true,(75517/250000)⟩,
    ⟨areaIndex (1,7,9),true,(187327/500000)⟩,
    ⟨areaIndex (1,4,7),true,(53953/125000)⟩,
    ⟨areaIndex (1,3,9),true,(324479/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(410129/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(400747/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(186311/500000)⟩,
    ⟨areaIndex (0,7,8),true,(351381/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 23,[40,
    13,
    88],⟨areaIndex (2,5,8),true,(377873/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[39,
    104,
    94],⟨areaIndex (3,4,8),true,(305037/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[40,
    41,
    90],⟨areaIndex (3,5,8),true,(160369/500000)⟩⟩,
    .regular ⟨.polynomial 26,[91,
    15,
    37],⟨areaIndex (5,6,8),true,(9041/25000)⟩⟩,
    .regular ⟨.polynomial 27,[92,
    15,
    37],⟨areaIndex (5,7,8),true,(194539/500000)⟩⟩,
    .regular ⟨.polynomial 0,[138,
    98,
    5],⟨areaIndex (1,4,9),false,(124341/250000)⟩⟩,
    .regular ⟨.polynomial 1,[135,
    94,
    6],⟨areaIndex (1,5,9),false,(601173/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[16,
    103,
    70,
    110,
    25],⟨areaIndex (0,4,9),true,(156279/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,4,9),true,(156279/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(601173/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(124341/250000)⟩,
    ⟨areaIndex (5,7,8),true,(194539/500000)⟩,
    ⟨areaIndex (5,6,8),true,(9041/25000)⟩,
    ⟨areaIndex (3,5,8),true,(160369/500000)⟩,
    ⟨areaIndex (3,4,8),true,(305037/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(377873/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 5,[50,
    96,
    8,
    7,
    137],⟨areaIndex (2,8,9),true,(32139/250000)⟩⟩,
    .regular ⟨.polynomial 6,[12,
    105,
    71,
    112,
    3],⟨areaIndex (3,5,9),true,(54351/500000)⟩⟩,
    .regular ⟨.polynomial 7,[144,
    109,
    41,
    8,
    105],⟨areaIndex (1,3,8),true,(151531/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[16,
    104,
    145,
    114,
    115],⟨areaIndex (1,4,9),true,(195423/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[1,
    105,
    12,
    10,
    145],⟨areaIndex (3,8,9),true,(119039/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[150,
    107,
    15,
    109,
    7],⟨areaIndex (4,5,7),true,(98097/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[141,
    26,
    140,
    10,
    145],⟨areaIndex (6,8,9),true,(11607/100000)⟩⟩,
    .regular ⟨.polynomial 11,[16,
    103,
    15,
    26,
    8],⟨areaIndex (7,8,9),true,(17199/125000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (7,8,9),true,(17199/125000)⟩,
    ⟨areaIndex (6,8,9),true,(11607/100000)⟩,
    ⟨areaIndex (4,5,7),true,(98097/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(119039/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(195423/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(151531/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(54351/500000)⟩,
    ⟨areaIndex (2,8,9),true,(32139/250000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 12,[45,
    115,
    135,
    14,
    133],⟨areaIndex (3,4,7),true,(2156/15625)⟩⟩,
    .regular ⟨.polynomial 13,[44,
    116,
    136,
    14,
    134],⟨areaIndex (3,5,7),true,(145081/1000000)⟩⟩,
    .support 32 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [19,
    79] ⟨areaIndex (1,7,8),true,(10909/62500)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [15,
    119] ⟨areaIndex (3,5,6),true,(77743/500000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [19,
    120] ⟨areaIndex (2,3,5),true,(81233/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[191,
    133,
    35,
    190,
    30,
    40,
    11],⟨areaIndex (3,6,9),true,(1731/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[192,
    134,
    36,
    191,
    29,
    131,
    17],⟨areaIndex (6,7,8),true,(82691/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[184,
    45,
    180,
    38,
    33,
    21,
    122],⟨areaIndex (3,6,8),true,(19667/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (3,6,8),true,(19667/125000)⟩,
    ⟨areaIndex (6,7,8),true,(82691/500000)⟩,
    ⟨areaIndex (3,6,9),true,(1731/12500)⟩,
    ⟨areaIndex (2,3,5),true,(81233/500000)⟩,
    ⟨areaIndex (3,5,6),true,(77743/500000)⟩,
    ⟨areaIndex (1,7,8),true,(10909/62500)⟩,
    ⟨areaIndex (3,5,7),true,(145081/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(2156/15625)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[174,
    136,
    59,
    173,
    26,
    67,
    10],⟨areaIndex (4,6,7),true,(36217/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[175,
    137,
    60,
    174,
    26,
    45,
    36],⟨areaIndex (6,7,9),true,(29217/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[155,
    114,
    26,
    88,
    99,
    5,
    144],⟨areaIndex (2,3,9),true,(14473/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[156,
    115,
    27,
    89,
    31,
    127],⟨areaIndex (3,5,9),false,(156809/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[89,
    13,
    154,
    155,
    201,
    36,
    20],⟨areaIndex (0,4,6),true,(73099/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[133,
    122,
    16,
    132,
    18,
    162],⟨areaIndex (1,8,9),false,(546403/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[134,
    123,
    17,
    133,
    9,
    145,
    29],⟨areaIndex (2,5,9),true,(156319/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[135,
    124,
    18,
    134,
    11,
    47,
    27],⟨areaIndex (5,6,9),true,(152573/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (5,6,9),true,(152573/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(156319/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(546403/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(73099/500000)⟩,
    ⟨areaIndex (3,5,9),false,(156809/500000)⟩,
    ⟨areaIndex (2,3,9),true,(14473/125000)⟩,
    ⟨areaIndex (6,7,9),true,(29217/200000)⟩,
    ⟨areaIndex (4,6,7),true,(36217/250000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[136,
    125,
    19,
    135,
    14,
    18,
    27],⟨areaIndex (5,7,9),true,(15849/100000)⟩⟩,
    .regular ⟨.polynomial 43,[47,
    200,
    13],⟨areaIndex (0,3,5),true,(41043/100000)⟩⟩,
    .regular ⟨.polynomial 37,[201,
    190,
    10],⟨areaIndex (0,3,8),true,(42917/125000)⟩⟩,
    .regular ⟨.polynomial 15,[202,
    190,
    13],⟨areaIndex (0,3,9),true,(1014/3125)⟩⟩,
    .regular ⟨.polynomial 17,[193,
    192,
    13],⟨areaIndex (0,7,8),true,(175691/500000)⟩⟩,
    .regular ⟨.polynomial 41,[72,
    179,
    17],⟨areaIndex (1,3,5),true,(41013/100000)⟩⟩,
    .regular ⟨.polynomial 18,[180,
    164,
    16],⟨areaIndex (1,3,9),true,(1014/3125)⟩⟩,
    .regular ⟨.polynomial 19,[75,
    63,
    14],⟨areaIndex (1,4,7),true,(3453/8000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,4,7),true,(3453/8000)⟩,
    ⟨areaIndex (1,3,9),true,(1014/3125)⟩,
    ⟨areaIndex (1,3,5),true,(41013/100000)⟩,
    ⟨areaIndex (0,7,8),true,(175691/500000)⟩,
    ⟨areaIndex (0,3,9),true,(1014/3125)⟩,
    ⟨areaIndex (0,3,8),true,(42917/125000)⟩,
    ⟨areaIndex (0,3,5),true,(41043/100000)⟩,
    ⟨areaIndex (5,7,9),true,(15849/100000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 20,[64,
    166,
    14],⟨areaIndex (1,7,9),true,(74931/200000)⟩⟩,
    .regular ⟨.polynomial 21,[168,
    167,
    26],⟨areaIndex (1,8,9),true,(30207/100000)⟩⟩,
    .regular ⟨.polynomial 22,[33,
    155,
    135],⟨areaIndex (2,4,8),true,(78639/250000)⟩⟩,
    .regular ⟨.polynomial 23,[34,
    12,
    131],⟨areaIndex (2,5,8),true,(3023/8000)⟩⟩,
    .regular ⟨.polynomial 42,[31,
    147,
    137],⟨areaIndex (3,4,8),true,(305039/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[32,
    35,
    133],⟨areaIndex (3,5,8),true,(320741/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[134,
    14,
    31],⟨areaIndex (5,6,8),true,(361643/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[135,
    14,
    31],⟨areaIndex (5,7,8),true,(194541/500000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (5,7,8),true,(194541/500000)⟩,
    ⟨areaIndex (5,6,8),true,(361643/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(320741/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(305039/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(3023/8000)⟩,
    ⟨areaIndex (2,4,8),true,(78639/250000)⟩,
    ⟨areaIndex (1,8,9),true,(30207/100000)⟩,
    ⟨areaIndex (1,7,9),true,(74931/200000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 1,[177,
    136,
    6],⟨areaIndex (1,5,9),false,(601171/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[13,
    145,
    112,
    152,
    21],⟨areaIndex (0,4,9),true,(3907/25000)⟩⟩,
    .regular ⟨.polynomial 2,[198,
    33,
    10,
    169,
    191],⟨areaIndex (2,4,7),true,(112339/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[124,
    185,
    57,
    40,
    196],⟨areaIndex (1,2,8),true,(37447/250000)⟩⟩,
    .regular ⟨.polynomial 4,[200,
    69,
    11,
    171,
    159],⟨areaIndex (1,3,7),true,(52967/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    141,
    11,
    9,
    182],⟨areaIndex (2,8,9),true,(64279/500000)⟩⟩,
    .regular ⟨.polynomial 7,[188,
    153,
    35,
    9,
    149],⟨areaIndex (1,3,8),true,(37883/250000)⟩⟩,
    .regular ⟨.polynomial 29,[0,
    148,
    13,
    10,
    188],⟨areaIndex (3,8,9),true,(372/3125)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (3,8,9),true,(372/3125)⟩,
    ⟨areaIndex (1,3,8),true,(37883/250000)⟩,
    ⟨areaIndex (2,8,9),true,(64279/500000)⟩,
    ⟨areaIndex (1,3,7),true,(52967/500000)⟩,
    ⟨areaIndex (1,2,8),true,(37447/250000)⟩,
    ⟨areaIndex (2,4,7),true,(112339/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(3907/25000)⟩,
    ⟨areaIndex (1,5,9),false,(601171/1000000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 10,[183,
    24,
    182,
    9,
    187],⟨areaIndex (6,8,9),true,(116071/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[16,
    145,
    15,
    24,
    8],⟨areaIndex (7,8,9),true,(68797/500000)⟩⟩,
    .regular ⟨.polynomial 13,[37,
    157,
    177,
    12,
    175],⟨areaIndex (3,5,7),true,(72541/500000)⟩⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [16,
    163] ⟨areaIndex (2,3,4),true,(154531/1000000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [13,
    160] ⟨areaIndex (3,5,6),true,(4859/31250)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [17,
    161] ⟨areaIndex (2,3,5),true,(162467/1000000)⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[212,
    174,
    97,
    211,
    22,
    11,
    48],⟨areaIndex (4,6,7),true,(144869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[213,
    175,
    98,
    212,
    22,
    83,
    30],⟨areaIndex (6,7,9),true,(73043/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (6,7,9),true,(73043/500000)⟩,
    ⟨areaIndex (4,6,7),true,(144869/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(162467/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(4859/31250)⟩,
    ⟨areaIndex (2,3,4),true,(154531/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(72541/500000)⟩,
    ⟨areaIndex (7,8,9),true,(68797/500000)⟩,
    ⟨areaIndex (6,8,9),true,(116071/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[207,
    3,
    99,
    206,
    52,
    167,
    160],⟨areaIndex (4,6,9),true,(5481/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[194,
    18,
    192,
    100,
    138,
    3,
    183],⟨areaIndex (2,3,6),true,(106179/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[195,
    154,
    24,
    128,
    28,
    166],⟨areaIndex (3,5,9),false,(313617/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[196,
    155,
    25,
    129,
    14,
    8,
    166],⟨areaIndex (3,7,9),true,(109999/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[172,
    161,
    12,
    171,
    34,
    231,
    126],⟨areaIndex (0,5,9),true,(40507/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[173,
    162,
    13,
    172,
    31,
    206,
    199],⟨areaIndex (1,5,9),true,(128431/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[174,
    163,
    14,
    173,
    8,
    185,
    26],⟨areaIndex (2,5,9),true,(977/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[175,
    164,
    15,
    174,
    12,
    57,
    23],⟨areaIndex (5,7,9),true,(158491/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (5,7,9),true,(158491/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(977/6250)⟩,
    ⟨areaIndex (1,5,9),true,(128431/500000)⟩,
    ⟨areaIndex (0,5,9),true,(40507/200000)⟩,
    ⟨areaIndex (3,7,9),true,(109999/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(313617/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(106179/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(5481/50000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 38,[225,
    22,
    165],⟨areaIndex (0,4,8),true,(8557/25000)⟩⟩,
    .regular ⟨.polynomial 16,[226,
    4,
    161],⟨areaIndex (0,5,8),true,(77707/200000)⟩⟩,
    .regular ⟨.polynomial 41,[109,
    216,
    13],⟨areaIndex (1,3,5),true,(102533/250000)⟩⟩,
    .regular ⟨.polynomial 19,[111,
    99,
    12],⟨areaIndex (1,4,7),true,(215813/500000)⟩⟩,
    .regular ⟨.polynomial 20,[100,
    202,
    12],⟨areaIndex (1,7,9),true,(5854/15625)⟩⟩,
    .regular ⟨.polynomial 21,[204,
    203,
    20],⟨areaIndex (1,8,9),true,(302071/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[24,
    191,
    171],⟨areaIndex (2,4,8),true,(157279/500000)⟩⟩,
    .regular ⟨.polynomial 23,[25,
    8,
    167],⟨areaIndex (2,5,8),true,(188939/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,5,8),true,(188939/500000)⟩,
    ⟨areaIndex (2,4,8),true,(157279/500000)⟩,
    ⟨areaIndex (1,8,9),true,(302071/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(5854/15625)⟩,
    ⟨areaIndex (1,4,7),true,(215813/500000)⟩,
    ⟨areaIndex (1,3,5),true,(102533/250000)⟩,
    ⟨areaIndex (0,5,8),true,(77707/200000)⟩,
    ⟨areaIndex (0,4,8),true,(8557/25000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 42,[24,
    183,
    173],⟨areaIndex (3,4,8),true,(3813/12500)⟩⟩,
    .regular ⟨.polynomial 24,[25,
    71,
    169],⟨areaIndex (3,5,8),true,(160371/500000)⟩⟩,
    .regular ⟨.polynomial 25,[175,
    17,
    25],⟨areaIndex (4,6,8),true,(318691/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[171,
    51,
    26],⟨areaIndex (5,6,8),true,(90411/250000)⟩⟩,
    .regular ⟨.polynomial 27,[172,
    12,
    26],⟨areaIndex (5,7,8),true,(77817/200000)⟩⟩,
    .regular ⟨.polynomial 0,[218,
    178,
    7],⟨areaIndex (1,4,9),false,(497361/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[215,
    174,
    8],⟨areaIndex (1,5,9),false,(60117/100000)⟩⟩,
    .regular ⟨.polynomial 28,[51,
    183,
    18,
    190,
    20],⟨areaIndex (0,4,9),true,(156281/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,4,9),true,(156281/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(60117/100000)⟩,
    ⟨areaIndex (1,4,9),false,(497361/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(77817/200000)⟩,
    ⟨areaIndex (5,6,8),true,(90411/250000)⟩,
    ⟨areaIndex (4,6,8),true,(318691/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(160371/500000)⟩,
    ⟨areaIndex (3,4,8),true,(3813/12500)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 5,[36,
    176,
    10,
    8,
    217],⟨areaIndex (2,8,9),true,(128559/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[50,
    185,
    19,
    192,
    3],⟨areaIndex (3,5,9),true,(108703/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[35,
    183,
    12,
    9,
    223],⟨areaIndex (3,8,9),true,(119041/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[228,
    185,
    15,
    187,
    5],⟨areaIndex (4,5,7),true,(49049/500000)⟩⟩,
    .regular ⟨.polynomial 11,[15,
    180,
    14,
    20,
    5],⟨areaIndex (7,8,9),true,(27519/200000)⟩⟩,
    .regular ⟨.polynomial 12,[33,
    192,
    212,
    12,
    210],⟨areaIndex (3,4,7),true,(68993/500000)⟩⟩,
    .regular ⟨.polynomial 13,[32,
    193,
    213,
    12,
    211],⟨areaIndex (3,5,7),true,(145083/1000000)⟩⟩,
    .support 32 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [18,
    65] ⟨areaIndex (1,7,8),true,(34909/200000)⟩]
def state22 : List Endpoint := [⟨areaIndex (1,7,8),true,(34909/200000)⟩,
    ⟨areaIndex (3,5,7),true,(145083/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(68993/500000)⟩,
    ⟨areaIndex (7,8,9),true,(27519/200000)⟩,
    ⟨areaIndex (4,5,7),true,(49049/500000)⟩,
    ⟨areaIndex (3,8,9),true,(119041/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(108703/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(128559/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.support 33 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [13,
    200] ⟨areaIndex (3,4,6),true,(78281/500000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [18,
    201] ⟨areaIndex (2,3,4),true,(38633/250000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [18,
    198] ⟨areaIndex (2,3,5),true,(40617/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[269,
    211,
    113,
    268,
    63,
    72,
    9],⟨areaIndex (3,6,9),true,(138481/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[270,
    212,
    114,
    269,
    63,
    209,
    15],⟨areaIndex (6,7,8),true,(165383/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[262,
    38,
    258,
    72,
    66,
    20,
    200],⟨areaIndex (3,6,8),true,(157337/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[72,
    45,
    228,
    229,
    275,
    29,
    14],⟨areaIndex (0,4,6),true,(146199/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[207,
    196,
    12,
    206,
    42,
    119,
    19],⟨areaIndex (5,6,9),true,(76287/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (5,6,9),true,(76287/500000)⟩,
    ⟨areaIndex (0,4,6),true,(146199/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(157337/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(165383/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(138481/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(40617/250000)⟩,
    ⟨areaIndex (2,3,4),true,(38633/250000)⟩,
    ⟨areaIndex (3,4,6),true,(78281/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[208,
    197,
    13,
    207,
    9,
    12,
    19],⟨areaIndex (5,7,9),true,(39623/250000)⟩⟩,
    .regular ⟨.polynomial 37,[272,
    261,
    3],⟨areaIndex (0,3,8),true,(343337/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[273,
    261,
    6],⟨areaIndex (0,3,9),true,(324481/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[264,
    263,
    6],⟨areaIndex (0,7,8),true,(351383/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[250,
    234,
    8],⟨areaIndex (1,3,9),true,(324481/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[20,
    38,
    197],⟨areaIndex (2,5,8),true,(377879/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[19,
    213,
    203],⟨areaIndex (3,4,8),true,(305041/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[20,
    21,
    199],⟨areaIndex (3,5,8),true,(40093/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (3,5,8),true,(40093/125000)⟩,
    ⟨areaIndex (3,4,8),true,(305041/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(377879/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(324481/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(351383/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324481/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(343337/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(39623/250000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 26,[200,
    8,
    55],⟨areaIndex (5,6,8),true,(72329/200000)⟩⟩,
    .regular ⟨.polynomial 27,[201,
    8,
    20],⟨areaIndex (5,7,8),true,(389087/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[248,
    213,
    18,
    3,
    209],⟨areaIndex (1,3,8),true,(151533/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[38,
    203,
    37,
    10,
    28],⟨areaIndex (7,8,9),true,(34399/250000)⟩⟩,
    .regular ⟨.polynomial 13,[17,
    215,
    235,
    4,
    233],⟨areaIndex (3,5,7),true,(36271/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[221,
    210,
    26,
    220,
    0,
    25,
    3],⟨areaIndex (5,7,9),true,(158493/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[206,
    0,
    2],⟨areaIndex (5,7,8),true,(389089/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (5,7,8),true,(389089/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(158493/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(36271/250000)⟩,
    ⟨areaIndex (7,8,9),true,(34399/250000)⟩,
    ⟨areaIndex (1,3,8),true,(151533/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(389087/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(72329/200000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def bounds : List Endpoint := state25

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage50Coordinates.final_holds S ht hg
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
  exact h26

theorem bound2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,1,3),true,(26083/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,6),true,(25687/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound258 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,3),true,(111441/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound327 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,6),true,(151187/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound328 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,6),true,(40411/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound347 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,7,9),true,(19909/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound357 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,5,6),true,(749/8000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound359 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,6),true,(20243/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound381 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,4),true,(186311/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound405 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,9),true,(195423/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound485 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,6,9),true,(5481/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound491 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,6),true,(106179/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound496 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,7,9),true,(109999/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound503 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,9),true,(40507/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound504 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,9),true,(128431/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound512 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,8),true,(77707/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound515 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,5),true,(102533/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound516 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,7),true,(215813/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound517 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,9),true,(5854/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound518 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),true,(302071/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound533 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,8,9),true,(119041/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound534 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,5,7),true,(49049/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound536 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,7),true,(68993/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound539 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,6),true,(78281/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound540 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,4),true,(38633/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound541 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,5),true,(40617/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound543 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,6,9),true,(138481/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound545 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,6,8),true,(157337/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound554 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,6),true,(146199/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound557 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,9),true,(76287/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound561 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,8),true,(343337/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound562 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,9),true,(324481/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound565 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,7,8),true,(351383/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound567 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,9),true,(324481/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound569 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,5,8),true,(377879/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound570 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,8),true,(305041/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound571 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,5,8),true,(40093/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound573 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,8),true,(72329/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound575 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,8),true,(151533/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound579 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,9),true,(158493/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound581 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,8),true,(389089/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage50Areas
