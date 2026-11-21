module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage146Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage147Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 147 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage147Areas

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

theorem previous146 (hg : AllHold (SFact.Holds W) Context54.given) :
    AllHold (SFact.Holds W) Context54.given := by
  have hn : Context54.given.all (Context54.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(147528023/250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (147528023/250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(156777/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2375 S ht (previous146 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(79253356121/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (79253356121/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(47869/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2376 S ht (previous146 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(45296324611/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (45296324611/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(14425006109/15625000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (14425006109/15625000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(81737/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2349 S ht (previous146 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(279809/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (279809/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(20071/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2394 S ht (previous146 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(69253528191/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (69253528191/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(102247/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2350 S ht (previous146 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(142271/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2291 S ht (previous146 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(23747/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2386 S ht (previous146 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(10101/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2377 S ht (previous146 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(5284/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2297 S ht (previous146 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(9511/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2294 S ht (previous146 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(436023/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (436023/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(408273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2371 S ht (previous146 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(1811853237/2500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (1811853237/2500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(36341/50000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (36341/50000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(328069/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2404 S ht (previous146 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(190611/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2380 S ht (previous146 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(367889/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2300 S ht (previous146 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(17079583311/25000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (17079583311/25000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(321623/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2354 S ht (previous146 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(22311/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2262 S ht (previous146 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(223251/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (223251/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(31607/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2387 S ht (previous146 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(124767/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2335 S ht (previous146 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(192097/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2381 S ht (previous146 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),false,(63858289789/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,7) false false [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3])] (63858289789/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(24549/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2285 S ht (previous146 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(4109/10000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2396 S ht (previous146 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,7),true,(98381/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound335 S ht (previous146 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(132677/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound388 S ht (previous146 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(3185568519/6250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (3185568519/6250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(14269/25000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (14269/25000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),true,(35237/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2339 S ht (previous146 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(181889/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2293 S ht (previous146 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(142217/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2340 S ht (previous146 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(58641/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2282 S ht (previous146 hg)

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(193381/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2397 S ht (previous146 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(97342570773/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (97342570773/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(126821/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2385 S ht (previous146 hg)

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(135929/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2336 S ht (previous146 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(20993/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2382 S ht (previous146 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(435771/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2358 S ht (previous146 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),false,(436023/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,7,8) true false [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10])] (436023/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(126229/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2000 S ht (previous146 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(161423/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage146Areas.bound2348 S ht (previous146 hg)

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage147Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),true,(161423/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(126229/500000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),false,(436023/500000)⟩,
    ⟨areaIndex (5,7,8),true,(435771/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(20993/62500)⟩,
    ⟨areaIndex (5,6,7),true,(135929/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(126821/1000000)⟩,
    ⟨areaIndex (4,7,8),false,(97342570773/125000000000)⟩,
    ⟨areaIndex (4,7,8),true,(193381/500000)⟩,
    ⟨areaIndex (4,6,8),true,(58641/200000)⟩,
    ⟨areaIndex (4,6,7),true,(142217/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(181889/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(35237/250000)⟩,
    ⟨areaIndex (3,5,8),false,(14269/25000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(3185568519/6250000000)⟩,
    ⟨areaIndex (2,7,8),true,(132677/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(98381/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(4109/10000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(24549/200000)⟩,
    ⟨areaIndex (2,3,7),false,(63858289789/250000000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,8),true,(192097/500000)⟩,
    ⟨areaIndex (1,5,6),true,(124767/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(31607/200000)⟩,
    ⟨areaIndex (1,4,7),false,(223251/250000)⟩,
    ⟨areaIndex (1,4,6),true,(22311/200000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),true,(321623/1000000)⟩,
    ⟨areaIndex (1,3,8),false,(17079583311/25000000000)⟩,
    ⟨areaIndex (1,3,8),true,(367889/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(190611/500000)⟩,
    ⟨areaIndex (1,2,9),true,(328069/1000000)⟩,
    ⟨areaIndex (1,2,8),false,(36341/50000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(1811853237/2500000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(408273/1000000)⟩,
    ⟨areaIndex (0,7,8),false,(436023/500000)⟩,
    ⟨areaIndex (0,7,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,6,9),true,(9511/62500)⟩,
    ⟨areaIndex (0,6,8),true,(5284/15625)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(10101/25000)⟩,
    ⟨areaIndex (0,4,9),true,(23747/200000)⟩,
    ⟨areaIndex (0,4,8),true,(142271/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(102247/250000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(69253528191/100000000000)⟩,
    ⟨areaIndex (0,3,8),true,(20071/62500)⟩,
    ⟨areaIndex (0,3,7),false,(279809/500000)⟩,
    ⟨areaIndex (0,3,7),true,(81737/250000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),false,(14425006109/15625000000)⟩,
    ⟨areaIndex (0,2,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,2,5),false,(45296324611/62500000000)⟩,
    ⟨areaIndex (0,2,5),true,(47869/125000)⟩,
    ⟨areaIndex (0,2,4),false,(79253356121/100000000000)⟩,
    ⟨areaIndex (0,2,3),true,(156777/500000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(147528023/250000000)⟩,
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
    58],⟨areaIndex (6,7,8),false,(44087/100000)⟩⟩,
    .regular ⟨.polynomial 0,[56,
    60,
    3],⟨areaIndex (0,6,8),false,(131647/250000)⟩⟩,
    .regular ⟨.polynomial 1,[80,
    27,
    73,
    53,
    52],⟨areaIndex (0,2,7),true,(10563/100000)⟩⟩,
    .regular ⟨.polynomial 2,[78,
    30,
    76,
    34,
    73],⟨areaIndex (2,3,5),true,(190473/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[1,
    22,
    60,
    37,
    71],⟨areaIndex (2,7,8),true,(26539/200000)⟩⟩,
    .regular ⟨.polynomial 4,[76,
    23,
    71,
    0,
    60],⟨areaIndex (2,3,8),true,(24551/200000)⟩⟩,
    .regular ⟨.polynomial 5,[79,
    68,
    77,
    70,
    80],⟨areaIndex (0,5,8),true,(150047/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[4,
    65,
    78,
    66,
    62],⟨areaIndex (0,2,6),true,(28713/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,2,6),true,(28713/250000)⟩,
    ⟨areaIndex (0,5,8),true,(150047/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(24551/200000)⟩,
    ⟨areaIndex (2,7,8),true,(26539/200000)⟩,
    ⟨areaIndex (2,3,5),true,(190473/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(10563/100000)⟩,
    ⟨areaIndex (0,6,8),false,(131647/250000)⟩,
    ⟨areaIndex (6,7,8),false,(44087/100000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 7,[76,
    1,
    74,
    68,
    63],⟨areaIndex (0,3,5),true,(41009/200000)⟩⟩,
    .regular ⟨.polynomial 8,[77,
    14,
    69,
    27,
    64],⟨areaIndex (3,5,7),true,(51617/250000)⟩⟩,
    .regular ⟨.polynomial 9,[69,
    16,
    68,
    17,
    9],⟨areaIndex (0,5,6),true,(2189/12500)⟩⟩,
    .regular ⟨.polynomial 10,[37,
    22,
    6,
    24,
    10],⟨areaIndex (2,4,7),true,(129111/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[32,
    18,
    31,
    19,
    11],⟨areaIndex (3,5,6),true,(20433/125000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [57,
    90] ⟨areaIndex (0,3,9),true,(4253/31250)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [26,
    12] ⟨areaIndex (0,4,8),true,(71139/500000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [35,
    47] ⟨areaIndex (2,3,6),true,(52877/500000)⟩]
def state1 : List Endpoint := [⟨areaIndex (2,3,6),true,(52877/500000)⟩,
    ⟨areaIndex (0,4,8),true,(71139/500000)⟩,
    ⟨areaIndex (0,3,9),true,(4253/31250)⟩,
    ⟨areaIndex (3,5,6),true,(20433/125000)⟩,
    ⟨areaIndex (2,4,7),true,(129111/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(2189/12500)⟩,
    ⟨areaIndex (3,5,7),true,(51617/250000)⟩,
    ⟨areaIndex (0,3,5),true,(41009/200000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[93,
    63,
    85,
    92,
    77,
    56,
    39],⟨areaIndex (4,6,9),true,(21461/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[89,
    45,
    6,
    9,
    88,
    44],⟨areaIndex (2,6,8),true,(19253/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[90,
    46,
    7,
    10,
    86,
    51,
    8],⟨areaIndex (3,6,7),true,(70501/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[91,
    47,
    8,
    11,
    82,
    7,
    34],⟨areaIndex (4,6,7),true,(142273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[92,
    48,
    9,
    12,
    76,
    15,
    25],⟨areaIndex (6,7,8),true,(63151/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[19,
    21,
    74,
    78,
    90,
    86],⟨areaIndex (0,3,9),false,(53937/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[20,
    22,
    75,
    79,
    93,
    4],⟨areaIndex (2,8,9),true,(29913/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[21,
    23,
    76,
    80,
    14,
    10,
    44],⟨areaIndex (3,5,9),false,(76019/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,5,9),false,(76019/250000)⟩,
    ⟨areaIndex (2,8,9),true,(29913/200000)⟩,
    ⟨areaIndex (0,3,9),false,(53937/125000)⟩,
    ⟨areaIndex (6,7,8),true,(63151/250000)⟩,
    ⟨areaIndex (4,6,7),true,(142273/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(70501/500000)⟩,
    ⟨areaIndex (2,6,8),true,(19253/125000)⟩,
    ⟨areaIndex (4,6,9),true,(21461/200000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[22,
    24,
    77,
    81,
    92,
    5,
    42],⟨areaIndex (3,7,9),true,(71397/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[23,
    25,
    78,
    82,
    85,
    32,
    29],⟨areaIndex (5,7,9),false,(234331/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[24,
    26,
    79,
    83,
    82,
    5],⟨areaIndex (7,8,9),true,(6679/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[82,
    6,
    85,
    86,
    90,
    12],⟨areaIndex (0,4,6),true,(173777/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[83,
    7,
    86,
    87,
    83],⟨areaIndex (0,6,8),false,(263221/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[84,
    8,
    87,
    88,
    99,
    24],⟨areaIndex (2,6,8),false,(415273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[85,
    3,
    83,
    84,
    85],⟨areaIndex (0,7,9),false,(612071/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    32,
    88,
    90,
    109,
    82,
    80],⟨areaIndex (1,2,6),true,(128717/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,2,6),true,(128717/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(612071/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(415273/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(263221/500000)⟩,
    ⟨areaIndex (0,4,6),true,(173777/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(6679/40000)⟩,
    ⟨areaIndex (5,7,9),false,(234331/500000)⟩,
    ⟨areaIndex (3,7,9),true,(71397/500000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[84,
    60,
    71,
    0,
    78,
    26,
    54],⟨areaIndex (3,6,8),true,(4549/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,2,7,false⟩,[78,
    0,
    69,
    80,
    84,
    66,
    28],⟨areaIndex (2,6,7),true,(98403/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[75,
    14,
    71,
    76,
    78,
    57,
    9],⟨areaIndex (3,6,9),true,(33911/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[59,
    43,
    52,
    58,
    104,
    7,
    93],⟨areaIndex (0,6,9),true,(76237/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[60,
    44,
    53,
    59,
    104,
    99,
    92],⟨areaIndex (0,7,9),true,(408681/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[61,
    45,
    54,
    60,
    85,
    80,
    75],⟨areaIndex (1,5,9),true,(99361/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[62,
    46,
    55,
    61,
    34,
    68,
    65],⟨areaIndex (2,5,9),true,(16879/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[63,
    47,
    56,
    62,
    23,
    68,
    21],⟨areaIndex (2,6,9),true,(106461/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,6,9),true,(106461/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(16879/100000)⟩,
    ⟨areaIndex (1,5,9),true,(99361/500000)⟩,
    ⟨areaIndex (0,7,9),true,(408681/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(76237/500000)⟩,
    ⟨areaIndex (3,6,9),true,(33911/250000)⟩,
    ⟨areaIndex (2,6,7),true,(98403/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(4549/25000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[64,
    48,
    57,
    63,
    27,
    56,
    46],⟨areaIndex (5,6,9),true,(6007/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[65,
    49,
    58,
    64,
    31,
    56,
    46],⟨areaIndex (5,7,9),true,(88123/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[66,
    50,
    59,
    65,
    23,
    22,
    21],⟨areaIndex (6,7,9),true,(161597/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[53,
    16,
    51,
    52,
    107,
    103,
    36],⟨areaIndex (0,5,9),true,(27887/200000)⟩⟩,
    .regular ⟨.polynomial 15,[113,
    36,
    28],⟨areaIndex (0,2,3),true,(156803/500000)⟩⟩,
    .regular ⟨.polynomial 16,[34,
    37,
    73],⟨areaIndex (0,2,5),true,(95743/250000)⟩⟩,
    .regular ⟨.polynomial 17,[115,
    105,
    27],⟨areaIndex (0,3,7),true,(163501/500000)⟩⟩,
    .regular ⟨.polynomial 18,[100,
    33,
    64],⟨areaIndex (0,3,8),true,(20131/62500)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,3,8),true,(20131/62500)⟩,
    ⟨areaIndex (0,3,7),true,(163501/500000)⟩,
    ⟨areaIndex (0,2,5),true,(95743/250000)⟩,
    ⟨areaIndex (0,2,3),true,(156803/500000)⟩,
    ⟨areaIndex (0,5,9),true,(27887/200000)⟩,
    ⟨areaIndex (6,7,9),true,(161597/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(88123/500000)⟩,
    ⟨areaIndex (5,6,9),true,(6007/40000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 19,[20,
    107,
    28],⟨areaIndex (0,4,7),true,(8181/20000)⟩⟩,
    .regular ⟨.polynomial 20,[38,
    108,
    56],⟨areaIndex (0,5,7),true,(404049/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[103,
    14,
    50],⟨areaIndex (0,6,8),true,(169237/500000)⟩⟩,
    .regular ⟨.polynomial 22,[19,
    86,
    11],⟨areaIndex (1,2,9),true,(164089/500000)⟩⟩,
    .regular ⟨.polynomial 23,[91,
    99,
    39],⟨areaIndex (1,3,5),true,(381231/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[100,
    89,
    20],⟨areaIndex (1,3,8),true,(9199/25000)⟩⟩,
    .regular ⟨.polynomial 25,[101,
    89,
    19],⟨areaIndex (1,3,9),true,(80411/250000)⟩⟩,
    .regular ⟨.polynomial 26,[89,
    17,
    58],⟨areaIndex (1,5,8),true,(192361/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,5,8),true,(192361/500000)⟩,
    ⟨areaIndex (1,3,9),true,(80411/250000)⟩,
    ⟨areaIndex (1,3,8),true,(9199/25000)⟩,
    ⟨areaIndex (1,3,5),true,(381231/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(164089/500000)⟩,
    ⟨areaIndex (0,6,8),true,(169237/500000)⟩,
    ⟨areaIndex (0,5,7),true,(404049/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(8181/20000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 27,[33,
    17,
    59],⟨areaIndex (2,5,8),true,(82271/200000)⟩⟩,
    .regular ⟨.polynomial 28,[65,
    40,
    57],⟨areaIndex (4,6,8),true,(58661/200000)⟩⟩,
    .regular ⟨.polynomial 29,[66,
    67,
    31],⟨areaIndex (4,7,8),true,(96699/250000)⟩⟩,
    .regular ⟨.polynomial 30,[62,
    18,
    59],⟨areaIndex (5,6,8),true,(13447/40000)⟩⟩,
    .regular ⟨.polynomial 31,[63,
    18,
    33],⟨areaIndex (5,7,8),true,(436221/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[116,
    120,
    10],⟨areaIndex (6,7,8),false,(110143/250000)⟩⟩,
    .regular ⟨.polynomial 1,[140,
    57,
    133,
    113,
    112],⟨areaIndex (0,2,7),true,(3301/31250)⟩⟩,
    .regular ⟨.polynomial 2,[18,
    6,
    17,
    57,
    133],⟨areaIndex (2,3,5),true,(190657/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,5),true,(190657/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(3301/31250)⟩,
    ⟨areaIndex (6,7,8),false,(110143/250000)⟩,
    ⟨areaIndex (5,7,8),true,(436221/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(13447/40000)⟩,
    ⟨areaIndex (4,7,8),true,(96699/250000)⟩,
    ⟨areaIndex (4,6,8),true,(58661/200000)⟩,
    ⟨areaIndex (2,5,8),true,(82271/200000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 4,[135,
    82,
    16,
    59,
    119],⟨areaIndex (2,3,8),true,(122901/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[19,
    50,
    136,
    129,
    139],⟨areaIndex (0,5,8),true,(75027/500000)⟩⟩,
    .regular ⟨.polynomial 6,[3,
    15,
    137,
    125,
    121],⟨areaIndex (0,2,6),true,(114889/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[128,
    42,
    30,
    90,
    45],⟨areaIndex (4,7,9),true,(1019/8000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    2,
    20,
    18,
    123],⟨areaIndex (0,3,5),true,(41101/200000)⟩⟩,
    .regular ⟨.polynomial 8,[22,
    8,
    19,
    87,
    124],⟨areaIndex (3,5,7),true,(41333/200000)⟩⟩,
    .regular ⟨.polynomial 33,[26,
    2,
    33,
    84,
    44],⟨areaIndex (0,4,9),true,(118993/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[130,
    11,
    20,
    78,
    9],⟨areaIndex (0,5,6),true,(175391/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,5,6),true,(175391/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(118993/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(41333/200000)⟩,
    ⟨areaIndex (0,3,5),true,(41101/200000)⟩,
    ⟨areaIndex (4,7,9),true,(1019/8000)⟩,
    ⟨areaIndex (0,2,6),true,(114889/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(75027/500000)⟩,
    ⟨areaIndex (2,3,8),true,(122901/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 34,[40,
    14,
    108,
    101,
    42],⟨areaIndex (1,4,6),true,(111739/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[41,
    13,
    109,
    101,
    43],⟨areaIndex (1,5,6),true,(125027/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[19,
    88,
    36,
    97,
    50],⟨areaIndex (1,4,9),true,(159151/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[41,
    16,
    70,
    55,
    13],⟨areaIndex (2,4,7),true,(64621/500000)⟩⟩,
    .regular ⟨.polynomial 37,[104,
    55,
    42,
    16,
    46],⟨areaIndex (5,6,7),true,(13623/100000)⟩⟩,
    .regular ⟨.polynomial 11,[58,
    17,
    44,
    0,
    15],⟨areaIndex (3,5,6),true,(81927/500000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [23,
    155] ⟨areaIndex (0,3,9),true,(27221/200000)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [21,
    50] ⟨areaIndex (0,4,8),true,(4449/31250)⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,8),true,(4449/31250)⟩,
    ⟨areaIndex (0,3,9),true,(27221/200000)⟩,
    ⟨areaIndex (3,5,6),true,(81927/500000)⟩,
    ⟨areaIndex (5,6,7),true,(13623/100000)⟩,
    ⟨areaIndex (2,4,7),true,(64621/500000)⟩,
    ⟨areaIndex (1,4,9),true,(159151/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(125027/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(111739/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [61,
    112] ⟨areaIndex (2,3,6),true,(21159/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[158,
    128,
    150,
    157,
    10,
    6,
    104],⟨areaIndex (4,6,9),true,(107521/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[154,
    110,
    10,
    15,
    153,
    25],⟨areaIndex (2,6,8),true,(154117/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[155,
    111,
    11,
    16,
    36,
    116,
    13],⟨areaIndex (3,6,7),true,(70523/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[156,
    112,
    12,
    17,
    35,
    8,
    99],⟨areaIndex (4,6,7),true,(71163/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[157,
    113,
    13,
    18,
    141,
    80,
    24],⟨areaIndex (6,7,8),true,(252691/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[57,
    86,
    139,
    50,
    155,
    151],⟨areaIndex (0,3,9),false,(431423/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[58,
    87,
    140,
    51,
    158,
    4],⟨areaIndex (2,8,9),true,(149623/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (2,8,9),true,(149623/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(431423/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(252691/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(71163/500000)⟩,
    ⟨areaIndex (3,6,7),true,(70523/500000)⟩,
    ⟨areaIndex (2,6,8),true,(154117/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(107521/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(21159/200000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[59,
    88,
    141,
    52,
    19,
    10,
    109],⟨areaIndex (3,5,9),false,(75963/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[60,
    89,
    142,
    53,
    42,
    5,
    107],⟨areaIndex (3,7,9),true,(5713/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[61,
    90,
    143,
    54,
    40,
    13,
    94],⟨areaIndex (5,7,9),false,(93699/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[62,
    91,
    144,
    55,
    147,
    5],⟨areaIndex (7,8,9),true,(167037/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[147,
    6,
    41,
    151,
    43,
    12],⟨areaIndex (0,4,6),true,(3479/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[148,
    7,
    42,
    152,
    148],⟨areaIndex (0,6,8),false,(105271/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[149,
    8,
    43,
    153,
    164,
    89],⟨areaIndex (2,6,8),false,(414913/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[150,
    3,
    148,
    58,
    150],⟨areaIndex (0,7,9),false,(612009/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,7,9),false,(612009/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(414913/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(105271/200000)⟩,
    ⟨areaIndex (0,4,6),true,(3479/20000)⟩,
    ⟨areaIndex (7,8,9),true,(167037/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(93699/200000)⟩,
    ⟨areaIndex (3,7,9),true,(5713/40000)⟩,
    ⟨areaIndex (3,5,9),false,(75963/250000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    53,
    60,
    155,
    174,
    147,
    44],⟨areaIndex (1,2,6),true,(128737/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[149,
    125,
    23,
    0,
    43,
    32,
    119],⟨areaIndex (3,6,8),true,(7283/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[139,
    13,
    135,
    25,
    43,
    121,
    8],⟨areaIndex (3,6,9),true,(5427/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[123,
    107,
    116,
    122,
    168,
    6,
    48],⟨areaIndex (0,6,9),true,(1907/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[124,
    108,
    117,
    123,
    53,
    51,
    156],⟨areaIndex (0,7,9),true,(204363/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[125,
    109,
    118,
    124,
    48,
    144,
    45],⟨areaIndex (1,5,9),true,(9941/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[126,
    110,
    119,
    125,
    38,
    132,
    45],⟨areaIndex (2,5,9),true,(168907/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[127,
    111,
    120,
    126,
    22,
    132,
    20],⟨areaIndex (2,6,9),true,(53243/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (2,6,9),true,(53243/500000)⟩,
    ⟨areaIndex (2,5,9),true,(168907/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(9941/50000)⟩,
    ⟨areaIndex (0,7,9),true,(204363/500000)⟩,
    ⟨areaIndex (0,6,9),true,(1907/12500)⟩,
    ⟨areaIndex (3,6,9),true,(5427/40000)⟩,
    ⟨areaIndex (3,6,8),true,(7283/40000)⟩,
    ⟨areaIndex (1,2,6),true,(128737/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[128,
    112,
    121,
    127,
    26,
    120,
    44],⟨areaIndex (5,6,9),true,(75149/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[129,
    113,
    122,
    128,
    35,
    120,
    44],⟨areaIndex (5,7,9),true,(35273/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[130,
    114,
    123,
    129,
    22,
    21,
    20],⟨areaIndex (6,7,9),true,(3233/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[117,
    15,
    115,
    39,
    171,
    57,
    41],⟨areaIndex (0,5,9),true,(69739/500000)⟩⟩,
    .regular ⟨.polynomial 15,[177,
    41,
    27],⟨areaIndex (0,2,3),true,(78421/250000)⟩⟩,
    .regular ⟨.polynomial 16,[37,
    42,
    137],⟨areaIndex (0,2,5),true,(4791/12500)⟩⟩,
    .regular ⟨.polynomial 17,[179,
    169,
    26],⟨areaIndex (0,3,7),true,(163523/500000)⟩⟩,
    .regular ⟨.polynomial 18,[164,
    32,
    128],⟨areaIndex (0,3,8),true,(64421/200000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,8),true,(64421/200000)⟩,
    ⟨areaIndex (0,3,7),true,(163523/500000)⟩,
    ⟨areaIndex (0,2,5),true,(4791/12500)⟩,
    ⟨areaIndex (0,2,3),true,(78421/250000)⟩,
    ⟨areaIndex (0,5,9),true,(69739/500000)⟩,
    ⟨areaIndex (6,7,9),true,(3233/20000)⟩,
    ⟨areaIndex (5,7,9),true,(35273/200000)⟩,
    ⟨areaIndex (5,6,9),true,(75149/500000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 19,[19,
    171,
    27],⟨areaIndex (0,4,7),true,(102319/250000)⟩⟩,
    .regular ⟨.polynomial 20,[41,
    172,
    36],⟨areaIndex (0,5,7),true,(404621/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[167,
    14,
    114],⟨areaIndex (0,6,8),true,(1058/3125)⟩⟩,
    .regular ⟨.polynomial 22,[18,
    150,
    11],⟨areaIndex (1,2,9),true,(328223/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[42,
    163,
    38],⟨areaIndex (1,3,5),true,(381881/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[164,
    153,
    19],⟨areaIndex (1,3,8),true,(14723/40000)⟩⟩,
    .regular ⟨.polynomial 25,[165,
    153,
    19],⟨areaIndex (1,3,9),true,(12867/40000)⟩⟩,
    .regular ⟨.polynomial 26,[153,
    17,
    122],⟨areaIndex (1,5,8),true,(19241/50000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,5,8),true,(19241/50000)⟩,
    ⟨areaIndex (1,3,9),true,(12867/40000)⟩,
    ⟨areaIndex (1,3,8),true,(14723/40000)⟩,
    ⟨areaIndex (1,3,5),true,(381881/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(328223/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(1058/3125)⟩,
    ⟨areaIndex (0,5,7),true,(404621/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(102319/250000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 27,[32,
    17,
    123],⟨areaIndex (2,5,8),true,(41153/100000)⟩⟩,
    .regular ⟨.polynomial 28,[129,
    39,
    121],⟨areaIndex (4,6,8),true,(293521/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[130,
    54,
    30],⟨areaIndex (4,7,8),true,(96853/250000)⟩⟩,
    .regular ⟨.polynomial 30,[126,
    18,
    123],⟨areaIndex (5,6,8),true,(168149/500000)⟩⟩,
    .regular ⟨.polynomial 31,[127,
    18,
    32],⟨areaIndex (5,7,8),true,(218201/500000)⟩⟩,
    .regular ⟨.polynomial 0,[180,
    184,
    10],⟨areaIndex (6,7,8),false,(220243/500000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    61,
    196],⟨areaIndex (2,3,5),true,(190853/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[198,
    145,
    15,
    122,
    182],⟨areaIndex (2,3,8),true,(61451/500000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,3,8),true,(61451/500000)⟩,
    ⟨areaIndex (2,3,5),true,(190853/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(220243/500000)⟩,
    ⟨areaIndex (5,7,8),true,(218201/500000)⟩,
    ⟨areaIndex (5,6,8),true,(168149/500000)⟩,
    ⟨areaIndex (4,7,8),true,(96853/250000)⟩,
    ⟨areaIndex (4,6,8),true,(293521/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(41153/100000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 5,[18,
    48,
    199,
    192,
    202],⟨areaIndex (0,5,8),true,(150153/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[66,
    14,
    200,
    188,
    184],⟨areaIndex (0,2,6),true,(114899/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[59,
    40,
    29,
    153,
    43],⟨areaIndex (4,7,9),true,(51/400)⟩⟩,
    .regular ⟨.polynomial 7,[20,
    2,
    19,
    17,
    186],⟨areaIndex (0,3,5),true,(41153/200000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    7,
    18,
    150,
    187],⟨areaIndex (3,5,7),true,(6463/31250)⟩⟩,
    .regular ⟨.polynomial 33,[25,
    2,
    32,
    147,
    42],⟨areaIndex (0,4,9),true,(59547/500000)⟩⟩,
    .regular ⟨.polynomial 9,[193,
    10,
    19,
    57,
    8],⟨areaIndex (0,5,6),true,(175709/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[38,
    13,
    171,
    164,
    40],⟨areaIndex (1,4,6),true,(111917/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,4,6),true,(111917/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(175709/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(59547/500000)⟩,
    ⟨areaIndex (3,5,7),true,(6463/31250)⟩,
    ⟨areaIndex (0,3,5),true,(41153/200000)⟩,
    ⟨areaIndex (4,7,9),true,(51/400)⟩,
    ⟨areaIndex (0,2,6),true,(114899/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(150153/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 35,[39,
    12,
    172,
    164,
    41],⟨areaIndex (1,5,6),true,(12519/100000)⟩⟩,
    .regular ⟨.polynomial 36,[18,
    151,
    35,
    160,
    48],⟨areaIndex (1,4,9),true,(159307/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[104,
    15,
    133,
    53,
    12],⟨areaIndex (2,4,7),true,(129421/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[167,
    53,
    105,
    15,
    44],⟨areaIndex (5,6,7),true,(136397/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[56,
    16,
    42,
    0,
    14],⟨areaIndex (3,5,6),true,(5127/31250)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [22,
    218] ⟨areaIndex (0,3,9),true,(68059/500000)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [20,
    48] ⟨areaIndex (0,4,8),true,(71249/500000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [59,
    175] ⟨areaIndex (2,3,6),true,(26457/250000)⟩]
def state17 : List Endpoint := [⟨areaIndex (2,3,6),true,(26457/250000)⟩,
    ⟨areaIndex (0,4,8),true,(71249/500000)⟩,
    ⟨areaIndex (0,3,9),true,(68059/500000)⟩,
    ⟨areaIndex (3,5,6),true,(5127/31250)⟩,
    ⟨areaIndex (5,6,7),true,(136397/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(129421/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(159307/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(12519/100000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[221,
    191,
    213,
    220,
    10,
    6,
    167],⟨areaIndex (4,6,9),true,(53781/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[217,
    173,
    10,
    15,
    216,
    24],⟨areaIndex (2,6,8),true,(3083/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[218,
    174,
    11,
    16,
    35,
    179,
    13],⟨areaIndex (3,6,7),true,(141077/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[219,
    175,
    12,
    17,
    34,
    8,
    162],⟨areaIndex (4,6,7),true,(28483/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[220,
    176,
    13,
    18,
    204,
    143,
    23],⟨areaIndex (6,7,8),true,(63181/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[55,
    149,
    202,
    49,
    218,
    214],⟨areaIndex (0,3,9),false,(21569/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[56,
    150,
    203,
    50,
    221,
    4],⟨areaIndex (2,8,9),true,(149653/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[57,
    151,
    204,
    51,
    19,
    10,
    172],⟨areaIndex (3,5,9),false,(12149/40000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,5,9),false,(12149/40000)⟩,
    ⟨areaIndex (2,8,9),true,(149653/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(21569/50000)⟩,
    ⟨areaIndex (6,7,8),true,(63181/250000)⟩,
    ⟨areaIndex (4,6,7),true,(28483/200000)⟩,
    ⟨areaIndex (3,6,7),true,(141077/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(3083/20000)⟩,
    ⟨areaIndex (4,6,9),true,(53781/500000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[58,
    152,
    205,
    52,
    41,
    5,
    170],⟨areaIndex (3,7,9),true,(142847/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[59,
    153,
    206,
    53,
    39,
    13,
    157],⟨areaIndex (5,7,9),false,(234149/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[60,
    154,
    207,
    54,
    210,
    5],⟨areaIndex (7,8,9),true,(16707/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[210,
    6,
    40,
    214,
    42,
    12],⟨areaIndex (0,4,6),true,(43523/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[211,
    7,
    41,
    215,
    211],⟨areaIndex (0,6,8),false,(263161/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[212,
    8,
    42,
    216,
    227,
    152],⟨areaIndex (2,6,8),false,(51851/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[213,
    3,
    211,
    57,
    213],⟨areaIndex (0,7,9),false,(76497/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    52,
    59,
    218,
    237,
    210,
    43],⟨areaIndex (1,2,6),true,(64373/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,2,6),true,(64373/500000)⟩,
    ⟨areaIndex (0,7,9),false,(76497/125000)⟩,
    ⟨areaIndex (2,6,8),false,(51851/125000)⟩,
    ⟨areaIndex (0,6,8),false,(263161/500000)⟩,
    ⟨areaIndex (0,4,6),true,(43523/250000)⟩,
    ⟨areaIndex (7,8,9),true,(16707/100000)⟩,
    ⟨areaIndex (5,7,9),false,(234149/500000)⟩,
    ⟨areaIndex (3,7,9),true,(142847/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[212,
    188,
    23,
    0,
    42,
    32,
    182],⟨areaIndex (3,6,8),true,(45523/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[202,
    13,
    198,
    25,
    42,
    184,
    8],⟨areaIndex (3,6,9),true,(27143/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[186,
    170,
    179,
    185,
    231,
    6,
    47],⟨areaIndex (0,6,9),true,(76301/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[187,
    171,
    180,
    186,
    52,
    50,
    219],⟨areaIndex (0,7,9),true,(81759/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[188,
    172,
    181,
    187,
    47,
    207,
    44],⟨areaIndex (1,5,9),true,(49739/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[189,
    173,
    182,
    188,
    38,
    195,
    44],⟨areaIndex (2,5,9),true,(84487/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[190,
    174,
    183,
    189,
    22,
    195,
    20],⟨areaIndex (2,6,9),true,(53249/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[191,
    175,
    184,
    190,
    26,
    183,
    43],⟨areaIndex (5,6,9),true,(150359/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (5,6,9),true,(150359/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(53249/500000)⟩,
    ⟨areaIndex (2,5,9),true,(84487/500000)⟩,
    ⟨areaIndex (1,5,9),true,(49739/250000)⟩,
    ⟨areaIndex (0,7,9),true,(81759/200000)⟩,
    ⟨areaIndex (0,6,9),true,(76301/500000)⟩,
    ⟨areaIndex (3,6,9),true,(27143/200000)⟩,
    ⟨areaIndex (3,6,8),true,(45523/250000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[192,
    176,
    185,
    191,
    35,
    183,
    43],⟨areaIndex (5,7,9),true,(7057/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[193,
    177,
    186,
    192,
    22,
    21,
    20],⟨areaIndex (6,7,9),true,(40423/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[180,
    15,
    178,
    39,
    234,
    56,
    41],⟨areaIndex (0,5,9),true,(34893/250000)⟩⟩,
    .regular ⟨.polynomial 15,[240,
    41,
    27],⟨areaIndex (0,2,3),true,(313727/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[37,
    42,
    200],⟨areaIndex (0,2,5),true,(47951/125000)⟩⟩,
    .regular ⟨.polynomial 17,[242,
    232,
    26],⟨areaIndex (0,3,7),true,(327077/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[227,
    32,
    191],⟨areaIndex (0,3,8),true,(161059/500000)⟩⟩,
    .regular ⟨.polynomial 19,[19,
    234,
    27],⟨areaIndex (0,4,7),true,(409507/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,4,7),true,(409507/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(161059/500000)⟩,
    ⟨areaIndex (0,3,7),true,(327077/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(47951/125000)⟩,
    ⟨areaIndex (0,2,3),true,(313727/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(34893/250000)⟩,
    ⟨areaIndex (6,7,9),true,(40423/250000)⟩,
    ⟨areaIndex (5,7,9),true,(7057/40000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 20,[41,
    235,
    36],⟨areaIndex (0,5,7),true,(202553/500000)⟩⟩,
    .regular ⟨.polynomial 21,[230,
    14,
    177],⟨areaIndex (0,6,8),true,(169301/500000)⟩⟩,
    .regular ⟨.polynomial 22,[18,
    213,
    11],⟨areaIndex (1,2,9),true,(82061/250000)⟩⟩,
    .regular ⟨.polynomial 23,[42,
    226,
    38],⟨areaIndex (1,3,5),true,(191127/500000)⟩⟩,
    .regular ⟨.polynomial 24,[227,
    216,
    19],⟨areaIndex (1,3,8),true,(92023/250000)⟩⟩,
    .regular ⟨.polynomial 25,[228,
    216,
    19],⟨areaIndex (1,3,9),true,(64343/200000)⟩⟩,
    .regular ⟨.polynomial 26,[216,
    17,
    185],⟨areaIndex (1,5,8),true,(96239/250000)⟩⟩,
    .regular ⟨.polynomial 27,[32,
    17,
    186],⟨areaIndex (2,5,8),true,(411627/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,5,8),true,(411627/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(96239/250000)⟩,
    ⟨areaIndex (1,3,9),true,(64343/200000)⟩,
    ⟨areaIndex (1,3,8),true,(92023/250000)⟩,
    ⟨areaIndex (1,3,5),true,(191127/500000)⟩,
    ⟨areaIndex (1,2,9),true,(82061/250000)⟩,
    ⟨areaIndex (0,6,8),true,(169301/500000)⟩,
    ⟨areaIndex (0,5,7),true,(202553/500000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 28,[192,
    39,
    184],⟨areaIndex (4,6,8),true,(146781/500000)⟩⟩,
    .regular ⟨.polynomial 29,[193,
    54,
    30],⟨areaIndex (4,7,8),true,(38757/100000)⟩⟩,
    .regular ⟨.polynomial 30,[189,
    18,
    186],⟨areaIndex (5,6,8),true,(336359/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[190,
    18,
    32],⟨areaIndex (5,7,8),true,(87299/200000)⟩⟩,
    .regular ⟨.polynomial 0,[243,
    247,
    10],⟨areaIndex (6,7,8),false,(110111/250000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    61,
    259],⟨areaIndex (2,3,5),true,(190949/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[261,
    208,
    15,
    185,
    245],⟨areaIndex (2,3,8),true,(15363/125000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    48,
    262,
    255,
    265],⟨areaIndex (0,5,8),true,(6011/40000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,5,8),true,(6011/40000)⟩,
    ⟨areaIndex (2,3,8),true,(15363/125000)⟩,
    ⟨areaIndex (2,3,5),true,(190949/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(110111/250000)⟩,
    ⟨areaIndex (5,7,8),true,(87299/200000)⟩,
    ⟨areaIndex (5,6,8),true,(336359/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(38757/100000)⟩,
    ⟨areaIndex (4,6,8),true,(146781/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 6,[129,
    14,
    263,
    251,
    247],⟨areaIndex (0,2,6),true,(14363/125000)⟩⟩,
    .regular ⟨.polynomial 32,[59,
    40,
    29,
    216,
    43],⟨areaIndex (4,7,9),true,(127567/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[20,
    2,
    19,
    17,
    249],⟨areaIndex (0,3,5),true,(103001/500000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    7,
    18,
    213,
    250],⟨areaIndex (3,5,7),true,(103459/500000)⟩⟩,
    .regular ⟨.polynomial 33,[25,
    2,
    32,
    210,
    42],⟨areaIndex (0,4,9),true,(119203/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[256,
    10,
    19,
    57,
    8],⟨areaIndex (0,5,6),true,(4397/25000)⟩⟩,
    .regular ⟨.polynomial 34,[38,
    13,
    234,
    227,
    40],⟨areaIndex (1,4,6),true,(27991/250000)⟩⟩,
    .regular ⟨.polynomial 35,[39,
    12,
    235,
    227,
    41],⟨areaIndex (1,5,6),true,(1957/15625)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,5,6),true,(1957/15625)⟩,
    ⟨areaIndex (1,4,6),true,(27991/250000)⟩,
    ⟨areaIndex (0,5,6),true,(4397/25000)⟩,
    ⟨areaIndex (0,4,9),true,(119203/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(103459/500000)⟩,
    ⟨areaIndex (0,3,5),true,(103001/500000)⟩,
    ⟨areaIndex (4,7,9),true,(127567/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(14363/125000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 36,[18,
    214,
    35,
    223,
    48],⟨areaIndex (1,4,9),true,(39857/250000)⟩⟩,
    .regular ⟨.polynomial 10,[167,
    15,
    196,
    53,
    12],⟨areaIndex (2,4,7),true,(16187/125000)⟩⟩,
    .regular ⟨.polynomial 37,[230,
    53,
    168,
    15,
    44],⟨areaIndex (5,6,7),true,(136453/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[56,
    16,
    42,
    0,
    14],⟨areaIndex (3,5,6),true,(164151/1000000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [22,
    281] ⟨areaIndex (0,3,9),true,(27227/200000)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [20,
    48] ⟨areaIndex (0,4,8),true,(142527/1000000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [59,
    238] ⟨areaIndex (2,3,6),true,(105851/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[284,
    254,
    276,
    283,
    10,
    6,
    230],⟨areaIndex (4,6,9),true,(53799/500000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,6,9),true,(53799/500000)⟩,
    ⟨areaIndex (2,3,6),true,(105851/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(142527/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(27227/200000)⟩,
    ⟨areaIndex (3,5,6),true,(164151/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(136453/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(16187/125000)⟩,
    ⟨areaIndex (1,4,9),true,(39857/250000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[280,
    236,
    10,
    15,
    279,
    24],⟨areaIndex (2,6,8),true,(154169/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[281,
    237,
    11,
    16,
    35,
    242,
    13],⟨areaIndex (3,6,7),true,(70549/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[282,
    238,
    12,
    17,
    34,
    8,
    225],⟨areaIndex (4,6,7),true,(142471/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[283,
    239,
    13,
    18,
    267,
    206,
    23],⟨areaIndex (6,7,8),true,(12637/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[55,
    212,
    265,
    49,
    281,
    277],⟨areaIndex (0,3,9),false,(107841/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[56,
    213,
    266,
    50,
    284,
    4],⟨areaIndex (2,8,9),true,(74833/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[57,
    214,
    267,
    51,
    19,
    10,
    235],⟨areaIndex (3,5,9),false,(303651/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[58,
    215,
    268,
    52,
    41,
    5,
    233],⟨areaIndex (3,7,9),true,(142859/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,7,9),true,(142859/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(303651/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(74833/500000)⟩,
    ⟨areaIndex (0,3,9),false,(107841/250000)⟩,
    ⟨areaIndex (6,7,8),true,(12637/50000)⟩,
    ⟨areaIndex (4,6,7),true,(142471/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(70549/500000)⟩,
    ⟨areaIndex (2,6,8),true,(154169/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[59,
    216,
    269,
    53,
    39,
    13,
    220],⟨areaIndex (5,7,9),false,(468177/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[60,
    217,
    270,
    54,
    273,
    5],⟨areaIndex (7,8,9),true,(167083/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[273,
    6,
    40,
    277,
    42,
    12],⟨areaIndex (0,4,6),true,(34841/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[274,
    7,
    41,
    278,
    274],⟨areaIndex (0,6,8),false,(263153/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[275,
    8,
    42,
    279,
    290,
    215],⟨areaIndex (2,6,8),false,(207379/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[276,
    3,
    274,
    57,
    276],⟨areaIndex (0,7,9),false,(611963/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    52,
    59,
    281,
    300,
    273,
    43],⟨areaIndex (1,2,6),true,(103/800)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[275,
    251,
    23,
    0,
    42,
    32,
    245],⟨areaIndex (3,6,8),true,(182097/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,6,8),true,(182097/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(103/800)⟩,
    ⟨areaIndex (0,7,9),false,(611963/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(207379/500000)⟩,
    ⟨areaIndex (0,6,8),false,(263153/500000)⟩,
    ⟨areaIndex (0,4,6),true,(34841/200000)⟩,
    ⟨areaIndex (7,8,9),true,(167083/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(468177/1000000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[265,
    13,
    261,
    25,
    42,
    247,
    8],⟨areaIndex (3,6,9),true,(6787/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[249,
    233,
    242,
    248,
    294,
    6,
    47],⟨areaIndex (0,6,9),true,(15263/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[250,
    234,
    243,
    249,
    52,
    50,
    282],⟨areaIndex (0,7,9),true,(408857/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[251,
    235,
    244,
    250,
    47,
    270,
    44],⟨areaIndex (1,5,9),true,(199049/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[252,
    236,
    245,
    251,
    38,
    258,
    44],⟨areaIndex (2,5,9),true,(169009/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[253,
    237,
    246,
    252,
    22,
    258,
    20],⟨areaIndex (2,6,9),true,(21301/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[254,
    238,
    247,
    253,
    26,
    246,
    43],⟨areaIndex (5,6,9),true,(75193/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[255,
    239,
    248,
    254,
    35,
    246,
    43],⟨areaIndex (5,7,9),true,(176461/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (5,7,9),true,(176461/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(75193/500000)⟩,
    ⟨areaIndex (2,6,9),true,(21301/200000)⟩,
    ⟨areaIndex (2,5,9),true,(169009/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(199049/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(408857/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(15263/100000)⟩,
    ⟨areaIndex (3,6,9),true,(6787/50000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[256,
    240,
    249,
    255,
    22,
    21,
    20],⟨areaIndex (6,7,9),true,(161719/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[243,
    15,
    241,
    39,
    297,
    56,
    41],⟨areaIndex (0,5,9),true,(27931/200000)⟩⟩,
    .regular ⟨.polynomial 15,[303,
    41,
    27],⟨areaIndex (0,2,3),true,(62751/200000)⟩⟩,
    .regular ⟨.polynomial 16,[37,
    42,
    263],⟨areaIndex (0,2,5),true,(47973/125000)⟩⟩,
    .regular ⟨.polynomial 17,[305,
    295,
    26],⟨areaIndex (0,3,7),true,(163549/500000)⟩⟩,
    .regular ⟨.polynomial 18,[290,
    32,
    254],⟨areaIndex (0,3,8),true,(64427/200000)⟩⟩,
    .regular ⟨.polynomial 19,[19,
    297,
    27],⟨areaIndex (0,4,7),true,(102419/250000)⟩⟩,
    .regular ⟨.polynomial 20,[41,
    298,
    36],⟨areaIndex (0,5,7),true,(405333/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,5,7),true,(405333/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(102419/250000)⟩,
    ⟨areaIndex (0,3,8),true,(64427/200000)⟩,
    ⟨areaIndex (0,3,7),true,(163549/500000)⟩,
    ⟨areaIndex (0,2,5),true,(47973/125000)⟩,
    ⟨areaIndex (0,2,3),true,(62751/200000)⟩,
    ⟨areaIndex (0,5,9),true,(27931/200000)⟩,
    ⟨areaIndex (6,7,9),true,(161719/1000000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 21,[293,
    14,
    240],⟨areaIndex (0,6,8),true,(33863/100000)⟩⟩,
    .regular ⟨.polynomial 22,[18,
    276,
    11],⟨areaIndex (1,2,9),true,(65651/200000)⟩⟩,
    .regular ⟨.polynomial 23,[42,
    289,
    38],⟨areaIndex (1,3,5),true,(382399/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[290,
    279,
    19],⟨areaIndex (1,3,8),true,(368097/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[291,
    279,
    19],⟨areaIndex (1,3,9),true,(16087/50000)⟩⟩,
    .regular ⟨.polynomial 26,[279,
    17,
    248],⟨areaIndex (1,5,8),true,(385049/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[32,
    17,
    249],⟨areaIndex (2,5,8),true,(16467/40000)⟩⟩,
    .regular ⟨.polynomial 28,[255,
    39,
    247],⟨areaIndex (4,6,8),true,(146799/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,6,8),true,(146799/500000)⟩,
    ⟨areaIndex (2,5,8),true,(16467/40000)⟩,
    ⟨areaIndex (1,5,8),true,(385049/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(16087/50000)⟩,
    ⟨areaIndex (1,3,8),true,(368097/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(382399/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(65651/200000)⟩,
    ⟨areaIndex (0,6,8),true,(33863/100000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 29,[256,
    54,
    30],⟨areaIndex (4,7,8),true,(7753/20000)⟩⟩,
    .regular ⟨.polynomial 30,[252,
    18,
    249],⟨areaIndex (5,6,8),true,(168193/500000)⟩⟩,
    .regular ⟨.polynomial 31,[253,
    18,
    32],⟨areaIndex (5,7,8),true,(6821/15625)⟩⟩,
    .regular ⟨.polynomial 0,[306,
    310,
    10],⟨areaIndex (6,7,8),false,(13763/31250)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    61,
    322],⟨areaIndex (2,3,5),true,(95501/500000)⟩⟩,
    .regular ⟨.polynomial 4,[324,
    271,
    15,
    248,
    308],⟨areaIndex (2,3,8),true,(122907/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    48,
    325,
    318,
    328],⟨areaIndex (0,5,8),true,(150321/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[62,
    8,
    326,
    283,
    327],⟨areaIndex (2,6,8),true,(2409/15625)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,6,8),true,(2409/15625)⟩,
    ⟨areaIndex (0,5,8),true,(150321/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(122907/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(95501/500000)⟩,
    ⟨areaIndex (6,7,8),false,(13763/31250)⟩,
    ⟨areaIndex (5,7,8),true,(6821/15625)⟩,
    ⟨areaIndex (5,6,8),true,(168193/500000)⟩,
    ⟨areaIndex (4,7,8),true,(7753/20000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 6,[193,
    15,
    327,
    315,
    311],⟨areaIndex (0,2,6),true,(28727/250000)⟩⟩,
    .regular ⟨.polynomial 39,[328,
    257,
    310,
    1,
    37],⟨areaIndex (2,8,9),true,(18709/125000)⟩⟩,
    .regular ⟨.polynomial 32,[61,
    42,
    31,
    281,
    45],⟨areaIndex (4,7,9),true,(1021/8000)⟩⟩,
    .regular ⟨.polynomial 7,[22,
    4,
    21,
    19,
    314],⟨areaIndex (0,3,5),true,(103057/500000)⟩⟩,
    .regular ⟨.polynomial 8,[23,
    9,
    20,
    278,
    315],⟨areaIndex (3,5,7),true,(206971/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[27,
    2,
    34,
    275,
    44],⟨areaIndex (0,4,9),true,(59643/500000)⟩⟩,
    .regular ⟨.polynomial 9,[321,
    12,
    21,
    59,
    10],⟨areaIndex (0,5,6),true,(175949/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[40,
    15,
    299,
    292,
    42],⟨areaIndex (1,4,6),true,(13999/125000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (1,4,6),true,(13999/125000)⟩,
    ⟨areaIndex (0,5,6),true,(175949/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(59643/500000)⟩,
    ⟨areaIndex (3,5,7),true,(206971/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(103057/500000)⟩,
    ⟨areaIndex (4,7,9),true,(1021/8000)⟩,
    ⟨areaIndex (2,8,9),true,(18709/125000)⟩,
    ⟨areaIndex (0,2,6),true,(28727/250000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 35,[41,
    14,
    300,
    292,
    43],⟨areaIndex (1,5,6),true,(62637/500000)⟩⟩,
    .regular ⟨.polynomial 36,[20,
    279,
    37,
    288,
    50],⟨areaIndex (1,4,9),true,(159503/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[232,
    17,
    261,
    55,
    14],⟨areaIndex (2,4,7),true,(129539/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[295,
    55,
    233,
    17,
    46],⟨areaIndex (5,6,7),true,(853/6250)⟩⟩,
    .regular ⟨.polynomial 11,[58,
    18,
    44,
    0,
    16],⟨areaIndex (3,5,6),true,(164199/1000000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [24,
    346] ⟨areaIndex (0,3,9),true,(27229/200000)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    50] ⟨areaIndex (0,4,8),true,(142549/1000000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [61,
    303] ⟨areaIndex (2,3,6),true,(105867/1000000)⟩]
def state33 : List Endpoint := [⟨areaIndex (2,3,6),true,(105867/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(142549/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(27229/200000)⟩,
    ⟨areaIndex (3,5,6),true,(164199/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(853/6250)⟩,
    ⟨areaIndex (2,4,7),true,(129539/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(159503/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(62637/500000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[349,
    319,
    341,
    348,
    10,
    6,
    295],⟨areaIndex (4,6,9),true,(107623/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[345,
    301,
    10,
    16,
    344,
    26],⟨areaIndex (2,6,8),true,(77089/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[346,
    302,
    11,
    17,
    37,
    307,
    13],⟨areaIndex (3,6,7),true,(141109/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[347,
    303,
    12,
    18,
    36,
    8,
    290],⟨areaIndex (4,6,7),true,(142507/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[348,
    304,
    13,
    19,
    332,
    271,
    25],⟨areaIndex (6,7,8),true,(1011/4000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[57,
    277,
    330,
    51,
    346,
    342],⟨areaIndex (0,3,9),false,(107839/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[58,
    278,
    331,
    52,
    18,
    9,
    299],⟨areaIndex (3,5,9),false,(60723/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[59,
    279,
    332,
    53,
    42,
    4,
    297],⟨areaIndex (3,7,9),true,(71433/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,7,9),true,(71433/500000)⟩,
    ⟨areaIndex (3,5,9),false,(60723/200000)⟩,
    ⟨areaIndex (0,3,9),false,(107839/250000)⟩,
    ⟨areaIndex (6,7,8),true,(1011/4000)⟩,
    ⟨areaIndex (4,6,7),true,(142507/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(141109/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(77089/500000)⟩,
    ⟨areaIndex (4,6,9),true,(107623/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[60,
    280,
    333,
    54,
    40,
    12,
    284],⟨areaIndex (5,7,9),false,(11703/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[61,
    281,
    334,
    55,
    337,
    4],⟨areaIndex (7,8,9),true,(16709/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[337,
    5,
    41,
    341,
    43,
    11],⟨areaIndex (0,4,6),true,(87143/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[338,
    6,
    42,
    342,
    338],⟨areaIndex (0,6,8),false,(65787/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[339,
    7,
    43,
    343,
    354,
    279],⟨areaIndex (2,6,8),false,(103681/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[340,
    3,
    338,
    58,
    340],⟨areaIndex (0,7,9),false,(152989/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    53,
    60,
    345,
    364,
    337,
    44],⟨areaIndex (1,2,6),true,(8047/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[339,
    315,
    22,
    0,
    43,
    33,
    309],⟨areaIndex (3,6,8),true,(1821/10000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,6,8),true,(1821/10000)⟩,
    ⟨areaIndex (1,2,6),true,(8047/62500)⟩,
    ⟨areaIndex (0,7,9),false,(152989/250000)⟩,
    ⟨areaIndex (2,6,8),false,(103681/250000)⟩,
    ⟨areaIndex (0,6,8),false,(65787/125000)⟩,
    ⟨areaIndex (0,4,6),true,(87143/500000)⟩,
    ⟨areaIndex (7,8,9),true,(16709/100000)⟩,
    ⟨areaIndex (5,7,9),false,(11703/25000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[329,
    12,
    325,
    24,
    43,
    311,
    8],⟨areaIndex (3,6,9),true,(33939/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[313,
    297,
    306,
    312,
    358,
    6,
    48],⟨areaIndex (0,6,9),true,(3053/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[314,
    298,
    307,
    313,
    53,
    51,
    346],⟨areaIndex (0,7,9),true,(408901/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[315,
    299,
    308,
    314,
    48,
    334,
    45],⟨areaIndex (1,5,9),true,(199093/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[316,
    300,
    309,
    315,
    39,
    322,
    45],⟨areaIndex (2,5,9),true,(42257/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[317,
    301,
    310,
    316,
    21,
    322,
    19],⟨areaIndex (2,6,9),true,(10651/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[318,
    302,
    311,
    317,
    25,
    310,
    44],⟨areaIndex (5,6,9),true,(94/625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[319,
    303,
    312,
    318,
    34,
    310,
    44],⟨areaIndex (5,7,9),true,(176479/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (5,7,9),true,(176479/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(94/625)⟩,
    ⟨areaIndex (2,6,9),true,(10651/100000)⟩,
    ⟨areaIndex (2,5,9),true,(42257/250000)⟩,
    ⟨areaIndex (1,5,9),true,(199093/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(408901/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(3053/20000)⟩,
    ⟨areaIndex (3,6,9),true,(33939/250000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[320,
    304,
    313,
    319,
    21,
    20,
    19],⟨areaIndex (6,7,9),true,(80867/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[307,
    15,
    305,
    38,
    361,
    57,
    42],⟨areaIndex (0,5,9),true,(69847/500000)⟩⟩,
    .regular ⟨.polynomial 15,[367,
    41,
    26],⟨areaIndex (0,2,3),true,(12551/40000)⟩⟩,
    .regular ⟨.polynomial 16,[36,
    42,
    327],⟨areaIndex (0,2,5),true,(383857/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[369,
    359,
    25],⟨areaIndex (0,3,7),true,(327109/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[354,
    31,
    318],⟨areaIndex (0,3,8),true,(64429/200000)⟩⟩,
    .regular ⟨.polynomial 19,[19,
    361,
    26],⟨areaIndex (0,4,7),true,(409793/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[40,
    362,
    35],⟨areaIndex (0,5,7),true,(405429/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,5,7),true,(405429/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(409793/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(64429/200000)⟩,
    ⟨areaIndex (0,3,7),true,(327109/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(383857/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(12551/40000)⟩,
    ⟨areaIndex (0,5,9),true,(69847/500000)⟩,
    ⟨areaIndex (6,7,9),true,(80867/500000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 21,[357,
    14,
    304],⟨areaIndex (0,6,8),true,(6773/20000)⟩⟩,
    .regular ⟨.polynomial 22,[18,
    340,
    11],⟨areaIndex (1,2,9),true,(164131/500000)⟩⟩,
    .regular ⟨.polynomial 23,[41,
    353,
    37],⟨areaIndex (1,3,5),true,(382473/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[354,
    343,
    19],⟨areaIndex (1,3,8),true,(3681/10000)⟩⟩,
    .regular ⟨.polynomial 25,[355,
    343,
    19],⟨areaIndex (1,3,9),true,(80439/250000)⟩⟩,
    .regular ⟨.polynomial 26,[343,
    17,
    312],⟨areaIndex (1,5,8),true,(385093/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[52,
    17,
    313],⟨areaIndex (2,5,8),true,(4117/10000)⟩⟩,
    .regular ⟨.polynomial 28,[319,
    38,
    311],⟨areaIndex (4,6,8),true,(293623/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (4,6,8),true,(293623/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(4117/10000)⟩,
    ⟨areaIndex (1,5,8),true,(385093/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(80439/250000)⟩,
    ⟨areaIndex (1,3,8),true,(3681/10000)⟩,
    ⟨areaIndex (1,3,5),true,(382473/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(164131/500000)⟩,
    ⟨areaIndex (0,6,8),true,(6773/20000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 29,[320,
    53,
    30],⟨areaIndex (4,7,8),true,(77543/200000)⟩⟩,
    .regular ⟨.polynomial 30,[316,
    18,
    313],⟨areaIndex (5,6,8),true,(841/2500)⟩⟩,
    .regular ⟨.polynomial 31,[317,
    18,
    32],⟨areaIndex (5,7,8),true,(436569/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[370,
    374,
    10],⟨areaIndex (6,7,8),false,(110099/250000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    62,
    386],⟨areaIndex (2,3,5),true,(19103/100000)⟩⟩,
    .regular ⟨.polynomial 4,[388,
    335,
    15,
    312,
    372],⟨areaIndex (2,3,8),true,(30727/250000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    47,
    389,
    382,
    392],⟨areaIndex (0,5,8),true,(30069/200000)⟩⟩,
    .regular ⟨.polynomial 38,[62,
    8,
    390,
    347,
    391],⟨areaIndex (2,6,8),true,(77091/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,6,8),true,(77091/500000)⟩,
    ⟨areaIndex (0,5,8),true,(30069/200000)⟩,
    ⟨areaIndex (2,3,8),true,(30727/250000)⟩,
    ⟨areaIndex (2,3,5),true,(19103/100000)⟩,
    ⟨areaIndex (6,7,8),false,(110099/250000)⟩,
    ⟨areaIndex (5,7,8),true,(436569/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(841/2500)⟩,
    ⟨areaIndex (4,7,8),true,(77543/200000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 6,[257,
    15,
    391,
    379,
    375],⟨areaIndex (0,2,6),true,(11491/100000)⟩⟩,
    .regular ⟨.polynomial 39,[392,
    321,
    374,
    1,
    37],⟨areaIndex (2,8,9),true,(37419/250000)⟩⟩,
    .regular ⟨.polynomial 32,[60,
    42,
    31,
    345,
    44],⟨areaIndex (4,7,9),true,(63833/500000)⟩⟩,
    .regular ⟨.polynomial 7,[22,
    4,
    21,
    19,
    378],⟨areaIndex (0,3,5),true,(41233/200000)⟩⟩,
    .regular ⟨.polynomial 8,[23,
    9,
    20,
    342,
    379],⟨areaIndex (3,5,7),true,(51749/250000)⟩⟩,
    .regular ⟨.polynomial 33,[27,
    2,
    34,
    339,
    44],⟨areaIndex (0,4,9),true,(29833/250000)⟩⟩,
    .regular ⟨.polynomial 9,[385,
    12,
    21,
    58,
    10],⟨areaIndex (0,5,6),true,(175987/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[40,
    15,
    363,
    356,
    42],⟨areaIndex (1,4,6),true,(11201/100000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,4,6),true,(11201/100000)⟩,
    ⟨areaIndex (0,5,6),true,(175987/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(29833/250000)⟩,
    ⟨areaIndex (3,5,7),true,(51749/250000)⟩,
    ⟨areaIndex (0,3,5),true,(41233/200000)⟩,
    ⟨areaIndex (4,7,9),true,(63833/500000)⟩,
    ⟨areaIndex (2,8,9),true,(37419/250000)⟩,
    ⟨areaIndex (0,2,6),true,(11491/100000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 35,[41,
    14,
    364,
    356,
    43],⟨areaIndex (1,5,6),true,(12529/100000)⟩⟩,
    .regular ⟨.polynomial 36,[20,
    343,
    37,
    352,
    50],⟨areaIndex (1,4,9),true,(7977/50000)⟩⟩,
    .regular ⟨.polynomial 10,[296,
    17,
    325,
    54,
    14],⟨areaIndex (2,4,7),true,(12957/100000)⟩⟩,
    .regular ⟨.polynomial 37,[359,
    54,
    297,
    17,
    46],⟨areaIndex (5,6,7),true,(8531/62500)⟩⟩,
    .regular ⟨.polynomial 11,[57,
    18,
    44,
    0,
    16],⟨areaIndex (3,5,6),true,(164227/1000000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [24,
    410] ⟨areaIndex (0,3,9),true,(17019/125000)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    50] ⟨areaIndex (0,4,8),true,(35641/250000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [60,
    367] ⟨areaIndex (2,3,6),true,(847/8000)⟩]
def state41 : List Endpoint := [⟨areaIndex (2,3,6),true,(847/8000)⟩,
    ⟨areaIndex (0,4,8),true,(35641/250000)⟩,
    ⟨areaIndex (0,3,9),true,(17019/125000)⟩,
    ⟨areaIndex (3,5,6),true,(164227/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(8531/62500)⟩,
    ⟨areaIndex (2,4,7),true,(12957/100000)⟩,
    ⟨areaIndex (1,4,9),true,(7977/50000)⟩,
    ⟨areaIndex (1,5,6),true,(12529/100000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[413,
    383,
    405,
    412,
    10,
    6,
    359],⟨areaIndex (4,6,9),true,(26909/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[409,
    365,
    10,
    16,
    408,
    26],⟨areaIndex (2,6,8),true,(19273/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[410,
    366,
    11,
    17,
    37,
    371,
    13],⟨areaIndex (3,6,7),true,(28223/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[411,
    367,
    12,
    18,
    36,
    8,
    354],⟨areaIndex (4,6,7),true,(142531/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[412,
    368,
    13,
    19,
    396,
    335,
    25],⟨areaIndex (6,7,8),true,(50551/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[57,
    341,
    394,
    51,
    410,
    406],⟨areaIndex (0,3,9),false,(431351/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[58,
    342,
    395,
    52,
    18,
    9,
    363],⟨areaIndex (3,5,9),false,(75899/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[59,
    343,
    396,
    53,
    42,
    4,
    361],⟨areaIndex (3,7,9),true,(14287/100000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,7,9),true,(14287/100000)⟩,
    ⟨areaIndex (3,5,9),false,(75899/250000)⟩,
    ⟨areaIndex (0,3,9),false,(431351/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(50551/200000)⟩,
    ⟨areaIndex (4,6,7),true,(142531/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(28223/200000)⟩,
    ⟨areaIndex (2,6,8),true,(19273/125000)⟩,
    ⟨areaIndex (4,6,9),true,(26909/250000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[60,
    344,
    397,
    54,
    40,
    12,
    348],⟨areaIndex (5,7,9),false,(117023/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[61,
    345,
    398,
    55,
    401,
    4],⟨areaIndex (7,8,9),true,(83547/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[401,
    5,
    41,
    405,
    43,
    11],⟨areaIndex (0,4,6),true,(87171/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[402,
    6,
    42,
    406,
    402],⟨areaIndex (0,6,8),false,(526291/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[403,
    7,
    43,
    407,
    418,
    343],⟨areaIndex (2,6,8),false,(414699/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[404,
    3,
    402,
    58,
    404],⟨areaIndex (0,7,9),false,(38247/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    53,
    60,
    409,
    428,
    401,
    44],⟨areaIndex (1,2,6),true,(128753/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[403,
    379,
    22,
    0,
    43,
    33,
    373],⟨areaIndex (3,6,8),true,(182101/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,6,8),true,(182101/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128753/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(38247/62500)⟩,
    ⟨areaIndex (2,6,8),false,(414699/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(526291/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(87171/500000)⟩,
    ⟨areaIndex (7,8,9),true,(83547/500000)⟩,
    ⟨areaIndex (5,7,9),false,(117023/250000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[393,
    12,
    389,
    24,
    43,
    375,
    8],⟨areaIndex (3,6,9),true,(67883/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[377,
    361,
    370,
    376,
    422,
    6,
    48],⟨areaIndex (0,6,9),true,(19083/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[378,
    362,
    371,
    377,
    53,
    51,
    410],⟨areaIndex (0,7,9),true,(40893/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[379,
    363,
    372,
    378,
    48,
    398,
    45],⟨areaIndex (1,5,9),true,(99557/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[380,
    364,
    373,
    379,
    39,
    386,
    45],⟨areaIndex (2,5,9),true,(84519/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[381,
    365,
    374,
    380,
    21,
    386,
    19],⟨areaIndex (2,6,9),true,(106513/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[382,
    366,
    375,
    381,
    25,
    374,
    44],⟨areaIndex (5,6,9),true,(150407/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[383,
    367,
    376,
    382,
    34,
    374,
    44],⟨areaIndex (5,7,9),true,(22061/125000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (5,7,9),true,(22061/125000)⟩,
    ⟨areaIndex (5,6,9),true,(150407/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(106513/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(84519/500000)⟩,
    ⟨areaIndex (1,5,9),true,(99557/500000)⟩,
    ⟨areaIndex (0,7,9),true,(40893/100000)⟩,
    ⟨areaIndex (0,6,9),true,(19083/125000)⟩,
    ⟨areaIndex (3,6,9),true,(67883/500000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[384,
    368,
    377,
    383,
    21,
    20,
    19],⟨areaIndex (6,7,9),true,(161743/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[371,
    15,
    369,
    38,
    425,
    57,
    42],⟨areaIndex (0,5,9),true,(2183/15625)⟩⟩,
    .regular ⟨.polynomial 15,[431,
    41,
    26],⟨areaIndex (0,2,3),true,(62757/200000)⟩⟩,
    .regular ⟨.polynomial 16,[36,
    42,
    391],⟨areaIndex (0,2,5),true,(383897/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[433,
    423,
    25],⟨areaIndex (0,3,7),true,(65423/200000)⟩⟩,
    .regular ⟨.polynomial 18,[418,
    31,
    382],⟨areaIndex (0,3,8),true,(40269/125000)⟩⟩,
    .regular ⟨.polynomial 19,[19,
    425,
    26],⟨areaIndex (0,4,7),true,(409873/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[40,
    426,
    35],⟨areaIndex (0,5,7),true,(405483/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,5,7),true,(405483/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(409873/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(40269/125000)⟩,
    ⟨areaIndex (0,3,7),true,(65423/200000)⟩,
    ⟨areaIndex (0,2,5),true,(383897/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(62757/200000)⟩,
    ⟨areaIndex (0,5,9),true,(2183/15625)⟩,
    ⟨areaIndex (6,7,9),true,(161743/1000000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 21,[421,
    14,
    368],⟨areaIndex (0,6,8),true,(42333/125000)⟩⟩,
    .regular ⟨.polynomial 22,[18,
    404,
    11],⟨areaIndex (1,2,9),true,(164133/500000)⟩⟩,
    .regular ⟨.polynomial 23,[41,
    417,
    37],⟨areaIndex (1,3,5),true,(382517/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[418,
    407,
    19],⟨areaIndex (1,3,8),true,(368101/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[419,
    407,
    19],⟨areaIndex (1,3,9),true,(160883/500000)⟩⟩,
    .regular ⟨.polynomial 26,[407,
    17,
    376],⟨areaIndex (1,5,8),true,(192557/500000)⟩⟩,
    .regular ⟨.polynomial 27,[52,
    17,
    377],⟨areaIndex (2,5,8),true,(205857/500000)⟩⟩,
    .regular ⟨.polynomial 28,[383,
    38,
    375],⟨areaIndex (4,6,8),true,(73409/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (4,6,8),true,(73409/250000)⟩,
    ⟨areaIndex (2,5,8),true,(205857/500000)⟩,
    ⟨areaIndex (1,5,8),true,(192557/500000)⟩,
    ⟨areaIndex (1,3,9),true,(160883/500000)⟩,
    ⟨areaIndex (1,3,8),true,(368101/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(382517/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(164133/500000)⟩,
    ⟨areaIndex (0,6,8),true,(42333/125000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 29,[384,
    53,
    30],⟨areaIndex (4,7,8),true,(4847/12500)⟩⟩,
    .regular ⟨.polynomial 30,[380,
    18,
    377],⟨areaIndex (5,6,8),true,(336407/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[381,
    18,
    32],⟨areaIndex (5,7,8),true,(218291/500000)⟩⟩,
    .regular ⟨.polynomial 0,[434,
    438,
    10],⟨areaIndex (6,7,8),false,(220191/500000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    62,
    450],⟨areaIndex (2,3,5),true,(38209/200000)⟩⟩,
    .regular ⟨.polynomial 4,[452,
    399,
    15,
    376,
    436],⟨areaIndex (2,3,8),true,(122909/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    47,
    453,
    446,
    456],⟨areaIndex (0,5,8),true,(150359/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[62,
    8,
    454,
    411,
    455],⟨areaIndex (2,6,8),true,(77093/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,6,8),true,(77093/500000)⟩,
    ⟨areaIndex (0,5,8),true,(150359/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(122909/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(38209/200000)⟩,
    ⟨areaIndex (6,7,8),false,(220191/500000)⟩,
    ⟨areaIndex (5,7,8),true,(218291/500000)⟩,
    ⟨areaIndex (5,6,8),true,(336407/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(4847/12500)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 6,[321,
    15,
    455,
    443,
    439],⟨areaIndex (0,2,6),true,(3591/31250)⟩⟩,
    .regular ⟨.polynomial 39,[456,
    385,
    438,
    1,
    37],⟨areaIndex (2,8,9),true,(74839/500000)⟩⟩,
    .regular ⟨.polynomial 32,[60,
    42,
    31,
    409,
    44],⟨areaIndex (4,7,9),true,(12769/100000)⟩⟩,
    .regular ⟨.polynomial 7,[22,
    4,
    21,
    19,
    442],⟨areaIndex (0,3,5),true,(41239/200000)⟩⟩,
    .regular ⟨.polynomial 8,[23,
    9,
    20,
    406,
    443],⟨areaIndex (3,5,7),true,(20701/100000)⟩⟩,
    .regular ⟨.polynomial 33,[27,
    2,
    34,
    403,
    44],⟨areaIndex (0,4,9),true,(119357/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[449,
    12,
    21,
    58,
    10],⟨areaIndex (0,5,6),true,(176011/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[447,
    391,
    444,
    50,
    43],⟨areaIndex (7,8,9),true,(20887/125000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (7,8,9),true,(20887/125000)⟩,
    ⟨areaIndex (0,5,6),true,(176011/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119357/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(20701/100000)⟩,
    ⟨areaIndex (0,3,5),true,(41239/200000)⟩,
    ⟨areaIndex (4,7,9),true,(12769/100000)⟩,
    ⟨areaIndex (2,8,9),true,(74839/500000)⟩,
    ⟨areaIndex (0,2,6),true,(3591/31250)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 34,[41,
    16,
    428,
    421,
    43],⟨areaIndex (1,4,6),true,(56011/500000)⟩⟩,
    .regular ⟨.polynomial 35,[42,
    15,
    429,
    421,
    44],⟨areaIndex (1,5,6),true,(125301/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[21,
    408,
    38,
    417,
    51],⟨areaIndex (1,4,9),true,(3989/25000)⟩⟩,
    .regular ⟨.polynomial 10,[361,
    18,
    390,
    55,
    15],⟨areaIndex (2,4,7),true,(129591/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[424,
    55,
    362,
    18,
    47],⟨areaIndex (5,6,7),true,(136507/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[58,
    19,
    45,
    0,
    17],⟨areaIndex (3,5,6),true,(41061/250000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [25,
    475] ⟨areaIndex (0,3,9),true,(34039/250000)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [23,
    51] ⟨areaIndex (0,4,8),true,(35643/250000)⟩]
def state49 : List Endpoint := [⟨areaIndex (0,4,8),true,(35643/250000)⟩,
    ⟨areaIndex (0,3,9),true,(34039/250000)⟩,
    ⟨areaIndex (3,5,6),true,(41061/250000)⟩,
    ⟨areaIndex (5,6,7),true,(136507/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(129591/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(3989/25000)⟩,
    ⟨areaIndex (1,5,6),true,(125301/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(56011/500000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [61,
    432] ⟨areaIndex (2,3,6),true,(105879/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[478,
    448,
    470,
    477,
    11,
    6,
    424],⟨areaIndex (4,6,9),true,(107643/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[474,
    430,
    11,
    17,
    37,
    435,
    13],⟨areaIndex (3,6,7),true,(70559/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[475,
    431,
    12,
    18,
    36,
    7,
    418],⟨areaIndex (4,6,7),true,(35637/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[476,
    432,
    13,
    19,
    460,
    399,
    25],⟨areaIndex (6,7,8),true,(126379/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[57,
    405,
    458,
    51,
    474,
    470],⟨areaIndex (0,3,9),false,(107837/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[58,
    406,
    459,
    52,
    18,
    8,
    427],⟨areaIndex (3,5,9),false,(60717/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[59,
    407,
    460,
    53,
    42,
    4,
    425],⟨areaIndex (3,7,9),true,(17859/125000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (3,7,9),true,(17859/125000)⟩,
    ⟨areaIndex (3,5,9),false,(60717/200000)⟩,
    ⟨areaIndex (0,3,9),false,(107837/250000)⟩,
    ⟨areaIndex (6,7,8),true,(126379/500000)⟩,
    ⟨areaIndex (4,6,7),true,(35637/250000)⟩,
    ⟨areaIndex (3,6,7),true,(70559/500000)⟩,
    ⟨areaIndex (4,6,9),true,(107643/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(105879/1000000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[60,
    408,
    461,
    54,
    40,
    11,
    412],⟨areaIndex (5,7,9),false,(468077/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[464,
    4,
    40,
    468,
    42,
    9],⟨areaIndex (0,4,6),true,(174381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[465,
    5,
    41,
    469,
    465],⟨areaIndex (0,6,8),false,(32893/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[466,
    6,
    42,
    470,
    481,
    406],⟨areaIndex (2,6,8),false,(414683/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[467,
    20,
    465,
    57,
    467],⟨areaIndex (0,7,9),false,(12239/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    52,
    59,
    472,
    491,
    464,
    43],⟨areaIndex (1,2,6),true,(64377/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[466,
    442,
    20,
    0,
    42,
    32,
    436],⟨areaIndex (3,6,8),true,(91051/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[456,
    11,
    452,
    22,
    42,
    438,
    7],⟨areaIndex (3,6,9),true,(135773/1000000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (3,6,9),true,(135773/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(91051/500000)⟩,
    ⟨areaIndex (1,2,6),true,(64377/500000)⟩,
    ⟨areaIndex (0,7,9),false,(12239/20000)⟩,
    ⟨areaIndex (2,6,8),false,(414683/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(32893/62500)⟩,
    ⟨areaIndex (0,4,6),true,(174381/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(468077/1000000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[440,
    424,
    433,
    439,
    485,
    6,
    47],⟨areaIndex (0,6,9),true,(152673/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[441,
    425,
    434,
    440,
    52,
    50,
    473],⟨areaIndex (0,7,9),true,(102237/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[442,
    426,
    435,
    441,
    47,
    461,
    44],⟨areaIndex (1,5,9),true,(99563/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[443,
    427,
    436,
    442,
    38,
    449,
    44],⟨areaIndex (2,5,9),true,(169043/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[444,
    428,
    437,
    443,
    22,
    436,
    42],⟨areaIndex (5,6,9),true,(37603/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[445,
    429,
    438,
    444,
    32,
    436,
    42],⟨areaIndex (5,7,9),true,(176493/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[432,
    30,
    430,
    35,
    486,
    54,
    39],⟨areaIndex (0,5,9),true,(69861/500000)⟩⟩,
    .regular ⟨.polynomial 15,[492,
    38,
    22],⟨areaIndex (0,2,3),true,(313791/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,2,3),true,(313791/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(69861/500000)⟩,
    ⟨areaIndex (5,7,9),true,(176493/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(37603/250000)⟩,
    ⟨areaIndex (2,5,9),true,(169043/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(99563/500000)⟩,
    ⟨areaIndex (0,7,9),true,(102237/250000)⟩,
    ⟨areaIndex (0,6,9),true,(152673/1000000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.polynomial 16,[33,
    39,
    452],⟨areaIndex (0,2,5),true,(383923/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[494,
    484,
    22],⟨areaIndex (0,3,7),true,(163559/500000)⟩⟩,
    .regular ⟨.polynomial 18,[479,
    27,
    443],⟨areaIndex (0,3,8),true,(80539/250000)⟩⟩,
    .regular ⟨.polynomial 19,[17,
    486,
    23],⟨areaIndex (0,4,7),true,(409929/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[37,
    487,
    31],⟨areaIndex (0,5,7),true,(202759/500000)⟩⟩,
    .regular ⟨.polynomial 21,[482,
    12,
    429],⟨areaIndex (0,6,8),true,(338673/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[36,
    477,
    32],⟨areaIndex (1,3,5),true,(76509/200000)⟩⟩,
    .regular ⟨.polynomial 24,[478,
    467,
    16],⟨areaIndex (1,3,8),true,(184051/500000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (1,3,8),true,(184051/500000)⟩,
    ⟨areaIndex (1,3,5),true,(76509/200000)⟩,
    ⟨areaIndex (0,6,8),true,(338673/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(202759/500000)⟩,
    ⟨areaIndex (0,4,7),true,(409929/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(80539/250000)⟩,
    ⟨areaIndex (0,3,7),true,(163559/500000)⟩,
    ⟨areaIndex (0,2,5),true,(383923/1000000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.polynomial 25,[479,
    467,
    16],⟨areaIndex (1,3,9),true,(321773/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[467,
    14,
    436],⟨areaIndex (1,5,8),true,(192563/500000)⟩⟩,
    .regular ⟨.polynomial 27,[48,
    14,
    437],⟨areaIndex (2,5,8),true,(411721/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[443,
    33,
    435],⟨areaIndex (4,6,8),true,(293643/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[444,
    49,
    44],⟨areaIndex (4,7,8),true,(193893/500000)⟩⟩,
    .regular ⟨.polynomial 30,[440,
    16,
    437],⟨areaIndex (5,6,8),true,(84103/250000)⟩⟩,
    .regular ⟨.polynomial 31,[441,
    16,
    46],⟨areaIndex (5,7,8),true,(436589/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[494,
    498,
    9],⟨areaIndex (6,7,8),false,(440373/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (6,7,8),false,(440373/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(436589/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(84103/250000)⟩,
    ⟨areaIndex (4,7,8),true,(193893/500000)⟩,
    ⟨areaIndex (4,6,8),true,(293643/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(411721/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(192563/500000)⟩,
    ⟨areaIndex (1,3,9),true,(321773/1000000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.polynomial 2,[16,
    5,
    15,
    58,
    510],⟨areaIndex (2,3,5),true,(95527/500000)⟩⟩,
    .regular ⟨.polynomial 4,[512,
    459,
    14,
    436,
    496],⟨areaIndex (2,3,8),true,(12291/100000)⟩⟩,
    .regular ⟨.polynomial 5,[17,
    42,
    513,
    506,
    516],⟨areaIndex (0,5,8),true,(4699/31250)⟩⟩,
    .regular ⟨.polynomial 38,[58,
    8,
    514,
    471,
    515],⟨areaIndex (2,6,8),true,(38547/250000)⟩⟩,
    .regular ⟨.polynomial 6,[381,
    14,
    515,
    503,
    499],⟨areaIndex (0,2,6),true,(114913/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[516,
    445,
    498,
    1,
    34],⟨areaIndex (2,8,9),true,(149679/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[56,
    38,
    28,
    469,
    40],⟨areaIndex (4,7,9),true,(15963/125000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    4,
    20,
    18,
    502],⟨areaIndex (0,3,5),true,(103107/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,3,5),true,(103107/500000)⟩,
    ⟨areaIndex (4,7,9),true,(15963/125000)⟩,
    ⟨areaIndex (2,8,9),true,(149679/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(114913/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(38547/250000)⟩,
    ⟨areaIndex (0,5,8),true,(4699/31250)⟩,
    ⟨areaIndex (2,3,8),true,(12291/100000)⟩,
    ⟨areaIndex (2,3,5),true,(95527/500000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.polynomial 8,[22,
    9,
    19,
    466,
    503],⟨areaIndex (3,5,7),true,(103509/500000)⟩⟩,
    .regular ⟨.polynomial 33,[26,
    2,
    31,
    463,
    40],⟨areaIndex (0,4,9),true,(119371/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[22,
    20,
    50,
    509,
    505],⟨areaIndex (0,4,6),true,(174407/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[510,
    13,
    21,
    54,
    11],⟨areaIndex (0,5,6),true,(176027/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[508,
    452,
    505,
    47,
    41],⟨areaIndex (7,8,9),true,(167097/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[39,
    17,
    489,
    482,
    41],⟨areaIndex (1,4,6),true,(112029/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[40,
    16,
    490,
    482,
    42],⟨areaIndex (1,5,6),true,(31327/250000)⟩⟩,
    .regular ⟨.polynomial 36,[22,
    469,
    36,
    478,
    48],⟨areaIndex (1,4,9),true,(159571/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (1,4,9),true,(159571/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(31327/250000)⟩,
    ⟨areaIndex (1,4,6),true,(112029/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(167097/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176027/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174407/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119371/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(103509/500000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 10,[422,
    19,
    451,
    52,
    16],⟨areaIndex (2,4,7),true,(25921/200000)⟩⟩,
    .regular ⟨.polynomial 37,[485,
    52,
    423,
    19,
    45],⟨areaIndex (5,6,7),true,(68257/500000)⟩⟩,
    .regular ⟨.polynomial 11,[55,
    20,
    43,
    0,
    18],⟨areaIndex (3,5,6),true,(82127/500000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [26,
    536] ⟨areaIndex (0,3,9),true,(136159/1000000)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [24,
    49] ⟨areaIndex (0,4,8),true,(8911/62500)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [58,
    493] ⟨areaIndex (2,3,6),true,(52941/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[539,
    509,
    531,
    538,
    12,
    6,
    485],⟨areaIndex (4,6,9),true,(107647/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[535,
    491,
    11,
    18,
    37,
    496,
    14],⟨areaIndex (3,6,7),true,(441/3125)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (3,6,7),true,(441/3125)⟩,
    ⟨areaIndex (4,6,9),true,(107647/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(52941/500000)⟩,
    ⟨areaIndex (0,4,8),true,(8911/62500)⟩,
    ⟨areaIndex (0,3,9),true,(136159/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(82127/500000)⟩,
    ⟨areaIndex (5,6,7),true,(68257/500000)⟩,
    ⟨areaIndex (2,4,7),true,(25921/200000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[536,
    492,
    12,
    19,
    36,
    7,
    479],⟨areaIndex (4,6,7),true,(142559/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[537,
    493,
    13,
    20,
    521,
    460,
    26],⟨areaIndex (6,7,8),true,(252759/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[55,
    466,
    519,
    49,
    535,
    531],⟨areaIndex (0,3,9),false,(431347/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[56,
    467,
    520,
    50,
    19,
    8,
    488],⟨areaIndex (3,5,9),false,(151789/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[57,
    468,
    521,
    51,
    42,
    4,
    486],⟨areaIndex (3,7,9),true,(71437/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[58,
    469,
    522,
    52,
    40,
    11,
    473],⟨areaIndex (5,7,9),false,(468067/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[525,
    4,
    40,
    529,
    525],⟨areaIndex (0,6,8),false,(526287/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[526,
    5,
    41,
    530,
    541,
    466],⟨areaIndex (2,6,8),false,(25917/62500)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,6,8),false,(25917/62500)⟩,
    ⟨areaIndex (0,6,8),false,(526287/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(468067/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(71437/500000)⟩,
    ⟨areaIndex (3,5,9),false,(151789/500000)⟩,
    ⟨areaIndex (0,3,9),false,(431347/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(252759/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(142559/1000000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[524,
    500,
    17,
    58,
    40,
    30,
    494],⟨areaIndex (3,6,8),true,(182103/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[514,
    8,
    510,
    19,
    40,
    496,
    4],⟨areaIndex (3,6,9),true,(67889/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[498,
    482,
    491,
    497,
    543,
    23,
    44],⟨areaIndex (0,6,9),true,(3817/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[499,
    483,
    492,
    498,
    49,
    47,
    531],⟨areaIndex (0,7,9),true,(1278/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[500,
    484,
    493,
    499,
    45,
    519,
    42],⟨areaIndex (1,5,9),true,(199133/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[501,
    485,
    494,
    500,
    36,
    507,
    42],⟨areaIndex (2,5,9),true,(84523/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[502,
    486,
    495,
    501,
    19,
    494,
    40],⟨areaIndex (5,6,9),true,(30083/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[503,
    487,
    496,
    502,
    30,
    494,
    40],⟨areaIndex (5,7,9),true,(11031/62500)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (5,7,9),true,(11031/62500)⟩,
    ⟨areaIndex (5,6,9),true,(30083/200000)⟩,
    ⟨areaIndex (2,5,9),true,(84523/500000)⟩,
    ⟨areaIndex (1,5,9),true,(199133/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(1278/3125)⟩,
    ⟨areaIndex (0,6,9),true,(3817/25000)⟩,
    ⟨areaIndex (3,6,9),true,(67889/500000)⟩,
    ⟨areaIndex (3,6,8),true,(182103/1000000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[490,
    27,
    488,
    33,
    544,
    51,
    37],⟨areaIndex (0,5,9),true,(139729/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[550,
    36,
    19],⟨areaIndex (0,2,3),true,(62759/200000)⟩⟩,
    .regular ⟨.polynomial 16,[30,
    37,
    510],⟨areaIndex (0,2,5),true,(19197/50000)⟩⟩,
    .regular ⟨.polynomial 17,[552,
    542,
    19],⟨areaIndex (0,3,7),true,(4089/12500)⟩⟩,
    .regular ⟨.polynomial 18,[537,
    24,
    501],⟨areaIndex (0,3,8),true,(322159/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[34,
    544,
    20],⟨areaIndex (0,4,7),true,(204983/500000)⟩⟩,
    .regular ⟨.polynomial 20,[34,
    545,
    28],⟨areaIndex (0,5,7),true,(405541/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[540,
    12,
    487],⟨areaIndex (0,6,8),true,(8467/25000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,6,8),true,(8467/25000)⟩,
    ⟨areaIndex (0,5,7),true,(405541/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(204983/500000)⟩,
    ⟨areaIndex (0,3,8),true,(322159/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(4089/12500)⟩,
    ⟨areaIndex (0,2,5),true,(19197/50000)⟩,
    ⟨areaIndex (0,2,3),true,(62759/200000)⟩,
    ⟨areaIndex (0,5,9),true,(139729/1000000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 23,[33,
    535,
    29],⟨areaIndex (1,3,5),true,(191281/500000)⟩⟩,
    .regular ⟨.polynomial 24,[536,
    525,
    16],⟨areaIndex (1,3,8),true,(368103/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[537,
    525,
    16],⟨areaIndex (1,3,9),true,(160889/500000)⟩⟩,
    .regular ⟨.polynomial 26,[525,
    14,
    494],⟨areaIndex (1,5,8),true,(385133/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[46,
    14,
    495],⟨areaIndex (2,5,8),true,(16469/40000)⟩⟩,
    .regular ⟨.polynomial 28,[501,
    30,
    493],⟨areaIndex (4,6,8),true,(293647/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[502,
    47,
    41],⟨areaIndex (4,7,8),true,(387801/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[498,
    16,
    495],⟨areaIndex (5,6,8),true,(67283/200000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (5,6,8),true,(67283/200000)⟩,
    ⟨areaIndex (4,7,8),true,(387801/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(293647/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(16469/40000)⟩,
    ⟨areaIndex (1,5,8),true,(385133/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(160889/500000)⟩,
    ⟨areaIndex (1,3,8),true,(368103/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(191281/500000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.polynomial 31,[499,
    16,
    43],⟨areaIndex (5,7,8),true,(436593/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[552,
    556,
    9],⟨areaIndex (6,7,8),false,(220183/500000)⟩⟩,
    .regular ⟨.polynomial 2,[16,
    5,
    15,
    56,
    568],⟨areaIndex (2,3,5),true,(9553/50000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    38,
    570,
    563,
    573],⟨areaIndex (0,5,8),true,(150373/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[437,
    12,
    571,
    559,
    555],⟨areaIndex (0,2,6),true,(57457/500000)⟩⟩,
    .regular ⟨.polynomial 32,[51,
    32,
    25,
    524,
    34],⟨areaIndex (4,7,9),true,(3991/31250)⟩⟩,
    .regular ⟨.polynomial 7,[18,
    2,
    17,
    15,
    557],⟨areaIndex (0,3,5),true,(103113/500000)⟩⟩,
    .regular ⟨.polynomial 8,[19,
    6,
    16,
    521,
    558],⟨areaIndex (3,5,7),true,(207023/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (3,5,7),true,(207023/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(103113/500000)⟩,
    ⟨areaIndex (4,7,9),true,(3991/31250)⟩,
    ⟨areaIndex (0,2,6),true,(57457/500000)⟩,
    ⟨areaIndex (0,5,8),true,(150373/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(9553/50000)⟩,
    ⟨areaIndex (6,7,8),false,(220183/500000)⟩,
    ⟨areaIndex (5,7,8),true,(436593/1000000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.polynomial 33,[23,
    2,
    28,
    518,
    34],⟨areaIndex (0,4,9),true,(119381/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[19,
    17,
    44,
    564,
    560],⟨areaIndex (0,4,6),true,(6977/40000)⟩⟩,
    .regular ⟨.polynomial 9,[565,
    10,
    18,
    48,
    8],⟨areaIndex (0,5,6),true,(88019/500000)⟩⟩,
    .regular ⟨.polynomial 40,[563,
    507,
    560,
    41,
    36],⟨areaIndex (7,8,9),true,(83549/500000)⟩⟩,
    .regular ⟨.polynomial 34,[94,
    14,
    544,
    537,
    36],⟨areaIndex (1,4,6),true,(112033/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[95,
    13,
    545,
    537,
    37],⟨areaIndex (1,5,6),true,(1958/15625)⟩⟩,
    .regular ⟨.polynomial 36,[19,
    524,
    33,
    533,
    42],⟨areaIndex (1,4,9),true,(159579/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[477,
    16,
    506,
    46,
    13],⟨areaIndex (2,4,7),true,(64807/500000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,4,7),true,(64807/500000)⟩,
    ⟨areaIndex (1,4,9),true,(159579/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(1958/15625)⟩,
    ⟨areaIndex (1,4,6),true,(112033/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(83549/500000)⟩,
    ⟨areaIndex (0,5,6),true,(88019/500000)⟩,
    ⟨areaIndex (0,4,6),true,(6977/40000)⟩,
    ⟨areaIndex (0,4,9),true,(119381/1000000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.polynomial 37,[540,
    46,
    478,
    16,
    40],⟨areaIndex (5,6,7),true,(136519/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[49,
    17,
    40,
    0,
    15],⟨areaIndex (3,5,6),true,(82131/500000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [23,
    591] ⟨areaIndex (0,3,9),true,(68081/500000)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [21,
    44] ⟨areaIndex (0,4,8),true,(71289/500000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [52,
    548] ⟨areaIndex (2,3,6),true,(105883/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[594,
    564,
    586,
    593,
    12,
    6,
    540],⟨areaIndex (4,6,9),true,(2153/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[590,
    546,
    11,
    17,
    589,
    25],⟨areaIndex (2,6,8),true,(15419/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[591,
    547,
    12,
    18,
    35,
    552,
    15],⟨areaIndex (3,6,7),true,(70561/500000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (3,6,7),true,(70561/500000)⟩,
    ⟨areaIndex (2,6,8),true,(15419/100000)⟩,
    ⟨areaIndex (4,6,9),true,(2153/20000)⟩,
    ⟨areaIndex (2,3,6),true,(105883/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(71289/500000)⟩,
    ⟨areaIndex (0,3,9),true,(68081/500000)⟩,
    ⟨areaIndex (3,5,6),true,(82131/500000)⟩,
    ⟨areaIndex (5,6,7),true,(136519/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[592,
    548,
    13,
    19,
    34,
    8,
    535],⟨areaIndex (4,6,7),true,(142567/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[593,
    549,
    14,
    20,
    577,
    516,
    24],⟨areaIndex (6,7,8),true,(6319/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[51,
    522,
    575,
    47,
    591,
    587],⟨areaIndex (0,3,9),false,(215673/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[52,
    523,
    576,
    48,
    594,
    4],⟨areaIndex (2,8,9),true,(1871/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[53,
    524,
    577,
    49,
    21,
    10,
    545],⟨areaIndex (3,5,9),false,(151787/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[54,
    525,
    578,
    50,
    38,
    12,
    529],⟨areaIndex (5,7,9),false,(468061/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[581,
    4,
    38,
    585,
    581],⟨areaIndex (0,6,8),false,(263143/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[582,
    5,
    39,
    586,
    597,
    522],⟨areaIndex (2,6,8),false,(414663/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (2,6,8),false,(414663/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(263143/500000)⟩,
    ⟨areaIndex (5,7,9),false,(468061/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(151787/500000)⟩,
    ⟨areaIndex (2,8,9),true,(1871/12500)⟩,
    ⟨areaIndex (0,3,9),false,(215673/500000)⟩,
    ⟨areaIndex (6,7,8),true,(6319/25000)⟩,
    ⟨areaIndex (4,6,7),true,(142567/1000000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[569,
    7,
    565,
    19,
    37,
    551,
    59],⟨areaIndex (3,6,9),true,(135781/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[553,
    537,
    546,
    552,
    598,
    23,
    41],⟨areaIndex (0,6,9),true,(38171/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[554,
    538,
    547,
    553,
    46,
    44,
    586],⟨areaIndex (0,7,9),true,(51121/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[555,
    539,
    548,
    554,
    42,
    574,
    39],⟨areaIndex (1,5,9),true,(99569/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[556,
    540,
    549,
    555,
    33,
    562,
    39],⟨areaIndex (2,5,9),true,(21131/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[557,
    541,
    550,
    556,
    19,
    549,
    37],⟨areaIndex (5,6,9),true,(150417/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[558,
    542,
    551,
    557,
    30,
    549,
    37],⟨areaIndex (5,7,9),true,(88249/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[545,
    27,
    543,
    33,
    599,
    48,
    35],⟨areaIndex (0,5,9),true,(139733/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,5,9),true,(139733/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(88249/500000)⟩,
    ⟨areaIndex (5,6,9),true,(150417/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(21131/125000)⟩,
    ⟨areaIndex (1,5,9),true,(99569/500000)⟩,
    ⟨areaIndex (0,7,9),true,(51121/125000)⟩,
    ⟨areaIndex (0,6,9),true,(38171/250000)⟩,
    ⟨areaIndex (3,6,9),true,(135781/1000000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 15,[605,
    35,
    19],⟨areaIndex (0,2,3),true,(313797/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[30,
    36,
    565],⟨areaIndex (0,2,5),true,(23997/62500)⟩⟩,
    .regular ⟨.polynomial 17,[607,
    597,
    18],⟨areaIndex (0,3,7),true,(163561/500000)⟩⟩,
    .regular ⟨.polynomial 18,[592,
    24,
    556],⟨areaIndex (0,3,8),true,(161081/500000)⟩⟩,
    .regular ⟨.polynomial 19,[34,
    599,
    19],⟨areaIndex (0,4,7),true,(51249/125000)⟩⟩,
    .regular ⟨.polynomial 20,[34,
    600,
    28],⟨areaIndex (0,5,7),true,(405557/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[595,
    12,
    542],⟨areaIndex (0,6,8),true,(84671/250000)⟩⟩,
    .regular ⟨.polynomial 23,[33,
    590,
    29],⟨areaIndex (1,3,5),true,(191287/500000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (1,3,5),true,(191287/500000)⟩,
    ⟨areaIndex (0,6,8),true,(84671/250000)⟩,
    ⟨areaIndex (0,5,7),true,(405557/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(51249/125000)⟩,
    ⟨areaIndex (0,3,8),true,(161081/500000)⟩,
    ⟨areaIndex (0,3,7),true,(163561/500000)⟩,
    ⟨areaIndex (0,2,5),true,(23997/62500)⟩,
    ⟨areaIndex (0,2,3),true,(313797/1000000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.polynomial 25,[591,
    579,
    15],⟨areaIndex (1,3,9),true,(321781/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[579,
    13,
    548],⟨areaIndex (1,5,8),true,(192569/500000)⟩⟩,
    .regular ⟨.polynomial 27,[22,
    13,
    549],⟨areaIndex (2,5,8),true,(25733/62500)⟩⟩,
    .regular ⟨.polynomial 28,[555,
    29,
    547],⟨areaIndex (4,6,8),true,(5873/20000)⟩⟩,
    .regular ⟨.polynomial 29,[556,
    46,
    40],⟨areaIndex (4,7,8),true,(38781/100000)⟩⟩,
    .regular ⟨.polynomial 30,[552,
    15,
    549],⟨areaIndex (5,6,8),true,(336417/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[553,
    15,
    42],⟨areaIndex (5,7,8),true,(109149/250000)⟩⟩,
    .regular ⟨.polynomial 0,[606,
    610,
    8],⟨areaIndex (6,7,8),false,(220181/500000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (6,7,8),false,(220181/500000)⟩,
    ⟨areaIndex (5,7,8),true,(109149/250000)⟩,
    ⟨areaIndex (5,6,8),true,(336417/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(38781/100000)⟩,
    ⟨areaIndex (4,6,8),true,(5873/20000)⟩,
    ⟨areaIndex (2,5,8),true,(25733/62500)⟩,
    ⟨areaIndex (1,5,8),true,(192569/500000)⟩,
    ⟨areaIndex (1,3,9),true,(321781/1000000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.polynomial 2,[15,
    5,
    14,
    110,
    622],⟨areaIndex (2,3,5),true,(23883/125000)⟩⟩,
    .regular ⟨.polynomial 4,[624,
    571,
    13,
    548,
    608],⟨areaIndex (2,3,8),true,(122911/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    38,
    625,
    618,
    628],⟨areaIndex (0,5,8),true,(18797/125000)⟩⟩,
    .regular ⟨.polynomial 32,[50,
    86,
    24,
    578,
    32],⟨areaIndex (4,7,9),true,(127717/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[17,
    1,
    16,
    14,
    611],⟨areaIndex (0,3,5),true,(103117/500000)⟩⟩,
    .regular ⟨.polynomial 8,[18,
    6,
    15,
    575,
    612],⟨areaIndex (3,5,7),true,(103513/500000)⟩⟩,
    .regular ⟨.polynomial 33,[22,
    2,
    27,
    572,
    32],⟨areaIndex (0,4,9),true,(59693/500000)⟩⟩,
    .regular ⟨.polynomial 41,[18,
    16,
    43,
    618,
    614],⟨areaIndex (0,4,6),true,(174437/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,4,6),true,(174437/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(59693/500000)⟩,
    ⟨areaIndex (3,5,7),true,(103513/500000)⟩,
    ⟨areaIndex (0,3,5),true,(103117/500000)⟩,
    ⟨areaIndex (4,7,9),true,(127717/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(18797/125000)⟩,
    ⟨areaIndex (2,3,8),true,(122911/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(23883/125000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.polynomial 9,[619,
    10,
    17,
    47,
    8],⟨areaIndex (0,5,6),true,(35209/200000)⟩⟩,
    .regular ⟨.polynomial 34,[147,
    13,
    597,
    590,
    33],⟨areaIndex (1,4,6),true,(112037/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[148,
    12,
    598,
    590,
    34],⟨areaIndex (1,5,6),true,(31329/250000)⟩⟩,
    .regular ⟨.polynomial 36,[18,
    577,
    31,
    586,
    38],⟨areaIndex (1,4,9),true,(159583/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[530,
    15,
    559,
    43,
    12],⟨areaIndex (2,4,7),true,(129619/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[593,
    43,
    531,
    15,
    37],⟨areaIndex (5,6,7),true,(136523/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[46,
    16,
    93,
    0,
    14],⟨areaIndex (3,5,6),true,(164267/1000000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [22,
    644] ⟨areaIndex (0,3,9),true,(136163/1000000)⟩]
def state70 : List Endpoint := [⟨areaIndex (0,3,9),true,(136163/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(164267/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(136523/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(129619/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(159583/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(31329/250000)⟩,
    ⟨areaIndex (1,4,6),true,(112037/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(35209/200000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [20,
    41] ⟨areaIndex (0,4,8),true,(7129/50000)⟩,
    .support 14 ⟨areaIndex (3,6,7),areaIndex (2,3,7),areaIndex (2,3,6),(1023/1000)⟩ [49,
    601] ⟨areaIndex (2,3,6),true,(21177/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[647,
    617,
    639,
    646,
    11,
    6,
    593],⟨areaIndex (4,6,9),true,(107651/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[643,
    599,
    10,
    70,
    30,
    6,
    586],⟨areaIndex (4,6,7),true,(142571/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[644,
    600,
    11,
    71,
    628,
    567,
    21],⟨areaIndex (6,7,8),true,(252761/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[46,
    573,
    626,
    43,
    16,
    6,
    594],⟨areaIndex (3,5,9),false,(303571/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[47,
    574,
    627,
    44,
    35,
    54,
    592],⟨areaIndex (3,7,9),true,(1143/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[48,
    575,
    628,
    45,
    33,
    9,
    579],⟨areaIndex (5,7,9),false,(468057/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (5,7,9),false,(468057/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(1143/8000)⟩,
    ⟨areaIndex (3,5,9),false,(303571/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(252761/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(142571/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(107651/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(21177/200000)⟩,
    ⟨areaIndex (0,4,8),true,(7129/50000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[631,
    3,
    33,
    635,
    631],⟨areaIndex (0,6,8),false,(105257/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[632,
    4,
    34,
    636,
    647,
    572],⟨areaIndex (2,6,8),false,(207329/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[630,
    606,
    15,
    164,
    88,
    24,
    600],⟨areaIndex (3,6,8),true,(22763/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[620,
    7,
    616,
    17,
    34,
    602,
    4],⟨areaIndex (3,6,9),true,(67891/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[604,
    588,
    597,
    603,
    649,
    20,
    37],⟨areaIndex (0,6,9),true,(152687/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[605,
    589,
    598,
    604,
    42,
    40,
    637],⟨areaIndex (0,7,9),true,(204487/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[606,
    590,
    599,
    605,
    38,
    625,
    36],⟨areaIndex (1,5,9),true,(199141/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[607,
    591,
    600,
    606,
    30,
    613,
    36],⟨areaIndex (2,5,9),true,(169049/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (2,5,9),true,(169049/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(199141/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(204487/500000)⟩,
    ⟨areaIndex (0,6,9),true,(152687/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(67891/500000)⟩,
    ⟨areaIndex (3,6,8),true,(22763/125000)⟩,
    ⟨areaIndex (2,6,8),false,(207329/500000)⟩,
    ⟨areaIndex (0,6,8),false,(105257/200000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[608,
    592,
    601,
    607,
    17,
    600,
    34],⟨areaIndex (5,6,9),true,(75209/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[609,
    593,
    602,
    608,
    27,
    600,
    34],⟨areaIndex (5,7,9),true,(176499/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[596,
    78,
    594,
    30,
    650,
    44,
    31],⟨areaIndex (0,5,9),true,(17467/125000)⟩⟩,
    .regular ⟨.polynomial 16,[26,
    86,
    615],⟨areaIndex (0,2,5),true,(383959/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[641,
    20,
    605],⟨areaIndex (0,3,8),true,(322163/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[29,
    648,
    17],⟨areaIndex (0,4,7),true,(51251/125000)⟩⟩,
    .regular ⟨.polynomial 20,[29,
    649,
    24],⟨areaIndex (0,5,7),true,(6337/15625)⟩⟩,
    .regular ⟨.polynomial 21,[644,
    10,
    591],⟨areaIndex (0,6,8),true,(338687/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,6,8),true,(338687/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(6337/15625)⟩,
    ⟨areaIndex (0,4,7),true,(51251/125000)⟩,
    ⟨areaIndex (0,3,8),true,(322163/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(383959/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(17467/125000)⟩,
    ⟨areaIndex (5,7,9),true,(176499/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(75209/500000)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.polynomial 23,[29,
    639,
    25],⟨areaIndex (1,3,5),true,(382583/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[640,
    629,
    14],⟨areaIndex (1,3,8),true,(46013/125000)⟩⟩,
    .regular ⟨.polynomial 25,[641,
    629,
    14],⟨areaIndex (1,3,9),true,(160891/500000)⟩⟩,
    .regular ⟨.polynomial 26,[629,
    12,
    598],⟨areaIndex (1,5,8),true,(385141/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[72,
    12,
    599],⟨areaIndex (2,5,8),true,(411729/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[605,
    26,
    597],⟨areaIndex (4,6,8),true,(293651/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[606,
    42,
    90],⟨areaIndex (4,7,8),true,(77563/200000)⟩⟩,
    .regular ⟨.polynomial 30,[602,
    14,
    599],⟨areaIndex (5,6,8),true,(168209/500000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (5,6,8),true,(168209/500000)⟩,
    ⟨areaIndex (4,7,8),true,(77563/200000)⟩,
    ⟨areaIndex (4,6,8),true,(293651/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(411729/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(385141/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(160891/500000)⟩,
    ⟨areaIndex (1,3,8),true,(46013/125000)⟩,
    ⟨areaIndex (1,3,5),true,(382583/1000000)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step := [.regular ⟨.polynomial 31,[603,
    14,
    92],⟨areaIndex (5,7,8),true,(436597/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[656,
    660,
    9],⟨areaIndex (6,7,8),false,(440359/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[14,
    33,
    673,
    666,
    676],⟨areaIndex (0,5,8),true,(75189/500000)⟩⟩,
    .regular ⟨.polynomial 6,[540,
    11,
    674,
    662,
    658],⟨areaIndex (0,2,6),true,(22983/200000)⟩⟩,
    .regular ⟨.polynomial 32,[45,
    29,
    22,
    627,
    81],⟨areaIndex (4,7,9),true,(3193/25000)⟩⟩,
    .regular ⟨.polynomial 7,[66,
    2,
    16,
    14,
    660],⟨areaIndex (0,3,5),true,(1289/6250)⟩⟩,
    .regular ⟨.polynomial 8,[67,
    5,
    15,
    624,
    661],⟨areaIndex (3,5,7),true,(51757/250000)⟩⟩,
    .regular ⟨.polynomial 33,[20,
    2,
    25,
    621,
    31],⟨areaIndex (0,4,9),true,(11939/100000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (0,4,9),true,(11939/100000)⟩,
    ⟨areaIndex (3,5,7),true,(51757/250000)⟩,
    ⟨areaIndex (0,3,5),true,(1289/6250)⟩,
    ⟨areaIndex (4,7,9),true,(3193/25000)⟩,
    ⟨areaIndex (0,2,6),true,(22983/200000)⟩,
    ⟨areaIndex (0,5,8),true,(75189/500000)⟩,
    ⟨areaIndex (6,7,8),false,(440359/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(436597/1000000)⟩] ++ state74
theorem checked75 : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step := [.regular ⟨.polynomial 41,[18,
    16,
    39,
    667,
    663],⟨areaIndex (0,4,6),true,(34889/200000)⟩⟩,
    .regular ⟨.polynomial 9,[668,
    9,
    17,
    43,
    7],⟨areaIndex (0,5,6),true,(3521/20000)⟩⟩,
    .regular ⟨.polynomial 40,[666,
    610,
    663,
    37,
    33],⟨areaIndex (7,8,9),true,(167099/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[197,
    13,
    647,
    640,
    33],⟨areaIndex (1,4,6),true,(56019/500000)⟩⟩,
    .regular ⟨.polynomial 35,[198,
    12,
    648,
    640,
    34],⟨areaIndex (1,5,6),true,(62659/500000)⟩⟩,
    .regular ⟨.polynomial 36,[18,
    627,
    30,
    636,
    39],⟨areaIndex (1,4,9),true,(79793/500000)⟩⟩,
    .regular ⟨.polynomial 10,[580,
    15,
    609,
    42,
    12],⟨areaIndex (2,4,7),true,(64811/500000)⟩⟩,
    .regular ⟨.polynomial 37,[643,
    42,
    581,
    15,
    37],⟨areaIndex (5,6,7),true,(5461/40000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (5,6,7),true,(5461/40000)⟩,
    ⟨areaIndex (2,4,7),true,(64811/500000)⟩,
    ⟨areaIndex (1,4,9),true,(79793/500000)⟩,
    ⟨areaIndex (1,5,6),true,(62659/500000)⟩,
    ⟨areaIndex (1,4,6),true,(56019/500000)⟩,
    ⟨areaIndex (7,8,9),true,(167099/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(3521/20000)⟩,
    ⟨areaIndex (0,4,6),true,(34889/200000)⟩] ++ state75
theorem checked76 : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step := [.regular ⟨.polynomial 11,[96,
    16,
    37,
    0,
    14],⟨areaIndex (3,5,6),true,(164269/1000000)⟩⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [19,
    40] ⟨areaIndex (0,4,8),true,(142581/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[695,
    665,
    687,
    694,
    10,
    4,
    641],⟨areaIndex (4,6,9),true,(26913/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[691,
    647,
    9,
    15,
    690,
    22],⟨areaIndex (2,6,8),true,(154191/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[692,
    648,
    10,
    16,
    81,
    653,
    13],⟨areaIndex (3,6,7),true,(141123/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[693,
    649,
    11,
    17,
    31,
    6,
    636],⟨areaIndex (4,6,7),true,(5703/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[45,
    622,
    675,
    41,
    691,
    687],⟨areaIndex (0,3,9),false,(86269/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[46,
    623,
    676,
    42,
    17,
    6,
    644],⟨areaIndex (3,5,9),false,(303569/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (3,5,9),false,(303569/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(86269/200000)⟩,
    ⟨areaIndex (4,6,7),true,(5703/40000)⟩,
    ⟨areaIndex (3,6,7),true,(141123/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(154191/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(26913/250000)⟩,
    ⟨areaIndex (0,4,8),true,(142581/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(164269/1000000)⟩] ++ state76
theorem checked77 : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[47,
    624,
    677,
    43,
    33,
    8,
    628],⟨areaIndex (5,7,9),false,(234027/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[680,
    52,
    33,
    684,
    695,
    620],⟨areaIndex (2,6,8),false,(82931/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[667,
    4,
    663,
    14,
    31,
    649,
    51],⟨areaIndex (3,6,9),true,(16973/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[651,
    635,
    644,
    650,
    696,
    18,
    35],⟨areaIndex (0,6,9),true,(152689/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[652,
    636,
    645,
    651,
    89,
    38,
    684],⟨areaIndex (0,7,9),true,(408977/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[653,
    637,
    646,
    652,
    36,
    672,
    33],⟨areaIndex (1,5,9),true,(199143/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[654,
    638,
    647,
    653,
    60,
    659,
    10],⟨areaIndex (2,6,9),true,(26629/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[641,
    20,
    639,
    26,
    695,
    40,
    28],⟨areaIndex (0,5,9),true,(69869/500000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (0,5,9),true,(69869/500000)⟩,
    ⟨areaIndex (2,6,9),true,(26629/250000)⟩,
    ⟨areaIndex (1,5,9),true,(199143/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(408977/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(152689/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(16973/125000)⟩,
    ⟨areaIndex (2,6,8),false,(82931/200000)⟩,
    ⟨areaIndex (5,7,9),false,(234027/500000)⟩] ++ state77
theorem checked78 : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step := [.regular ⟨.polynomial 15,[701,
    28,
    62],⟨areaIndex (0,2,3),true,(1569/5000)⟩⟩,
    .regular ⟨.polynomial 16,[23,
    29,
    661],⟨areaIndex (0,2,5),true,(76793/200000)⟩⟩,
    .regular ⟨.polynomial 17,[703,
    693,
    13],⟨areaIndex (0,3,7),true,(327123/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[26,
    694,
    13],⟨areaIndex (0,4,7),true,(20501/50000)⟩⟩,
    .regular ⟨.polynomial 20,[26,
    695,
    20],⟨areaIndex (0,5,7),true,(16223/40000)⟩⟩,
    .regular ⟨.polynomial 21,[690,
    9,
    637],⟨areaIndex (0,6,8),true,(338689/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[224,
    673,
    7],⟨areaIndex (1,2,9),true,(32827/100000)⟩⟩,
    .regular ⟨.polynomial 23,[26,
    686,
    22],⟨areaIndex (1,3,5),true,(382587/1000000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (1,3,5),true,(382587/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(32827/100000)⟩,
    ⟨areaIndex (0,6,8),true,(338689/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(16223/40000)⟩,
    ⟨areaIndex (0,4,7),true,(20501/50000)⟩,
    ⟨areaIndex (0,3,7),true,(327123/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(76793/200000)⟩,
    ⟨areaIndex (0,2,3),true,(1569/5000)⟩] ++ state78
theorem checked79 : replayFast facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step := [.regular ⟨.polynomial 25,[687,
    675,
    13],⟨areaIndex (1,3,9),true,(40223/125000)⟩⟩,
    .regular ⟨.polynomial 26,[675,
    11,
    644],⟨areaIndex (1,5,8),true,(385143/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[650,
    23,
    642],⟨areaIndex (4,6,8),true,(73413/250000)⟩⟩,
    .regular ⟨.polynomial 29,[651,
    38,
    32],⟨areaIndex (4,7,8),true,(387819/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[647,
    58,
    33],⟨areaIndex (5,7,8),true,(218299/500000)⟩⟩,
    .regular ⟨.polynomial 0,[700,
    704,
    7],⟨areaIndex (6,7,8),false,(440357/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[13,
    49,
    12,
    92,
    716],⟨areaIndex (2,3,5),true,(47767/250000)⟩⟩,
    .regular ⟨.polynomial 5,[13,
    29,
    718,
    711,
    721],⟨areaIndex (0,5,8),true,(150379/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,5,8),true,(150379/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(47767/250000)⟩,
    ⟨areaIndex (6,7,8),false,(440357/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(218299/500000)⟩,
    ⟨areaIndex (4,7,8),true,(387819/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(73413/250000)⟩,
    ⟨areaIndex (1,5,8),true,(385143/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(40223/125000)⟩] ++ state79
theorem checked80 : replayFast facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step := [.regular ⟨.polynomial 32,[40,
    73,
    19,
    671,
    25],⟨areaIndex (4,7,9),true,(127723/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[14,
    1,
    60,
    12,
    704],⟨areaIndex (0,3,5),true,(206243/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[15,
    5,
    13,
    668,
    705],⟨areaIndex (3,5,7),true,(20703/100000)⟩⟩,
    .regular ⟨.polynomial 33,[19,
    2,
    22,
    665,
    26],⟨areaIndex (0,4,9),true,(119393/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[16,
    14,
    34,
    711,
    707],⟨areaIndex (0,4,6),true,(174451/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[712,
    53,
    15,
    37,
    7],⟨areaIndex (0,5,6),true,(176053/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[240,
    11,
    690,
    683,
    28],⟨areaIndex (1,4,6),true,(112039/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[241,
    55,
    691,
    683,
    29],⟨areaIndex (1,5,6),true,(125319/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (1,5,6),true,(125319/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(112039/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176053/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174451/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119393/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(20703/100000)⟩,
    ⟨areaIndex (0,3,5),true,(206243/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(127723/1000000)⟩] ++ state80
theorem checked81 : replayFast facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step := [.regular ⟨.polynomial 36,[15,
    670,
    26,
    679,
    32],⟨areaIndex (1,4,9),true,(39897/250000)⟩⟩,
    .regular ⟨.polynomial 10,[623,
    13,
    652,
    35,
    11],⟨areaIndex (2,4,7),true,(1037/8000)⟩⟩,
    .regular ⟨.polynomial 37,[686,
    85,
    624,
    58,
    32],⟨areaIndex (5,6,7),true,(68263/500000)⟩⟩,
    .regular ⟨.polynomial 11,[38,
    59,
    80,
    0,
    13],⟨areaIndex (3,5,6),true,(164271/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[737,
    707,
    729,
    736,
    8,
    3,
    683],⟨areaIndex (4,6,9),true,(107653/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[733,
    689,
    7,
    57,
    25,
    3,
    676],⟨areaIndex (4,6,7),true,(142577/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[85,
    662,
    715,
    34,
    12,
    2,
    683],⟨areaIndex (3,5,9),false,(18973/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[86,
    663,
    716,
    35,
    26,
    4,
    667],⟨areaIndex (5,7,9),false,(468053/1000000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (5,7,9),false,(468053/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(18973/62500)⟩,
    ⟨areaIndex (4,6,7),true,(142577/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(107653/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(164271/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(68263/500000)⟩,
    ⟨areaIndex (2,4,7),true,(1037/8000)⟩,
    ⟨areaIndex (1,4,9),true,(39897/250000)⟩] ++ state81
theorem checked82 : replayFast facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[719,
    91,
    26,
    723,
    734,
    659],⟨areaIndex (2,6,8),false,(103663/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[706,
    3,
    702,
    10,
    24,
    688,
    90],⟨areaIndex (3,6,9),true,(27157/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[690,
    674,
    683,
    689,
    735,
    13,
    28],⟨areaIndex (0,6,9),true,(152691/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[691,
    675,
    684,
    690,
    32,
    31,
    723],⟨areaIndex (0,7,9),true,(20449/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[692,
    676,
    685,
    691,
    28,
    711,
    26],⟨areaIndex (1,5,9),true,(24893/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[693,
    677,
    686,
    692,
    22,
    699,
    72],⟨areaIndex (2,5,9),true,(3381/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[694,
    678,
    687,
    693,
    10,
    686,
    70],⟨areaIndex (5,6,9),true,(150419/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[695,
    679,
    688,
    694,
    20,
    686,
    26],⟨areaIndex (5,7,9),true,(353/2000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (5,7,9),true,(353/2000)⟩,
    ⟨areaIndex (5,6,9),true,(150419/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(3381/20000)⟩,
    ⟨areaIndex (1,5,9),true,(24893/125000)⟩,
    ⟨areaIndex (0,7,9),true,(20449/50000)⟩,
    ⟨areaIndex (0,6,9),true,(152691/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(27157/200000)⟩,
    ⟨areaIndex (2,6,8),false,(103663/250000)⟩] ++ state82
theorem checked83 : replayFast facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step := [.regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[682,
    61,
    680,
    23,
    736,
    35,
    24],⟨areaIndex (0,5,9),true,(139739/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[19,
    69,
    701],⟨areaIndex (0,2,5),true,(11999/31250)⟩⟩,
    .regular ⟨.polynomial 19,[21,
    733,
    12],⟨areaIndex (0,4,7),true,(102507/250000)⟩⟩,
    .regular ⟨.polynomial 20,[21,
    734,
    16],⟨areaIndex (0,5,7),true,(405579/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[729,
    9,
    676],⟨areaIndex (0,6,8),true,(338691/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[21,
    724,
    17],⟨areaIndex (1,3,5),true,(38259/100000)⟩⟩,
    .regular ⟨.polynomial 25,[725,
    713,
    12],⟨areaIndex (1,3,9),true,(64357/200000)⟩⟩,
    .regular ⟨.polynomial 26,[713,
    10,
    682],⟨areaIndex (1,5,8),true,(48143/125000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (1,5,8),true,(48143/125000)⟩,
    ⟨areaIndex (1,3,9),true,(64357/200000)⟩,
    ⟨areaIndex (1,3,5),true,(38259/100000)⟩,
    ⟨areaIndex (0,6,8),true,(338691/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(405579/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(102507/250000)⟩,
    ⟨areaIndex (0,2,5),true,(11999/31250)⟩,
    ⟨areaIndex (0,5,9),true,(139739/1000000)⟩] ++ state83
theorem checked84 : replayFast facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step := [.regular ⟨.polynomial 28,[688,
    19,
    680],⟨areaIndex (4,6,8),true,(293653/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[689,
    32,
    70],⟨areaIndex (4,7,8),true,(193911/500000)⟩⟩,
    .regular ⟨.polynomial 30,[685,
    11,
    682],⟨areaIndex (5,6,8),true,(336419/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[686,
    11,
    72],⟨areaIndex (5,7,8),true,(436599/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[739,
    743,
    7],⟨areaIndex (6,7,8),false,(88071/200000)⟩⟩,
    .regular ⟨.polynomial 5,[11,
    67,
    756,
    749,
    759],⟨areaIndex (0,5,8),true,(7519/50000)⟩⟩,
    .regular ⟨.polynomial 32,[34,
    111,
    18,
    709,
    63],⟨areaIndex (4,7,9),true,(31931/250000)⟩⟩,
    .regular ⟨.polynomial 33,[14,
    0,
    19,
    701,
    23],⟨areaIndex (0,4,9),true,(59697/500000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (0,4,9),true,(59697/500000)⟩,
    ⟨areaIndex (4,7,9),true,(31931/250000)⟩,
    ⟨areaIndex (0,5,8),true,(7519/50000)⟩,
    ⟨areaIndex (6,7,8),false,(88071/200000)⟩,
    ⟨areaIndex (5,7,8),true,(436599/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(336419/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(193911/500000)⟩,
    ⟨areaIndex (4,6,8),true,(293653/1000000)⟩] ++ state84
theorem checked85 : replayFast facts clauses state84 steps85 = some state85 := by decide +kernel

def steps86 : List Step := [.regular ⟨.polynomial 41,[13,
    11,
    70,
    747,
    743],⟨areaIndex (0,4,6),true,(34891/200000)⟩⟩,
    .regular ⟨.polynomial 9,[748,
    6,
    12,
    30,
    4],⟨areaIndex (0,5,6),true,(35211/200000)⟩⟩,
    .regular ⟨.polynomial 35,[276,
    7,
    726,
    718,
    25],⟨areaIndex (1,5,6),true,(3133/25000)⟩⟩,
    .regular ⟨.polynomial 10,[657,
    9,
    686,
    29,
    6],⟨areaIndex (2,4,7),true,(129627/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[720,
    119,
    658,
    9,
    27],⟨areaIndex (5,6,7),true,(136527/1000000)⟩⟩,
    .support 12 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [14,
    770] ⟨areaIndex (0,3,9),true,(27233/200000)⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [13,
    117] ⟨areaIndex (0,4,8),true,(71291/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[767,
    723,
    5,
    91,
    20,
    3,
    710],⟨areaIndex (4,6,7),true,(142579/1000000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (4,6,7),true,(142579/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(71291/500000)⟩,
    ⟨areaIndex (0,3,9),true,(27233/200000)⟩,
    ⟨areaIndex (5,6,7),true,(136527/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(129627/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(3133/25000)⟩,
    ⟨areaIndex (0,5,6),true,(35211/200000)⟩,
    ⟨areaIndex (0,4,6),true,(34891/200000)⟩] ++ state85
theorem checked86 : replayFast facts clauses state85 steps86 = some state86 := by decide +kernel

def steps87 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[768,
    724,
    6,
    92,
    752,
    691,
    12],⟨areaIndex (6,7,8),true,(126381/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[120,
    697,
    750,
    30,
    21,
    4,
    701],⟨areaIndex (5,7,9),false,(117013/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[753,
    1,
    21,
    757,
    753],⟨areaIndex (0,6,8),false,(131571/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[754,
    2,
    22,
    758,
    769,
    694],⟨areaIndex (2,6,8),false,(8293/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[724,
    708,
    717,
    723,
    769,
    11,
    23],⟨areaIndex (0,6,9),true,(38173/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[725,
    709,
    718,
    724,
    66,
    26,
    757],⟨areaIndex (0,7,9),true,(408981/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[726,
    710,
    719,
    725,
    24,
    745,
    22],⟨areaIndex (1,5,9),true,(39829/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[713,
    92,
    711,
    16,
    767,
    27,
    17],⟨areaIndex (0,5,9),true,(6987/50000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (0,5,9),true,(6987/50000)⟩,
    ⟨areaIndex (1,5,9),true,(39829/200000)⟩,
    ⟨areaIndex (0,7,9),true,(408981/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(38173/250000)⟩,
    ⟨areaIndex (2,6,8),false,(8293/20000)⟩,
    ⟨areaIndex (0,6,8),false,(131571/250000)⟩,
    ⟨areaIndex (5,7,9),false,(117013/250000)⟩,
    ⟨areaIndex (6,7,8),true,(126381/500000)⟩] ++ state86
theorem checked87 : replayFast facts clauses state86 steps87 = some state87 := by decide +kernel

def steps88 : List Step := [.regular ⟨.polynomial 16,[14,
    100,
    732],⟨areaIndex (0,2,5),true,(38397/100000)⟩⟩,
    .regular ⟨.polynomial 18,[758,
    11,
    722],⟨areaIndex (0,3,8),true,(64433/200000)⟩⟩,
    .regular ⟨.polynomial 19,[17,
    765,
    10],⟨areaIndex (0,4,7),true,(205017/500000)⟩⟩,
    .regular ⟨.polynomial 20,[17,
    766,
    14],⟨areaIndex (0,5,7),true,(202791/500000)⟩⟩,
    .regular ⟨.polynomial 21,[761,
    7,
    708],⟨areaIndex (0,6,8),true,(84673/250000)⟩⟩,
    .regular ⟨.polynomial 26,[743,
    6,
    712],⟨areaIndex (1,5,8),true,(77029/200000)⟩⟩,
    .regular ⟨.polynomial 29,[718,
    23,
    99],⟨areaIndex (4,7,8),true,(387823/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[766,
    770,
    2],⟨areaIndex (6,7,8),false,(220177/500000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (6,7,8),false,(220177/500000)⟩,
    ⟨areaIndex (4,7,8),true,(387823/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(77029/200000)⟩,
    ⟨areaIndex (0,6,8),true,(84673/250000)⟩,
    ⟨areaIndex (0,5,7),true,(202791/500000)⟩,
    ⟨areaIndex (0,4,7),true,(205017/500000)⟩,
    ⟨areaIndex (0,3,8),true,(64433/200000)⟩,
    ⟨areaIndex (0,2,5),true,(38397/100000)⟩] ++ state87
theorem checked88 : replayFast facts clauses state87 steps88 = some state88 := by decide +kernel

def steps89 : List Step := [.regular ⟨.polynomial 5,[7,
    17,
    783,
    776,
    786],⟨areaIndex (0,5,8),true,(150381/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[784,
    713,
    766,
    93,
    14],⟨areaIndex (2,8,9),true,(149681/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[26,
    139,
    12,
    737,
    91],⟨areaIndex (4,7,9),true,(5109/40000)⟩⟩,
    .regular ⟨.polynomial 7,[80,
    2,
    9,
    7,
    770],⟨areaIndex (0,3,5),true,(206247/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[12,
    1,
    14,
    730,
    18],⟨areaIndex (0,4,9),true,(23879/200000)⟩⟩,
    .regular ⟨.polynomial 41,[10,
    8,
    22,
    776,
    772],⟨areaIndex (0,4,6),true,(174457/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[777,
    35,
    9,
    25,
    6],⟨areaIndex (0,5,6),true,(176057/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[305,
    38,
    755,
    748,
    19],⟨areaIndex (1,4,6),true,(112041/1000000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (1,4,6),true,(112041/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176057/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174457/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(23879/200000)⟩,
    ⟨areaIndex (0,3,5),true,(206247/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(5109/40000)⟩,
    ⟨areaIndex (2,8,9),true,(149681/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(150381/1000000)⟩] ++ state88
theorem checked89 : replayFast facts clauses state88 steps89 = some state89 := by decide +kernel

def steps90 : List Step := [.regular ⟨.polynomial 36,[41,
    734,
    17,
    743,
    57],⟨areaIndex (1,4,9),true,(15959/100000)⟩⟩,
    .regular ⟨.polynomial 10,[687,
    10,
    716,
    25,
    9],⟨areaIndex (2,4,7),true,(32407/250000)⟩⟩,
    .regular ⟨.polynomial 37,[750,
    25,
    688,
    39,
    22],⟨areaIndex (5,6,7),true,(8533/62500)⟩⟩,
    .regular ⟨.polynomial 11,[102,
    40,
    144,
    0,
    11],⟨areaIndex (3,5,6),true,(82137/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[801,
    771,
    793,
    800,
    7,
    3,
    747],⟨areaIndex (4,6,9),true,(53827/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[797,
    753,
    6,
    121,
    18,
    3,
    740],⟨areaIndex (4,6,7),true,(7129/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[27,
    726,
    779,
    25,
    10,
    2,
    747],⟨areaIndex (3,5,9),false,(303567/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[28,
    727,
    780,
    26,
    19,
    4,
    731],⟨areaIndex (5,7,9),false,(9361/20000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (5,7,9),false,(9361/20000)⟩,
    ⟨areaIndex (3,5,9),false,(303567/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(7129/50000)⟩,
    ⟨areaIndex (4,6,9),true,(53827/500000)⟩,
    ⟨areaIndex (3,5,6),true,(82137/500000)⟩,
    ⟨areaIndex (5,6,7),true,(8533/62500)⟩,
    ⟨areaIndex (2,4,7),true,(32407/250000)⟩,
    ⟨areaIndex (1,4,9),true,(15959/100000)⟩] ++ state89
theorem checked90 : replayFast facts clauses state89 steps90 = some state90 := by decide +kernel

def steps91 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[783,
    31,
    19,
    787,
    798,
    723],⟨areaIndex (2,6,8),false,(414649/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[770,
    3,
    766,
    9,
    50,
    752,
    154],⟨areaIndex (3,6,9),true,(67893/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[754,
    738,
    747,
    753,
    95,
    23,
    786],⟨areaIndex (0,7,9),true,(408983/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[741,
    120,
    739,
    16,
    795,
    23,
    18],⟨areaIndex (0,5,9),true,(139741/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[14,
    791,
    6],⟨areaIndex (0,4,7),true,(410037/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[42,
    780,
    9],⟨areaIndex (1,3,5),true,(191297/500000)⟩⟩,
    .regular ⟨.polynomial 25,[781,
    769,
    4],⟨areaIndex (1,3,9),true,(160893/500000)⟩⟩,
    .regular ⟨.polynomial 27,[21,
    65,
    738],⟨areaIndex (2,5,8),true,(411731/1000000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (2,5,8),true,(411731/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(160893/500000)⟩,
    ⟨areaIndex (1,3,5),true,(191297/500000)⟩,
    ⟨areaIndex (0,4,7),true,(410037/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(139741/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(408983/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(67893/500000)⟩,
    ⟨areaIndex (2,6,8),false,(414649/1000000)⟩] ++ state90
theorem checked91 : replayFast facts clauses state90 steps91 = some state91 := by decide +kernel

def steps92 : List Step := [.regular ⟨.polynomial 28,[744,
    11,
    736],⟨areaIndex (4,6,8),true,(146827/500000)⟩⟩,
    .regular ⟨.polynomial 29,[745,
    22,
    126],⟨areaIndex (4,7,8),true,(24239/62500)⟩⟩,
    .regular ⟨.polynomial 32,[21,
    163,
    7,
    761,
    115],⟨areaIndex (4,7,9),true,(63863/500000)⟩⟩,
    .regular ⟨.polynomial 33,[7,
    0,
    8,
    753,
    11],⟨areaIndex (0,4,9),true,(119397/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[7,
    31,
    45,
    799,
    795],⟨areaIndex (0,4,6),true,(174459/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[800,
    58,
    32,
    18,
    29],⟨areaIndex (0,5,6),true,(88029/500000)⟩⟩,
    .regular ⟨.polynomial 34,[328,
    5,
    778,
    771,
    13],⟨areaIndex (1,4,6),true,(56021/500000)⟩⟩,
    .regular ⟨.polynomial 35,[329,
    60,
    779,
    771,
    14],⟨areaIndex (1,5,6),true,(125321/1000000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (1,5,6),true,(125321/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(56021/500000)⟩,
    ⟨areaIndex (0,5,6),true,(88029/500000)⟩,
    ⟨areaIndex (0,4,6),true,(174459/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119397/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(63863/500000)⟩,
    ⟨areaIndex (4,7,8),true,(24239/62500)⟩,
    ⟨areaIndex (4,6,8),true,(146827/500000)⟩] ++ state91
theorem checked92 : replayFast facts clauses state91 steps92 = some state92 := by decide +kernel

def steps93 : List Step := [.regular ⟨.polynomial 36,[9,
    758,
    41,
    767,
    17],⟨areaIndex (1,4,9),true,(159591/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[711,
    7,
    740,
    19,
    33],⟨areaIndex (2,4,7),true,(129629/1000000)⟩⟩,
    .support 13 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [9,
    47] ⟨areaIndex (0,4,8),true,(142583/1000000)⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[771,
    755,
    764,
    770,
    816,
    6,
    38],⟨areaIndex (0,6,9),true,(152693/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[772,
    756,
    765,
    771,
    14,
    791,
    38],⟨areaIndex (1,5,9),true,(99573/500000)⟩⟩,
    .regular ⟨.polynomial 19,[8,
    808,
    23],⟨areaIndex (0,4,7),true,(410039/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[803,
    2,
    750],⟨areaIndex (0,6,8),true,(338693/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[7,
    798,
    27],⟨areaIndex (1,3,5),true,(76519/200000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (1,3,5),true,(76519/200000)⟩,
    ⟨areaIndex (0,6,8),true,(338693/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(410039/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(99573/500000)⟩,
    ⟨areaIndex (0,6,9),true,(152693/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(142583/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(129629/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(159591/1000000)⟩] ++ state92
theorem checked93 : replayFast facts clauses state92 steps93 = some state93 := by decide +kernel

def steps94 : List Step := [.regular ⟨.polynomial 26,[786,
    3,
    755],⟨areaIndex (1,5,8),true,(192573/500000)⟩⟩,
    .regular ⟨.polynomial 29,[761,
    14,
    142],⟨areaIndex (4,7,8),true,(15513/40000)⟩⟩,
    .regular ⟨.polynomial 0,[809,
    813,
    3],⟨areaIndex (6,7,8),false,(440353/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[5,
    4,
    8,
    814,
    810],⟨areaIndex (0,4,6),true,(8723/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[828,
    784,
    14,
    152,
    6,
    10,
    771],⟨areaIndex (4,6,7),true,(142581/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[812,
    60,
    6,
    816,
    827,
    752],⟨areaIndex (2,6,8),false,(414647/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[782,
    766,
    775,
    781,
    137,
    1,
    61],⟨areaIndex (6,7,9),true,(161759/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[3,
    818,
    2],⟨areaIndex (0,4,7),true,(410041/1000000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (0,4,7),true,(410041/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(161759/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(414647/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(142581/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(8723/50000)⟩,
    ⟨areaIndex (6,7,8),false,(440353/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(15513/40000)⟩,
    ⟨areaIndex (1,5,8),true,(192573/500000)⟩] ++ state93
theorem checked94 : replayFast facts clauses state93 steps94 = some state94 := by decide +kernel

def steps95 : List Step := [.regular ⟨.polynomial 41,[0,
    9,
    13,
    819,
    815],⟨areaIndex (0,4,6),true,(174461/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[789,
    64,
    727,
    78,
    3],⟨areaIndex (5,6,7),true,(136529/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[786,
    770,
    779,
    785,
    127,
    2,
    818],⟨areaIndex (0,7,9),true,(51123/125000)⟩⟩,
    .regular ⟨.polynomial 19,[2,
    822,
    6],⟨areaIndex (0,4,7),true,(205021/500000)⟩⟩,
    .regular ⟨.polynomial 9,[823,
    81,
    13,
    2,
    9],⟨areaIndex (0,5,6),true,(176059/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[0,
    161,
    793],⟨areaIndex (0,2,5),true,(191987/500000)⟩⟩,
    .regular ⟨.polynomial 20,[1,
    825,
    4],⟨areaIndex (0,5,7),true,(101397/250000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (0,5,7),true,(101397/250000)⟩,
    ⟨areaIndex (0,2,5),true,(191987/500000)⟩,
    ⟨areaIndex (0,5,6),true,(176059/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(205021/500000)⟩,
    ⟨areaIndex (0,7,9),true,(51123/125000)⟩,
    ⟨areaIndex (5,6,7),true,(136529/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174461/1000000)⟩] ++ state94
theorem checked95 : replayFast facts clauses state94 steps95 = some state95 := by decide +kernel

def bounds : List Endpoint := state95

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage147Coordinates.final_holds S ht hg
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
  exact h96

theorem bound249 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,7,8),true,(26539/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound327 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,7),true,(98403/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1380 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,8),true,(122911/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1440 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,8),true,(22763/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1467 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,8),true,(46013/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1488 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,6),true,(22983/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1497 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (7,8,9),true,(167099/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1513 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,7),true,(141123/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1552 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,3),true,(1569/5000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1555 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,7),true,(327123/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1564 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,2,9),true,(32827/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1663 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,8),true,(336419/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1664 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,8),true,(436599/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1692 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (6,7,8),true,(126381/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1725 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,8),true,(64433/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1801 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,9),true,(160893/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1807 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,5,8),true,(411731/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1808 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,8),true,(146827/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1812 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,9),true,(63863/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1814 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,9),true,(119397/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1818 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,6),true,(56021/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1819 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,6),true,(125321/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1820 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,9),true,(159591/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1823 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,8),true,(142583/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1834 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,9),true,(152693/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1841 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),true,(338693/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1846 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,5),true,(76519/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1850 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,8),true,(192573/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1851 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,8),true,(15513/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1863 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,7),true,(142581/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1877 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (6,7,9),true,(161759/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1887 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,7),true,(136529/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1894 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,7,9),true,(51123/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1896 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,7),true,(205021/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1907 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,5),true,(191987/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1908 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,7),true,(101397/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage147Areas
