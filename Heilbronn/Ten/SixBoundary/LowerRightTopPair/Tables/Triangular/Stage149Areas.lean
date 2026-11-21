module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage148Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage149Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 149 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage149Areas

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

theorem previous148 (hg : AllHold (SFact.Holds W) Context54.given) :
    AllHold (SFact.Holds W) Context54.given := by
  have hn : Context54.given.all (Context54.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(294447371/500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (294447371/500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(313891/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2083 S ht (previous148 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(79242544939/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (79242544939/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(192131/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2085 S ht (previous148 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(72448830201/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (72448830201/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(922887542191/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (922887542191/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(13087/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1934 S ht (previous148 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(559597/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (559597/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(322491/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1818 S ht (previous148 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(691748052151/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (691748052151/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(87349/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2095 S ht (previous148 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(410449/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2100 S ht (previous148 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(14267/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2034 S ht (previous148 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(15957603719/20000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (15957603719/20000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(14949/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2068 S ht (previous148 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(88163/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2070 S ht (previous148 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(406019/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2087 S ht (previous148 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(169419/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1974 S ht (previous148 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(76419/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1968 S ht (previous148 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,7,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(436019/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (436019/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(81839/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2102 S ht (previous148 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(22640253411/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (22640253411/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(90847/125000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (90847/125000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(41041/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2022 S ht (previous148 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(76597/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2024 S ht (previous148 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(46021/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1888 S ht (previous148 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(170592676943/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (170592676943/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(80463/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1938 S ht (previous148 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(112171/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2032 S ht (previous148 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(892967/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (892967/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(160017/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1954 S ht (previous148 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(62737/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1953 S ht (previous148 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(385397/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2025 S ht (previous148 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(21191/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2071 S ht (previous148 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(30741/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1839 S ht (previous148 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(25747/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2090 S ht (previous148 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,7),true,(98409/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound322 S ht (previous148 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(1327/10000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound248 S ht (previous148 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(508863495719/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (508863495719/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(569857/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (569857/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),true,(5647/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1915 S ht (previous148 hg)

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(22771/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1874 S ht (previous148 hg)

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(5813/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1726 S ht (previous148 hg)

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(142751/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2076 S ht (previous148 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(194061/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2108 S ht (previous148 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(389350578373/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (389350578373/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(15997/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2104 S ht (previous148 hg)

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(136693/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2033 S ht (previous148 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(42073/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1943 S ht (previous148 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(54611/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound2101 S ht (previous148 hg)

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),false,(436019/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,7,8) true false [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10])] (436019/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(63213/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1995 S ht (previous148 hg)

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(32373/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage148Areas.bound1928 S ht (previous148 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage149Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),true,(32373/200000)⟩,
    ⟨areaIndex (6,7,8),true,(63213/250000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),false,(436019/500000)⟩,
    ⟨areaIndex (5,7,8),true,(54611/125000)⟩,
    ⟨areaIndex (5,6,8),true,(42073/125000)⟩,
    ⟨areaIndex (5,6,7),true,(136693/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(15997/125000)⟩,
    ⟨areaIndex (4,7,8),false,(389350578373/500000000000)⟩,
    ⟨areaIndex (4,7,8),true,(194061/500000)⟩,
    ⟨areaIndex (4,6,7),true,(142751/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(5813/62500)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(22771/125000)⟩,
    ⟨areaIndex (3,6,7),true,(5647/40000)⟩,
    ⟨areaIndex (3,5,8),false,(569857/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(508863495719/1000000000000)⟩,
    ⟨areaIndex (2,7,8),true,(1327/10000)⟩,
    ⟨areaIndex (2,6,7),true,(98409/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(25747/62500)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(30741/250000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(21191/200000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,8),true,(385397/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(62737/500000)⟩,
    ⟨areaIndex (1,4,9),true,(160017/1000000)⟩,
    ⟨areaIndex (1,4,7),false,(892967/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(112171/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),true,(80463/250000)⟩,
    ⟨areaIndex (1,3,8),false,(170592676943/250000000000)⟩,
    ⟨areaIndex (1,3,8),true,(46021/125000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(76597/200000)⟩,
    ⟨areaIndex (1,2,9),true,(41041/125000)⟩,
    ⟨areaIndex (1,2,8),false,(90847/125000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(22640253411/31250000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(81839/200000)⟩,
    ⟨areaIndex (0,7,8),false,(436019/500000)⟩,
    ⟨areaIndex (0,7,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,6,9),true,(76419/500000)⟩,
    ⟨areaIndex (0,6,8),true,(169419/500000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),true,(406019/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(88163/500000)⟩,
    ⟨areaIndex (0,4,9),true,(14949/125000)⟩,
    ⟨areaIndex (0,4,8),false,(15957603719/20000000000)⟩,
    ⟨areaIndex (0,4,8),true,(14267/100000)⟩,
    ⟨areaIndex (0,4,7),true,(410449/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(87349/500000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(691748052151/1000000000000)⟩,
    ⟨areaIndex (0,3,8),true,(322491/1000000)⟩,
    ⟨areaIndex (0,3,7),false,(559597/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(13087/40000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),false,(922887542191/1000000000000)⟩,
    ⟨areaIndex (0,2,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,2,5),false,(72448830201/100000000000)⟩,
    ⟨areaIndex (0,2,5),true,(192131/500000)⟩,
    ⟨areaIndex (0,2,4),false,(79242544939/100000000000)⟩,
    ⟨areaIndex (0,2,3),true,(313891/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(294447371/500000000)⟩,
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

def relation4 : Relation := .plucker ⟨0,2,4,5,8⟩
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨0,2,6,7,8⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨0,3,5,7,8⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨7,0,3,5,8⟩
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨4,0,5,7,8⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨7,2,4,6,8⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨6,3,5,7,8⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def terms11 : SignedPoly := [((1),[(1,3,9),
    (0,1,3)]),
    ((-1023/1000),[(1,3,9)]),
    ((1023/1000),[(0,3,9)])]
def clause11 : Clause := [(terms11.index facts).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation12 : Relation := .affine (0,2,3,6)
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .affine (0,2,5,6)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (0,3,6,7)
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .affine (0,3,8,9)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .affine (0,4,6,7)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .affine (0,6,8,9)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (1,2,6,9)
def clause18 : Clause := [(relation18.index facts false).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel)

def relation19 : Relation := .affine (1,3,5,6)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (1,3,6,8)
def clause20 : Clause := [(relation20.index facts false).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel)

def relation21 : Relation := .affine (1,3,6,9)
def clause21 : Clause := [(relation21.index facts false).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel)

def relation22 : Relation := .affine (1,5,8,9)
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .affine (2,5,8,9)
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .affine (4,6,8,9)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (4,7,8,9)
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

def relation28 : Relation := .plucker ⟨8,0,2,3,7⟩
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .plucker ⟨2,0,5,6,8⟩
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .plucker ⟨8,0,2,6,9⟩
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .plucker ⟨9,0,4,5,7⟩
def clause32 : Clause := [(relation32.index facts false).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel)

def relation33 : Relation := .plucker ⟨0,4,6,7,8⟩
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .plucker ⟨6,0,5,7,8⟩
def clause34 : Clause := [(relation34.index facts false).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel)

def relation35 : Relation := .plucker ⟨6,1,2,4,8⟩
def clause35 : Clause := [(relation35.index facts true).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel)

def relation36 : Relation := .plucker ⟨6,1,2,5,8⟩
def clause36 : Clause := [(relation36.index facts true).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel)

def relation37 : Relation := .plucker ⟨9,1,3,4,5⟩
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def relation38 : Relation := .plucker ⟨6,2,3,7,9⟩
def clause38 : Clause := [(relation38.index facts true).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel)

def relation39 : Relation := .plucker ⟨6,2,5,7,8⟩
def clause39 : Clause := [(relation39.index facts false).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel)

def terms40 : SignedPoly := [((1),[(4,6,8),
    (0,6,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((-1023/1000),[(0,4,8)])]
def clause40 : Clause := [(terms40.index facts).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 6) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation41 : Relation := .affine (0,5,6,7)
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .plucker ⟨8,0,6,7,9⟩
def clause42 : Clause := [(relation42.index facts false).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel)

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
    clause42]

def steps0 : List Step := [.regular ⟨.polynomial 0,[53,
    57,
    56],⟨areaIndex (6,7,8),false,(2201/5000)⟩⟩,
    .regular ⟨.polynomial 0,[54,
    58,
    3],⟨areaIndex (0,6,8),false,(263093/500000)⟩⟩,
    .regular ⟨.polynomial 1,[81,
    25,
    74,
    51,
    50],⟨areaIndex (0,2,7),true,(105639/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[79,
    28,
    77,
    32,
    74],⟨areaIndex (2,3,5),true,(19131/100000)⟩⟩,
    .regular ⟨.polynomial 3,[1,
    20,
    58,
    34,
    72],⟨areaIndex (2,7,8),true,(132701/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[79,
    67,
    77,
    70,
    80],⟨areaIndex (0,5,8),true,(150497/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[3,
    62,
    78,
    63,
    59],⟨areaIndex (0,2,6),true,(114937/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[76,
    1,
    74,
    65,
    60],⟨areaIndex (0,3,5),true,(41323/200000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,3,5),true,(41323/200000)⟩,
    ⟨areaIndex (0,2,6),true,(114937/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(150497/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(132701/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(19131/100000)⟩,
    ⟨areaIndex (0,2,7),true,(105639/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(263093/500000)⟩,
    ⟨areaIndex (6,7,8),false,(2201/5000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 7,[77,
    13,
    66,
    24,
    61],⟨areaIndex (3,5,7),true,(103607/500000)⟩⟩,
    .regular ⟨.polynomial 8,[74,
    20,
    72,
    23,
    70],⟨areaIndex (4,5,7),true,(2327/25000)⟩⟩,
    .regular ⟨.polynomial 9,[34,
    21,
    5,
    22,
    9],⟨areaIndex (2,4,7),true,(129799/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[29,
    17,
    28,
    18,
    10],⟨areaIndex (3,5,6),true,(5141/31250)⟩⟩,
    .support 11 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [54,
    90] ⟨areaIndex (0,3,9),true,(2134/15625)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[91,
    58,
    83,
    90,
    73,
    51,
    34],⟨areaIndex (4,6,9),true,(107783/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[87,
    40,
    73,
    7,
    86,
    39],⟨areaIndex (2,6,8),true,(154293/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[88,
    41,
    74,
    8,
    84,
    45,
    6],⟨areaIndex (3,6,7),true,(141179/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,6,7),true,(141179/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(154293/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(107783/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(2134/15625)⟩,
    ⟨areaIndex (3,5,6),true,(5141/31250)⟩,
    ⟨areaIndex (2,4,7),true,(129799/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(2327/25000)⟩,
    ⟨areaIndex (3,5,7),true,(103607/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[89,
    42,
    75,
    9,
    79,
    5,
    6],⟨areaIndex (4,6,7),true,(35689/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[90,
    43,
    76,
    10,
    71,
    12,
    22],⟨areaIndex (6,7,8),true,(252863/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[16,
    18,
    69,
    73,
    88,
    84],⟨areaIndex (0,3,9),false,(430787/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,2,8,false⟩,[17,
    19,
    70,
    74,
    91,
    4],⟨areaIndex (2,8,9),true,(149727/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[18,
    20,
    71,
    75,
    12,
    8,
    39],⟨areaIndex (3,5,9),false,(151413/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[19,
    21,
    72,
    76,
    90,
    5,
    37],⟨areaIndex (3,7,9),true,(17863/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[20,
    22,
    73,
    77,
    80,
    29,
    26],⟨areaIndex (5,7,9),false,(467863/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[21,
    23,
    74,
    78,
    80,
    22],⟨areaIndex (6,7,9),false,(134079/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (6,7,9),false,(134079/500000)⟩,
    ⟨areaIndex (5,7,9),false,(467863/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(17863/125000)⟩,
    ⟨areaIndex (3,5,9),false,(151413/500000)⟩,
    ⟨areaIndex (2,8,9),true,(149727/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(430787/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(252863/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(35689/250000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[22,
    24,
    75,
    79,
    78,
    6],⟨areaIndex (7,8,9),true,(41787/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[78,
    7,
    81,
    82,
    78],⟨areaIndex (0,6,8),false,(21047/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[79,
    8,
    82,
    83,
    97,
    21],⟨areaIndex (2,6,8),false,(414307/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[80,
    9,
    83,
    84,
    92,
    17,
    41],⟨areaIndex (4,5,6),true,(93031/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[81,
    3,
    79,
    80,
    81],⟨areaIndex (0,7,9),false,(61189/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    30,
    84,
    86,
    108,
    78,
    76],⟨areaIndex (1,2,6),true,(128767/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[80,
    56,
    67,
    0,
    74,
    59,
    50],⟨areaIndex (3,6,8),true,(182173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,2,7,false⟩,[74,
    0,
    65,
    76,
    80,
    61,
    26],⟨areaIndex (2,6,7),true,(9841/100000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,6,7),true,(9841/100000)⟩,
    ⟨areaIndex (3,6,8),true,(182173/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128767/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(61189/100000)⟩,
    ⟨areaIndex (4,5,6),true,(93031/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(414307/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(21047/40000)⟩,
    ⟨areaIndex (7,8,9),true,(41787/250000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[71,
    15,
    67,
    72,
    74,
    53,
    10],⟨areaIndex (3,6,9),true,(67927/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[55,
    41,
    48,
    54,
    103,
    97,
    89],⟨areaIndex (0,6,9),true,(7643/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[56,
    42,
    49,
    55,
    103,
    97,
    88],⟨areaIndex (0,7,9),true,(16369/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[57,
    43,
    50,
    56,
    81,
    76,
    71],⟨areaIndex (1,5,9),true,(49859/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[58,
    44,
    51,
    57,
    32,
    64,
    61],⟨areaIndex (2,5,9),true,(84629/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[59,
    45,
    52,
    58,
    68,
    64,
    22],⟨areaIndex (2,6,9),true,(106569/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[60,
    46,
    53,
    59,
    26,
    10,
    44],⟨areaIndex (5,6,9),true,(75303/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[61,
    47,
    54,
    60,
    30,
    29,
    44],⟨areaIndex (5,7,9),true,(176773/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (5,7,9),true,(176773/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(75303/500000)⟩,
    ⟨areaIndex (2,6,9),true,(106569/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(84629/500000)⟩,
    ⟨areaIndex (1,5,9),true,(49859/250000)⟩,
    ⟨areaIndex (0,7,9),true,(16369/40000)⟩,
    ⟨areaIndex (0,6,9),true,(7643/50000)⟩,
    ⟨areaIndex (3,6,9),true,(67927/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[62,
    48,
    55,
    61,
    24,
    23,
    22],⟨areaIndex (6,7,9),true,(80939/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[51,
    16,
    49,
    50,
    106,
    99,
    35],⟨areaIndex (0,5,9),true,(139833/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[112,
    35,
    73],⟨areaIndex (0,2,3),true,(78473/250000)⟩⟩,
    .regular ⟨.polynomial 13,[102,
    36,
    69],⟨areaIndex (0,2,5),true,(384263/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[114,
    101,
    28],⟨areaIndex (0,3,7),true,(327179/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[96,
    32,
    60],⟨areaIndex (0,3,8),true,(20161/62500)⟩⟩,
    .regular ⟨.polynomial 16,[110,
    103,
    29],⟨areaIndex (0,4,7),true,(205227/500000)⟩⟩,
    .regular ⟨.polynomial 17,[98,
    13,
    47],⟨areaIndex (0,6,8),true,(16943/50000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,6,8),true,(16943/50000)⟩,
    ⟨areaIndex (0,4,7),true,(205227/500000)⟩,
    ⟨areaIndex (0,3,8),true,(20161/62500)⟩,
    ⟨areaIndex (0,3,7),true,(327179/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(384263/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(78473/250000)⟩,
    ⟨areaIndex (0,5,9),true,(139833/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(80939/500000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 18,[18,
    81,
    10],⟨areaIndex (1,2,9),true,(20521/62500)⟩⟩,
    .regular ⟨.polynomial 19,[86,
    94,
    37],⟨areaIndex (1,3,5),true,(191493/500000)⟩⟩,
    .regular ⟨.polynomial 20,[95,
    84,
    19],⟨areaIndex (1,3,8),true,(368173/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[96,
    84,
    18],⟨areaIndex (1,3,9),true,(160927/500000)⟩⟩,
    .regular ⟨.polynomial 22,[84,
    16,
    55],⟨areaIndex (1,5,8),true,(96359/250000)⟩⟩,
    .regular ⟨.polynomial 23,[33,
    16,
    56],⟨areaIndex (2,5,8),true,(82397/200000)⟩⟩,
    .regular ⟨.polynomial 24,[62,
    40,
    54],⟨areaIndex (4,6,8),true,(293783/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[63,
    64,
    30],⟨areaIndex (4,7,8),true,(97031/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,7,8),true,(97031/250000)⟩,
    ⟨areaIndex (4,6,8),true,(293783/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(82397/200000)⟩,
    ⟨areaIndex (1,5,8),true,(96359/250000)⟩,
    ⟨areaIndex (1,3,9),true,(160927/500000)⟩,
    ⟨areaIndex (1,3,8),true,(368173/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(191493/500000)⟩,
    ⟨areaIndex (1,2,9),true,(20521/62500)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 26,[59,
    17,
    56],⟨areaIndex (5,6,8),true,(168303/500000)⟩⟩,
    .regular ⟨.polynomial 27,[60,
    17,
    32],⟨areaIndex (5,7,8),true,(436921/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[111,
    115,
    10],⟨areaIndex (6,7,8),false,(220089/500000)⟩⟩,
    .regular ⟨.polynomial 2,[16,
    5,
    15,
    88,
    130],⟨areaIndex (2,3,5),true,(95661/500000)⟩⟩,
    .regular ⟨.polynomial 28,[132,
    76,
    14,
    55,
    113],⟨areaIndex (2,3,8),true,(122977/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[54,
    7,
    133,
    87,
    134],⟨areaIndex (2,6,8),true,(77149/500000)⟩⟩,
    .regular ⟨.polynomial 5,[59,
    14,
    134,
    119,
    115],⟨areaIndex (0,2,6),true,(114939/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[135,
    63,
    114,
    1,
    37],⟨areaIndex (2,8,9),true,(149731/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,8,9),true,(149731/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(114939/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(77149/500000)⟩,
    ⟨areaIndex (2,3,8),true,(122977/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(95661/500000)⟩,
    ⟨areaIndex (6,7,8),false,(220089/500000)⟩,
    ⟨areaIndex (5,7,8),true,(436921/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(168303/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 31,[124,
    42,
    29,
    85,
    45],⟨areaIndex (4,7,9),true,(128017/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[20,
    59,
    19,
    123,
    118],⟨areaIndex (0,3,5),true,(41331/200000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    8,
    124,
    82,
    119],⟨areaIndex (3,5,7),true,(51807/250000)⟩⟩,
    .regular ⟨.polynomial 8,[132,
    11,
    20,
    81,
    128],⟨areaIndex (4,5,7),true,(93081/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[26,
    3,
    33,
    81,
    45],⟨areaIndex (0,4,9),true,(29903/250000)⟩⟩,
    .regular ⟨.polynomial 33,[22,
    21,
    131,
    126,
    122],⟨areaIndex (0,4,6),true,(174711/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[127,
    13,
    22,
    77,
    11],⟨areaIndex (0,5,6),true,(176347/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[41,
    16,
    105,
    98,
    44],⟨areaIndex (1,4,6),true,(112183/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,4,6),true,(112183/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176347/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174711/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(29903/250000)⟩,
    ⟨areaIndex (4,5,7),true,(93081/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(51807/250000)⟩,
    ⟨areaIndex (0,3,5),true,(41331/200000)⟩,
    ⟨areaIndex (4,7,9),true,(128017/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 36,[42,
    15,
    106,
    98,
    45],⟨areaIndex (1,5,6),true,(125493/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[21,
    86,
    37,
    94,
    52],⟨areaIndex (1,4,9),true,(1601/10000)⟩⟩,
    .regular ⟨.polynomial 38,[42,
    41,
    36,
    58,
    50],⟨areaIndex (2,3,6),true,(52981/500000)⟩⟩,
    .regular ⟨.polynomial 9,[43,
    19,
    70,
    58,
    16],⟨areaIndex (2,4,7),true,(129809/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[102,
    58,
    44,
    19,
    49],⟨areaIndex (5,6,7),true,(68357/500000)⟩⟩,
    .regular ⟨.polynomial 10,[61,
    20,
    46,
    0,
    18],⟨areaIndex (3,5,6),true,(8227/50000)⟩⟩,
    .support 11 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [26,
    156] ⟨areaIndex (0,3,9),true,(136577/1000000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [24,
    53] ⟨areaIndex (0,4,8),true,(142677/1000000)⟩]
def state9 : List Endpoint := [⟨areaIndex (0,4,8),true,(142677/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(136577/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(8227/50000)⟩,
    ⟨areaIndex (5,6,7),true,(68357/500000)⟩,
    ⟨areaIndex (2,4,7),true,(129809/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(52981/500000)⟩,
    ⟨areaIndex (1,4,9),true,(1601/10000)⟩,
    ⟨areaIndex (1,5,6),true,(125493/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[158,
    125,
    150,
    157,
    11,
    6,
    101],⟨areaIndex (4,6,9),true,(107799/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[154,
    107,
    10,
    18,
    153,
    27],⟨areaIndex (2,6,8),true,(154299/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[155,
    108,
    11,
    19,
    37,
    112,
    15],⟨areaIndex (3,6,7),true,(70591/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[156,
    109,
    12,
    20,
    36,
    7,
    15],⟨areaIndex (4,6,7),true,(3569/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[157,
    110,
    13,
    21,
    138,
    79,
    26],⟨areaIndex (6,7,8),true,(252869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[59,
    85,
    136,
    51,
    155,
    151],⟨areaIndex (0,3,9),false,(215391/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[60,
    86,
    137,
    52,
    20,
    8,
    105],⟨areaIndex (3,5,9),false,(37851/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[61,
    87,
    138,
    53,
    42,
    4,
    103],⟨areaIndex (3,7,9),true,(71453/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (3,7,9),true,(71453/500000)⟩,
    ⟨areaIndex (3,5,9),false,(37851/125000)⟩,
    ⟨areaIndex (0,3,9),false,(215391/500000)⟩,
    ⟨areaIndex (6,7,8),true,(252869/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(3569/25000)⟩,
    ⟨areaIndex (3,6,7),true,(70591/500000)⟩,
    ⟨areaIndex (2,6,8),true,(154299/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(107799/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[62,
    88,
    139,
    54,
    146,
    11,
    92],⟨areaIndex (5,7,9),false,(467851/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[63,
    89,
    140,
    55,
    146,
    30],⟨areaIndex (6,7,9),false,(13407/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[64,
    90,
    141,
    56,
    144,
    5],⟨areaIndex (7,8,9),true,(167153/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[144,
    6,
    43,
    148,
    144],⟨areaIndex (0,6,8),false,(526169/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[145,
    7,
    44,
    149,
    163,
    87],⟨areaIndex (2,6,8),false,(10357/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[146,
    2,
    144,
    58,
    146],⟨areaIndex (0,7,9),false,(122377/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    53,
    60,
    151,
    173,
    143,
    45],⟨areaIndex (1,2,6),true,(2012/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[145,
    121,
    22,
    0,
    44,
    34,
    115],⟨areaIndex (3,6,8),true,(91091/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,6,8),true,(91091/500000)⟩,
    ⟨areaIndex (1,2,6),true,(2012/15625)⟩,
    ⟨areaIndex (0,7,9),false,(122377/200000)⟩,
    ⟨areaIndex (2,6,8),false,(10357/25000)⟩,
    ⟨areaIndex (0,6,8),false,(526169/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(167153/1000000)⟩,
    ⟨areaIndex (6,7,9),false,(13407/50000)⟩,
    ⟨areaIndex (5,7,9),false,(467851/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[135,
    12,
    131,
    24,
    44,
    117,
    8],⟨areaIndex (3,6,9),true,(8491/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[119,
    105,
    112,
    118,
    167,
    27,
    49],⟨areaIndex (0,6,9),true,(76433/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[120,
    106,
    113,
    119,
    53,
    51,
    152],⟨areaIndex (0,7,9),true,(102307/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[121,
    107,
    114,
    120,
    49,
    140,
    46],⟨areaIndex (1,5,9),true,(199443/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[122,
    108,
    115,
    121,
    40,
    128,
    46],⟨areaIndex (2,5,9),true,(169267/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[123,
    109,
    116,
    122,
    26,
    128,
    19],⟨areaIndex (2,6,9),true,(106571/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[124,
    110,
    117,
    123,
    24,
    74,
    45],⟨areaIndex (5,6,9),true,(30123/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[125,
    111,
    118,
    124,
    36,
    35,
    45],⟨areaIndex (5,7,9),true,(88391/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,7,9),true,(88391/500000)⟩,
    ⟨areaIndex (5,6,9),true,(30123/200000)⟩,
    ⟨areaIndex (2,6,9),true,(106571/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(169267/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(199443/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(102307/250000)⟩,
    ⟨areaIndex (0,6,9),true,(76433/500000)⟩,
    ⟨areaIndex (3,6,9),true,(8491/62500)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[126,
    112,
    119,
    125,
    21,
    20,
    19],⟨areaIndex (6,7,9),true,(80941/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[115,
    14,
    113,
    40,
    170,
    163,
    99],⟨areaIndex (0,5,9),true,(34959/250000)⟩⟩,
    .regular ⟨.polynomial 12,[176,
    43,
    31],⟨areaIndex (0,2,3),true,(313901/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[36,
    44,
    133],⟨areaIndex (0,2,5),true,(192143/500000)⟩⟩,
    .regular ⟨.polynomial 14,[178,
    165,
    25],⟨areaIndex (0,3,7),true,(163591/500000)⟩⟩,
    .regular ⟨.polynomial 15,[160,
    30,
    124],⟨areaIndex (0,3,8),true,(322577/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[40,
    167,
    26],⟨areaIndex (0,4,7),true,(410471/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[40,
    168,
    34],⟨areaIndex (0,5,7),true,(406061/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,5,7),true,(406061/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(410471/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(322577/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(163591/500000)⟩,
    ⟨areaIndex (0,2,5),true,(192143/500000)⟩,
    ⟨areaIndex (0,2,3),true,(313901/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(34959/250000)⟩,
    ⟨areaIndex (6,7,9),true,(80941/500000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 17,[163,
    14,
    112],⟨areaIndex (0,6,8),true,(169433/500000)⟩⟩,
    .regular ⟨.polynomial 18,[18,
    146,
    11],⟨areaIndex (1,2,9),true,(328339/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[41,
    159,
    36],⟨areaIndex (1,3,5),true,(383033/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[160,
    149,
    19],⟨areaIndex (1,3,8),true,(184091/500000)⟩⟩,
    .regular ⟨.polynomial 21,[161,
    149,
    19],⟨areaIndex (1,3,9),true,(5029/15625)⟩⟩,
    .regular ⟨.polynomial 22,[149,
    17,
    120],⟨areaIndex (1,5,8),true,(385443/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[54,
    17,
    121],⟨areaIndex (2,5,8),true,(205999/500000)⟩⟩,
    .regular ⟨.polynomial 24,[127,
    38,
    119],⟨areaIndex (4,6,8),true,(293799/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (4,6,8),true,(293799/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(205999/500000)⟩,
    ⟨areaIndex (1,5,8),true,(385443/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(5029/15625)⟩,
    ⟨areaIndex (1,3,8),true,(184091/500000)⟩,
    ⟨areaIndex (1,3,5),true,(383033/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(328339/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(169433/500000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 25,[128,
    55,
    29],⟨areaIndex (4,7,8),true,(38817/100000)⟩⟩,
    .regular ⟨.polynomial 26,[124,
    18,
    121],⟨areaIndex (5,6,8),true,(67323/200000)⟩⟩,
    .regular ⟨.polynomial 27,[125,
    18,
    31],⟨areaIndex (5,7,8),true,(87387/200000)⟩⟩,
    .regular ⟨.polynomial 0,[176,
    180,
    10],⟨areaIndex (6,7,8),false,(110043/250000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    5,
    16,
    63,
    195],⟨areaIndex (2,3,5),true,(191339/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[17,
    45,
    197,
    190,
    200],⟨areaIndex (0,5,8),true,(18813/125000)⟩⟩,
    .regular ⟨.polynomial 29,[63,
    7,
    198,
    152,
    199],⟨areaIndex (2,6,8),true,(154301/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[124,
    14,
    199,
    184,
    180],⟨areaIndex (0,2,6),true,(5747/50000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,2,6),true,(5747/50000)⟩,
    ⟨areaIndex (2,6,8),true,(154301/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(18813/125000)⟩,
    ⟨areaIndex (2,3,5),true,(191339/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(110043/250000)⟩,
    ⟨areaIndex (5,7,8),true,(87387/200000)⟩,
    ⟨areaIndex (5,6,8),true,(67323/200000)⟩,
    ⟨areaIndex (4,7,8),true,(38817/100000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 30,[200,
    128,
    179,
    1,
    36],⟨areaIndex (2,8,9),true,(149733/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[60,
    41,
    30,
    150,
    43],⟨areaIndex (4,7,9),true,(64013/500000)⟩⟩,
    .regular ⟨.polynomial 6,[21,
    4,
    20,
    18,
    183],⟨areaIndex (0,3,5),true,(103337/500000)⟩⟩,
    .regular ⟨.polynomial 7,[22,
    8,
    19,
    147,
    184],⟨areaIndex (3,5,7),true,(207239/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[197,
    11,
    21,
    146,
    193],⟨areaIndex (4,5,7),true,(2909/31250)⟩⟩,
    .regular ⟨.polynomial 32,[27,
    3,
    34,
    146,
    44],⟨areaIndex (0,4,9),true,(119619/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[191,
    12,
    21,
    57,
    10],⟨areaIndex (0,5,6),true,(176369/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[189,
    135,
    186,
    50,
    43],⟨areaIndex (7,8,9),true,(33431/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (7,8,9),true,(33431/200000)⟩,
    ⟨areaIndex (0,5,6),true,(176369/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(119619/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(2909/31250)⟩,
    ⟨areaIndex (3,5,7),true,(207239/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(103337/500000)⟩,
    ⟨areaIndex (4,7,9),true,(64013/500000)⟩,
    ⟨areaIndex (2,8,9),true,(149733/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 35,[41,
    16,
    170,
    163,
    43],⟨areaIndex (1,4,6),true,(28049/250000)⟩⟩,
    .regular ⟨.polynomial 36,[42,
    15,
    171,
    163,
    44],⟨areaIndex (1,5,6),true,(25101/200000)⟩⟩,
    .regular ⟨.polynomial 37,[21,
    151,
    38,
    159,
    51],⟨areaIndex (1,4,9),true,(10007/62500)⟩⟩,
    .regular ⟨.polynomial 38,[107,
    42,
    37,
    56,
    49],⟨areaIndex (2,3,6),true,(26493/250000)⟩⟩,
    .regular ⟨.polynomial 9,[108,
    19,
    135,
    56,
    16],⟨areaIndex (2,4,7),true,(64911/500000)⟩⟩,
    .regular ⟨.polynomial 39,[167,
    56,
    109,
    19,
    48],⟨areaIndex (5,6,7),true,(68363/500000)⟩⟩,
    .regular ⟨.polynomial 10,[59,
    20,
    46,
    0,
    18],⟨areaIndex (3,5,6),true,(41139/250000)⟩⟩,
    .support 11 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [26,
    221] ⟨areaIndex (0,3,9),true,(68289/500000)⟩]
def state17 : List Endpoint := [⟨areaIndex (0,3,9),true,(68289/500000)⟩,
    ⟨areaIndex (3,5,6),true,(41139/250000)⟩,
    ⟨areaIndex (5,6,7),true,(68363/500000)⟩,
    ⟨areaIndex (2,4,7),true,(64911/500000)⟩,
    ⟨areaIndex (2,3,6),true,(26493/250000)⟩,
    ⟨areaIndex (1,4,9),true,(10007/62500)⟩,
    ⟨areaIndex (1,5,6),true,(25101/200000)⟩,
    ⟨areaIndex (1,4,6),true,(28049/250000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.support 40 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [24,
    52] ⟨areaIndex (0,4,8),true,(71343/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[223,
    190,
    215,
    222,
    11,
    6,
    166],⟨areaIndex (4,6,9),true,(53901/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[219,
    172,
    11,
    18,
    218,
    27],⟨areaIndex (2,6,8),true,(77151/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[220,
    173,
    12,
    19,
    38,
    177,
    15],⟨areaIndex (3,6,7),true,(28237/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[221,
    174,
    13,
    20,
    37,
    7,
    15],⟨areaIndex (4,6,7),true,(142771/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[222,
    175,
    14,
    21,
    203,
    144,
    26],⟨areaIndex (6,7,8),true,(31609/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[58,
    150,
    201,
    52,
    220,
    216],⟨areaIndex (0,3,9),false,(430779/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[59,
    151,
    202,
    53,
    20,
    8,
    170],⟨areaIndex (3,5,9),false,(302799/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,5,9),false,(302799/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(430779/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(31609/125000)⟩,
    ⟨areaIndex (4,6,7),true,(142771/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(28237/200000)⟩,
    ⟨areaIndex (2,6,8),true,(77151/500000)⟩,
    ⟨areaIndex (4,6,9),true,(53901/500000)⟩,
    ⟨areaIndex (0,4,8),true,(71343/500000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[60,
    152,
    203,
    54,
    43,
    4,
    168],⟨areaIndex (3,7,9),true,(35727/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[61,
    153,
    204,
    55,
    41,
    11,
    157],⟨areaIndex (5,7,9),false,(467837/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[62,
    154,
    205,
    56,
    211,
    30],⟨areaIndex (6,7,9),false,(53627/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[208,
    5,
    42,
    212,
    44,
    10],⟨areaIndex (0,4,6),true,(87361/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[209,
    6,
    43,
    213,
    209],⟨areaIndex (0,6,8),false,(263083/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[210,
    7,
    44,
    214,
    228,
    152],⟨areaIndex (2,6,8),false,(414273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[211,
    8,
    45,
    215,
    223,
    25,
    172],⟨areaIndex (4,5,6),true,(46517/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[212,
    23,
    210,
    60,
    212],⟨areaIndex (0,7,9),false,(611883/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,7,9),false,(611883/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(46517/500000)⟩,
    ⟨areaIndex (2,6,8),false,(414273/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(263083/500000)⟩,
    ⟨areaIndex (0,4,6),true,(87361/500000)⟩,
    ⟨areaIndex (6,7,9),false,(53627/200000)⟩,
    ⟨areaIndex (5,7,9),false,(467837/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(35727/250000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),9,4,5,false⟩,[213,
    24,
    211,
    61,
    225,
    27,
    174],⟨areaIndex (4,5,9),true,(93009/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[1,
    56,
    63,
    218,
    240,
    210,
    47],⟨areaIndex (1,2,6),true,(128769/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[212,
    188,
    24,
    0,
    46,
    101,
    182],⟨areaIndex (3,6,8),true,(22773/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[202,
    14,
    198,
    26,
    46,
    184,
    10],⟨areaIndex (3,6,9),true,(135861/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[186,
    172,
    179,
    185,
    234,
    8,
    51],⟨areaIndex (0,6,9),true,(15287/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[187,
    173,
    180,
    186,
    56,
    54,
    219],⟨areaIndex (0,7,9),true,(409233/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[188,
    174,
    181,
    187,
    51,
    207,
    48],⟨areaIndex (1,5,9),true,(199453/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[189,
    175,
    182,
    188,
    42,
    195,
    48],⟨areaIndex (2,5,9),true,(21159/125000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,5,9),true,(21159/125000)⟩,
    ⟨areaIndex (1,5,9),true,(199453/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(409233/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(15287/100000)⟩,
    ⟨areaIndex (3,6,9),true,(135861/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(22773/125000)⟩,
    ⟨areaIndex (1,2,6),true,(128769/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93009/1000000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[190,
    176,
    183,
    189,
    28,
    195,
    21],⟨areaIndex (2,6,9),true,(53287/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[191,
    177,
    184,
    190,
    26,
    10,
    47],⟨areaIndex (5,6,9),true,(75311/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[192,
    178,
    185,
    191,
    38,
    37,
    47],⟨areaIndex (5,7,9),true,(176791/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[181,
    35,
    179,
    41,
    236,
    59,
    45],⟨areaIndex (0,5,9),true,(69921/500000)⟩⟩,
    .regular ⟨.polynomial 12,[242,
    44,
    32],⟨areaIndex (0,2,3),true,(39239/125000)⟩⟩,
    .regular ⟨.polynomial 13,[38,
    45,
    199],⟨areaIndex (0,2,5),true,(384309/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[244,
    231,
    26],⟨areaIndex (0,3,7),true,(65437/200000)⟩⟩,
    .regular ⟨.polynomial 15,[226,
    31,
    190],⟨areaIndex (0,3,8),true,(161289/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,3,8),true,(161289/500000)⟩,
    ⟨areaIndex (0,3,7),true,(65437/200000)⟩,
    ⟨areaIndex (0,2,5),true,(384309/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(39239/125000)⟩,
    ⟨areaIndex (0,5,9),true,(69921/500000)⟩,
    ⟨areaIndex (5,7,9),true,(176791/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(75311/500000)⟩,
    ⟨areaIndex (2,6,9),true,(53287/500000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 16,[20,
    233,
    27],⟨areaIndex (0,4,7),true,(410493/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[42,
    234,
    35],⟨areaIndex (0,5,7),true,(81219/200000)⟩⟩,
    .regular ⟨.polynomial 17,[229,
    13,
    178],⟨areaIndex (0,6,8),true,(33887/100000)⟩⟩,
    .regular ⟨.polynomial 19,[41,
    224,
    36],⟨areaIndex (1,3,5),true,(383061/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[225,
    214,
    17],⟨areaIndex (1,3,8),true,(46023/125000)⟩⟩,
    .regular ⟨.polynomial 21,[226,
    214,
    17],⟨areaIndex (1,3,9),true,(321861/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[214,
    15,
    185],⟨areaIndex (1,5,8),true,(385453/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[54,
    15,
    186],⟨areaIndex (2,5,8),true,(82401/200000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,5,8),true,(82401/200000)⟩,
    ⟨areaIndex (1,5,8),true,(385453/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(321861/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(46023/125000)⟩,
    ⟨areaIndex (1,3,5),true,(383061/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(33887/100000)⟩,
    ⟨areaIndex (0,5,7),true,(81219/200000)⟩,
    ⟨areaIndex (0,4,7),true,(410493/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 24,[192,
    38,
    184],⟨areaIndex (4,6,8),true,(146901/500000)⟩⟩,
    .regular ⟨.polynomial 25,[193,
    55,
    49],⟨areaIndex (4,7,8),true,(388181/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[189,
    16,
    186],⟨areaIndex (5,6,8),true,(168311/500000)⟩⟩,
    .regular ⟨.polynomial 27,[190,
    16,
    51],⟨areaIndex (5,7,8),true,(218473/500000)⟩⟩,
    .regular ⟨.polynomial 0,[241,
    245,
    9],⟨areaIndex (6,7,8),false,(55021/125000)⟩⟩,
    .regular ⟨.polynomial 2,[16,
    5,
    15,
    128,
    260],⟨areaIndex (2,3,5),true,(191349/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[16,
    45,
    262,
    255,
    265],⟨areaIndex (0,5,8),true,(150513/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[63,
    7,
    263,
    217,
    264],⟨areaIndex (2,6,8),true,(154303/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (2,6,8),true,(154303/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(150513/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(191349/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(55021/125000)⟩,
    ⟨areaIndex (5,7,8),true,(218473/500000)⟩,
    ⟨areaIndex (5,6,8),true,(168311/500000)⟩,
    ⟨areaIndex (4,7,8),true,(388181/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(146901/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 5,[189,
    13,
    264,
    249,
    245],⟨areaIndex (0,2,6),true,(114941/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[265,
    193,
    244,
    1,
    36],⟨areaIndex (2,8,9),true,(74867/500000)⟩⟩,
    .regular ⟨.polynomial 31,[60,
    41,
    28,
    215,
    43],⟨areaIndex (4,7,9),true,(128031/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[20,
    4,
    19,
    17,
    248],⟨areaIndex (0,3,5),true,(206691/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    8,
    18,
    212,
    249],⟨areaIndex (3,5,7),true,(207249/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[262,
    11,
    20,
    211,
    258],⟨areaIndex (4,5,7),true,(23273/250000)⟩⟩,
    .regular ⟨.polynomial 32,[26,
    3,
    32,
    37,
    44],⟨areaIndex (0,4,9),true,(29907/250000)⟩⟩,
    .regular ⟨.polynomial 33,[22,
    20,
    54,
    256,
    252],⟨areaIndex (0,4,6),true,(43683/250000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (0,4,6),true,(43683/250000)⟩,
    ⟨areaIndex (0,4,9),true,(29907/250000)⟩,
    ⟨areaIndex (4,5,7),true,(23273/250000)⟩,
    ⟨areaIndex (3,5,7),true,(207249/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(206691/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(128031/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(74867/500000)⟩,
    ⟨areaIndex (0,2,6),true,(114941/1000000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 34,[257,
    13,
    21,
    58,
    11],⟨areaIndex (0,5,6),true,(176383/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[39,
    16,
    235,
    228,
    43],⟨areaIndex (1,4,6),true,(561/5000)⟩⟩,
    .regular ⟨.polynomial 36,[40,
    15,
    236,
    228,
    44],⟨areaIndex (1,5,6),true,(12551/100000)⟩⟩,
    .regular ⟨.polynomial 37,[21,
    42,
    36,
    224,
    51],⟨areaIndex (1,4,9),true,(160123/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[172,
    40,
    35,
    56,
    49],⟨areaIndex (2,3,6),true,(105979/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[173,
    19,
    200,
    56,
    16],⟨areaIndex (2,4,7),true,(129829/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[232,
    56,
    174,
    19,
    48],⟨areaIndex (5,6,7),true,(136731/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[59,
    20,
    44,
    0,
    18],⟨areaIndex (3,5,6),true,(41141/250000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (3,5,6),true,(41141/250000)⟩,
    ⟨areaIndex (5,6,7),true,(136731/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(129829/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(105979/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(160123/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(12551/100000)⟩,
    ⟨areaIndex (1,4,6),true,(561/5000)⟩,
    ⟨areaIndex (0,5,6),true,(176383/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.support 11 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [26,
    286] ⟨areaIndex (0,3,9),true,(6829/50000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [24,
    52] ⟨areaIndex (0,4,8),true,(4459/31250)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[288,
    255,
    280,
    287,
    11,
    6,
    231],⟨areaIndex (4,6,9),true,(21561/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[284,
    237,
    10,
    18,
    36,
    241,
    14],⟨areaIndex (3,6,7),true,(141187/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[285,
    238,
    11,
    19,
    35,
    6,
    14],⟨areaIndex (4,6,7),true,(142779/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[286,
    239,
    12,
    20,
    267,
    208,
    25],⟨areaIndex (6,7,8),true,(126437/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[57,
    214,
    265,
    49,
    284,
    280],⟨areaIndex (0,3,9),false,(430777/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[58,
    215,
    266,
    50,
    19,
    7,
    234],⟨areaIndex (3,5,9),false,(302793/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,5,9),false,(302793/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(430777/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(126437/500000)⟩,
    ⟨areaIndex (4,6,7),true,(142779/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(141187/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(21561/200000)⟩,
    ⟨areaIndex (0,4,8),true,(4459/31250)⟩,
    ⟨areaIndex (0,3,9),true,(6829/50000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[59,
    216,
    267,
    51,
    41,
    4,
    232],⟨areaIndex (3,7,9),true,(142909/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[60,
    217,
    268,
    52,
    39,
    10,
    221],⟨areaIndex (5,7,9),false,(116957/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[61,
    218,
    269,
    53,
    275,
    29],⟨areaIndex (6,7,9),false,(268131/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,7,8,false⟩,[62,
    219,
    270,
    54,
    273,
    5],⟨areaIndex (7,8,9),true,(167157/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[273,
    6,
    41,
    277,
    273],⟨areaIndex (0,6,8),false,(131541/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[274,
    7,
    42,
    278,
    292,
    216],⟨areaIndex (2,6,8),false,(103567/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[275,
    8,
    43,
    279,
    287,
    24,
    236],⟨areaIndex (4,5,6),true,(18607/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[276,
    3,
    274,
    57,
    276],⟨areaIndex (0,7,9),false,(611881/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,7,9),false,(611881/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(18607/200000)⟩,
    ⟨areaIndex (2,6,8),false,(103567/250000)⟩,
    ⟨areaIndex (0,6,8),false,(131541/250000)⟩,
    ⟨areaIndex (7,8,9),true,(167157/1000000)⟩,
    ⟨areaIndex (6,7,9),false,(268131/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(116957/250000)⟩,
    ⟨areaIndex (3,7,9),true,(142909/1000000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[263,
    11,
    259,
    22,
    42,
    245,
    7],⟨areaIndex (3,6,9),true,(16983/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[247,
    233,
    240,
    246,
    295,
    25,
    46],⟨areaIndex (0,6,9),true,(19109/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[248,
    234,
    241,
    247,
    51,
    49,
    280],⟨areaIndex (0,7,9),true,(409239/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[249,
    235,
    242,
    248,
    47,
    268,
    44],⟨areaIndex (1,5,9),true,(9973/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[250,
    236,
    243,
    249,
    38,
    256,
    44],⟨areaIndex (2,5,9),true,(6771/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[251,
    237,
    244,
    250,
    24,
    256,
    37],⟨areaIndex (2,6,9),true,(4263/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[252,
    238,
    245,
    251,
    22,
    7,
    43],⟨areaIndex (5,6,9),true,(241/1600)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[253,
    239,
    246,
    252,
    34,
    33,
    43],⟨areaIndex (5,7,9),true,(88399/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (5,7,9),true,(88399/500000)⟩,
    ⟨areaIndex (5,6,9),true,(241/1600)⟩,
    ⟨areaIndex (2,6,9),true,(4263/40000)⟩,
    ⟨areaIndex (2,5,9),true,(6771/40000)⟩,
    ⟨areaIndex (1,5,9),true,(9973/50000)⟩,
    ⟨areaIndex (0,7,9),true,(409239/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(19109/125000)⟩,
    ⟨areaIndex (3,6,9),true,(16983/125000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[254,
    240,
    247,
    253,
    20,
    19,
    18],⟨areaIndex (6,7,9),true,(161889/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[243,
    13,
    241,
    38,
    298,
    55,
    42],⟨areaIndex (0,5,9),true,(17481/125000)⟩⟩,
    .regular ⟨.polynomial 12,[304,
    41,
    29],⟨areaIndex (0,2,3),true,(981/3125)⟩⟩,
    .regular ⟨.polynomial 13,[34,
    42,
    261],⟨areaIndex (0,2,5),true,(96081/250000)⟩⟩,
    .regular ⟨.polynomial 14,[306,
    293,
    24],⟨areaIndex (0,3,7),true,(327187/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[288,
    28,
    252],⟨areaIndex (0,3,8),true,(16129/50000)⟩⟩,
    .regular ⟨.polynomial 16,[38,
    295,
    25],⟨areaIndex (0,4,7),true,(410511/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[38,
    296,
    32],⟨areaIndex (0,5,7),true,(203057/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,5,7),true,(203057/500000)⟩,
    ⟨areaIndex (0,4,7),true,(410511/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(16129/50000)⟩,
    ⟨areaIndex (0,3,7),true,(327187/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(96081/250000)⟩,
    ⟨areaIndex (0,2,3),true,(981/3125)⟩,
    ⟨areaIndex (0,5,9),true,(17481/125000)⟩,
    ⟨areaIndex (6,7,9),true,(161889/1000000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 17,[291,
    14,
    240],⟨areaIndex (0,6,8),true,(42359/125000)⟩⟩,
    .regular ⟨.polynomial 18,[79,
    274,
    11],⟨areaIndex (1,2,9),true,(41043/125000)⟩⟩,
    .regular ⟨.polynomial 19,[39,
    287,
    34],⟨areaIndex (1,3,5),true,(191537/500000)⟩⟩,
    .regular ⟨.polynomial 21,[288,
    276,
    18],⟨areaIndex (1,3,9),true,(40233/125000)⟩⟩,
    .regular ⟨.polynomial 22,[276,
    16,
    247],⟨areaIndex (1,5,8),true,(19273/50000)⟩⟩,
    .regular ⟨.polynomial 23,[51,
    16,
    248],⟨areaIndex (2,5,8),true,(412009/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[254,
    35,
    246],⟨areaIndex (4,6,8),true,(58761/200000)⟩⟩,
    .regular ⟨.polynomial 25,[255,
    52,
    27],⟨areaIndex (4,7,8),true,(97047/250000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (4,7,8),true,(97047/250000)⟩,
    ⟨areaIndex (4,6,8),true,(58761/200000)⟩,
    ⟨areaIndex (2,5,8),true,(412009/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(19273/50000)⟩,
    ⟨areaIndex (1,3,9),true,(40233/125000)⟩,
    ⟨areaIndex (1,3,5),true,(191537/500000)⟩,
    ⟨areaIndex (1,2,9),true,(41043/125000)⟩,
    ⟨areaIndex (0,6,8),true,(42359/125000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 26,[251,
    17,
    248],⟨areaIndex (5,6,8),true,(2693/8000)⟩⟩,
    .regular ⟨.polynomial 27,[252,
    17,
    29],⟨areaIndex (5,7,8),true,(87391/200000)⟩⟩,
    .regular ⟨.polynomial 0,[303,
    307,
    9],⟨areaIndex (6,7,8),false,(220083/500000)⟩⟩,
    .regular ⟨.polynomial 2,[16,
    5,
    15,
    190,
    322],⟨areaIndex (2,3,5),true,(47839/250000)⟩⟩,
    .regular ⟨.polynomial 28,[324,
    268,
    14,
    247,
    305],⟨areaIndex (2,3,8),true,(61489/500000)⟩⟩,
    .regular ⟨.polynomial 4,[17,
    43,
    325,
    318,
    328],⟨areaIndex (0,5,8),true,(37629/250000)⟩⟩,
    .regular ⟨.polynomial 29,[61,
    8,
    326,
    280,
    327],⟨areaIndex (2,6,8),true,(2411/15625)⟩⟩,
    .regular ⟨.polynomial 30,[327,
    255,
    306,
    0,
    34],⟨areaIndex (2,8,9),true,(29947/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (2,8,9),true,(29947/200000)⟩,
    ⟨areaIndex (2,6,8),true,(2411/15625)⟩,
    ⟨areaIndex (0,5,8),true,(37629/250000)⟩,
    ⟨areaIndex (2,3,8),true,(61489/500000)⟩,
    ⟨areaIndex (2,3,5),true,(47839/250000)⟩,
    ⟨areaIndex (6,7,8),false,(220083/500000)⟩,
    ⟨areaIndex (5,7,8),true,(87391/200000)⟩,
    ⟨areaIndex (5,6,8),true,(2693/8000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 31,[57,
    39,
    29,
    277,
    41],⟨areaIndex (4,7,9),true,(32009/250000)⟩⟩,
    .regular ⟨.polynomial 6,[20,
    3,
    19,
    17,
    310],⟨areaIndex (0,3,5),true,(206701/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[21,
    8,
    18,
    274,
    311],⟨areaIndex (3,5,7),true,(41451/200000)⟩⟩,
    .regular ⟨.polynomial 8,[324,
    11,
    20,
    273,
    320],⟨areaIndex (4,5,7),true,(18619/200000)⟩⟩,
    .regular ⟨.polynomial 32,[26,
    3,
    33,
    99,
    42],⟨areaIndex (0,4,9),true,(59817/500000)⟩⟩,
    .regular ⟨.polynomial 34,[318,
    12,
    20,
    54,
    10],⟨areaIndex (0,5,6),true,(44097/250000)⟩⟩,
    .regular ⟨.polynomial 35,[100,
    15,
    296,
    289,
    40],⟨areaIndex (1,4,6),true,(56101/500000)⟩⟩,
    .regular ⟨.polynomial 36,[101,
    14,
    297,
    289,
    41],⟨areaIndex (1,5,6),true,(15689/125000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (1,5,6),true,(15689/125000)⟩,
    ⟨areaIndex (1,4,6),true,(56101/500000)⟩,
    ⟨areaIndex (0,5,6),true,(44097/250000)⟩,
    ⟨areaIndex (0,4,9),true,(59817/500000)⟩,
    ⟨areaIndex (4,5,7),true,(18619/200000)⟩,
    ⟨areaIndex (3,5,7),true,(41451/200000)⟩,
    ⟨areaIndex (0,3,5),true,(206701/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(32009/250000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 37,[20,
    103,
    36,
    285,
    48],⟨areaIndex (1,4,9),true,(160129/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[233,
    40,
    35,
    53,
    46],⟨areaIndex (2,3,6),true,(105983/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[234,
    18,
    261,
    53,
    15],⟨areaIndex (2,4,7),true,(129833/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[293,
    53,
    235,
    18,
    45],⟨areaIndex (5,6,7),true,(68367/500000)⟩⟩,
    .regular ⟨.polynomial 10,[56,
    19,
    105,
    0,
    17],⟨areaIndex (3,5,6),true,(164569/1000000)⟩⟩,
    .support 11 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [25,
    347] ⟨areaIndex (0,3,9),true,(136581/1000000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [23,
    49] ⟨areaIndex (0,4,8),true,(142691/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[349,
    316,
    341,
    348,
    10,
    6,
    292],⟨areaIndex (4,6,9),true,(107807/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (4,6,9),true,(107807/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(142691/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(136581/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(164569/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(68367/500000)⟩,
    ⟨areaIndex (2,4,7),true,(129833/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(105983/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(160129/1000000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[345,
    298,
    10,
    79,
    35,
    302,
    13],⟨areaIndex (3,6,7),true,(35297/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[346,
    299,
    11,
    80,
    34,
    6,
    13],⟨areaIndex (4,6,7),true,(28557/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[347,
    300,
    12,
    81,
    328,
    269,
    24],⟨areaIndex (6,7,8),true,(2023/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[54,
    275,
    326,
    49,
    345,
    341],⟨areaIndex (0,3,9),false,(53847/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[55,
    276,
    327,
    50,
    18,
    7,
    295],⟨areaIndex (3,5,9),false,(30279/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[56,
    277,
    328,
    51,
    40,
    4,
    293],⟨areaIndex (3,7,9),true,(14291/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[57,
    278,
    329,
    52,
    38,
    10,
    282],⟨areaIndex (5,7,9),false,(233911/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[58,
    279,
    330,
    53,
    336,
    28],⟨areaIndex (6,7,9),false,(268129/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (6,7,9),false,(268129/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(233911/500000)⟩,
    ⟨areaIndex (3,7,9),true,(14291/100000)⟩,
    ⟨areaIndex (3,5,9),false,(30279/100000)⟩,
    ⟨areaIndex (0,3,9),false,(53847/125000)⟩,
    ⟨areaIndex (6,7,8),true,(2023/8000)⟩,
    ⟨areaIndex (4,6,7),true,(28557/200000)⟩,
    ⟨areaIndex (3,6,7),true,(35297/250000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[333,
    5,
    39,
    337,
    41,
    9],⟨areaIndex (0,4,6),true,(174741/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[334,
    6,
    40,
    338,
    334],⟨areaIndex (0,6,8),false,(526163/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[335,
    7,
    41,
    339,
    353,
    277],⟨areaIndex (2,6,8),false,(207133/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[336,
    8,
    42,
    340,
    348,
    23,
    297],⟨areaIndex (4,5,6),true,(23259/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,4,5,false⟩,[337,
    64,
    335,
    57,
    349,
    24,
    298],⟨areaIndex (4,5,9),true,(9301/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[61,
    52,
    59,
    342,
    364,
    334,
    43],⟨areaIndex (1,2,6),true,(12877/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[336,
    312,
    22,
    0,
    105,
    33,
    306],⟨areaIndex (3,6,8),true,(36437/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[326,
    13,
    322,
    24,
    43,
    308,
    9],⟨areaIndex (3,6,9),true,(67933/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,6,9),true,(67933/500000)⟩,
    ⟨areaIndex (3,6,8),true,(36437/200000)⟩,
    ⟨areaIndex (1,2,6),true,(12877/100000)⟩,
    ⟨areaIndex (4,5,9),true,(9301/100000)⟩,
    ⟨areaIndex (4,5,6),true,(23259/250000)⟩,
    ⟨areaIndex (2,6,8),false,(207133/500000)⟩,
    ⟨areaIndex (0,6,8),false,(526163/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174741/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[310,
    296,
    303,
    309,
    358,
    7,
    47],⟨areaIndex (0,6,9),true,(76437/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[311,
    297,
    304,
    310,
    52,
    50,
    343],⟨areaIndex (0,7,9),true,(409243/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[312,
    298,
    305,
    311,
    47,
    331,
    45],⟨areaIndex (1,5,9),true,(24933/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[313,
    299,
    306,
    312,
    39,
    319,
    45],⟨areaIndex (2,5,9),true,(169277/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[314,
    300,
    307,
    313,
    26,
    319,
    37],⟨areaIndex (2,6,9),true,(6661/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[315,
    301,
    308,
    314,
    24,
    9,
    44],⟨areaIndex (5,6,9),true,(150627/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[316,
    302,
    309,
    315,
    35,
    34,
    44],⟨areaIndex (5,7,9),true,(88401/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[305,
    75,
    303,
    38,
    360,
    55,
    41],⟨areaIndex (0,5,9),true,(34963/250000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,5,9),true,(34963/250000)⟩,
    ⟨areaIndex (5,7,9),true,(88401/500000)⟩,
    ⟨areaIndex (5,6,9),true,(150627/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(6661/62500)⟩,
    ⟨areaIndex (2,5,9),true,(169277/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(24933/125000)⟩,
    ⟨areaIndex (0,7,9),true,(409243/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(76437/500000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.polynomial 12,[366,
    103,
    30],⟨areaIndex (0,2,3),true,(78481/250000)⟩⟩,
    .regular ⟨.polynomial 13,[35,
    104,
    323],⟨areaIndex (0,2,5),true,(384329/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[368,
    355,
    25],⟨areaIndex (0,3,7),true,(81797/250000)⟩⟩,
    .regular ⟨.polynomial 15,[350,
    29,
    314],⟨areaIndex (0,3,8),true,(322581/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[19,
    357,
    26],⟨areaIndex (0,4,7),true,(205263/500000)⟩⟩,
    .regular ⟨.polynomial 41,[39,
    358,
    33],⟨areaIndex (0,5,7),true,(203061/500000)⟩⟩,
    .regular ⟨.polynomial 17,[353,
    13,
    302],⟨areaIndex (0,6,8),true,(169437/500000)⟩⟩,
    .regular ⟨.polynomial 19,[39,
    348,
    34],⟨areaIndex (1,3,5),true,(383081/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (1,3,5),true,(383081/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(169437/500000)⟩,
    ⟨areaIndex (0,5,7),true,(203061/500000)⟩,
    ⟨areaIndex (0,4,7),true,(205263/500000)⟩,
    ⟨areaIndex (0,3,8),true,(322581/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(81797/250000)⟩,
    ⟨areaIndex (0,2,5),true,(384329/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(78481/250000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 20,[349,
    338,
    17],⟨areaIndex (1,3,8),true,(73637/200000)⟩⟩,
    .regular ⟨.polynomial 21,[350,
    338,
    17],⟨areaIndex (1,3,9),true,(160933/500000)⟩⟩,
    .regular ⟨.polynomial 22,[338,
    15,
    309],⟨areaIndex (1,5,8),true,(48183/125000)⟩⟩,
    .regular ⟨.polynomial 23,[51,
    15,
    310],⟨areaIndex (2,5,8),true,(103003/250000)⟩⟩,
    .regular ⟨.polynomial 24,[316,
    36,
    308],⟨areaIndex (4,6,8),true,(293807/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[317,
    52,
    89],⟨areaIndex (4,7,8),true,(388193/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[313,
    16,
    310],⟨areaIndex (5,6,8),true,(336627/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[314,
    16,
    91],⟨areaIndex (5,7,8),true,(436959/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (5,7,8),true,(436959/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(336627/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(388193/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(293807/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(103003/250000)⟩,
    ⟨areaIndex (1,5,8),true,(48183/125000)⟩,
    ⟨areaIndex (1,3,9),true,(160933/500000)⟩,
    ⟨areaIndex (1,3,8),true,(73637/200000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 0,[365,
    369,
    9],⟨areaIndex (6,7,8),false,(110041/250000)⟩⟩,
    .regular ⟨.polynomial 2,[16,
    5,
    15,
    60,
    384],⟨areaIndex (2,3,5),true,(598/3125)⟩⟩,
    .regular ⟨.polynomial 4,[16,
    43,
    386,
    379,
    389],⟨areaIndex (0,5,8),true,(150519/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[54,
    37,
    25,
    336,
    39],⟨areaIndex (4,7,9),true,(128039/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    1,
    16,
    14,
    369],⟨areaIndex (0,3,5),true,(41341/200000)⟩⟩,
    .regular ⟨.polynomial 7,[18,
    5,
    15,
    333,
    370],⟨areaIndex (3,5,7),true,(103629/500000)⟩⟩,
    .regular ⟨.polynomial 8,[383,
    8,
    17,
    332,
    379],⟨areaIndex (4,5,7),true,(93097/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[23,
    3,
    29,
    34,
    40],⟨areaIndex (0,4,9),true,(119639/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,4,9),true,(119639/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(93097/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(103629/500000)⟩,
    ⟨areaIndex (0,3,5),true,(41341/200000)⟩,
    ⟨areaIndex (4,7,9),true,(128039/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(150519/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(598/3125)⟩,
    ⟨areaIndex (6,7,8),false,(110041/250000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 34,[377,
    9,
    17,
    52,
    7],⟨areaIndex (0,5,6),true,(176393/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[375,
    321,
    372,
    46,
    39],⟨areaIndex (7,8,9),true,(83579/500000)⟩⟩,
    .regular ⟨.polynomial 35,[36,
    13,
    356,
    349,
    39],⟨areaIndex (1,4,6),true,(28051/250000)⟩⟩,
    .regular ⟨.polynomial 36,[37,
    12,
    357,
    349,
    40],⟨areaIndex (1,5,6),true,(62757/500000)⟩⟩,
    .regular ⟨.polynomial 37,[18,
    39,
    33,
    345,
    47],⟨areaIndex (1,4,9),true,(160133/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[293,
    37,
    32,
    52,
    45],⟨areaIndex (2,3,6),true,(21197/200000)⟩⟩,
    .regular ⟨.polynomial 9,[294,
    16,
    321,
    52,
    13],⟨areaIndex (2,4,7),true,(129837/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[353,
    52,
    295,
    16,
    44],⟨areaIndex (5,6,7),true,(27347/200000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (5,6,7),true,(27347/200000)⟩,
    ⟨areaIndex (2,4,7),true,(129837/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(21197/200000)⟩,
    ⟨areaIndex (1,4,9),true,(160133/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(62757/500000)⟩,
    ⟨areaIndex (1,4,6),true,(28051/250000)⟩,
    ⟨areaIndex (7,8,9),true,(83579/500000)⟩,
    ⟨areaIndex (0,5,6),true,(176393/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 10,[55,
    17,
    41,
    0,
    15],⟨areaIndex (3,5,6),true,(41143/250000)⟩⟩,
    .support 11 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [23,
    407] ⟨areaIndex (0,3,9),true,(68291/500000)⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [21,
    48] ⟨areaIndex (0,4,8),true,(35673/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[409,
    376,
    401,
    408,
    11,
    6,
    352],⟨areaIndex (4,6,9),true,(3369/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[405,
    358,
    11,
    139,
    33,
    362,
    14],⟨areaIndex (3,6,7),true,(141189/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[406,
    359,
    12,
    140,
    32,
    6,
    14],⟨areaIndex (4,6,7),true,(142789/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[407,
    360,
    13,
    141,
    388,
    329,
    22],⟨areaIndex (6,7,8),true,(63219/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[53,
    335,
    386,
    46,
    18,
    6,
    354],⟨areaIndex (3,5,9),false,(75697/250000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,5,9),false,(75697/250000)⟩,
    ⟨areaIndex (6,7,8),true,(63219/250000)⟩,
    ⟨areaIndex (4,6,7),true,(142789/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(141189/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(3369/31250)⟩,
    ⟨areaIndex (0,4,8),true,(35673/250000)⟩,
    ⟨areaIndex (0,3,9),true,(68291/500000)⟩,
    ⟨areaIndex (3,5,6),true,(41143/250000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[54,
    336,
    387,
    47,
    34,
    8,
    340],⟨areaIndex (5,7,9),false,(23391/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[55,
    337,
    388,
    48,
    394,
    24],⟨areaIndex (6,7,9),false,(8379/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,4,true⟩,[391,
    3,
    35,
    395,
    37,
    7],⟨areaIndex (0,4,6),true,(43687/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[392,
    4,
    36,
    396,
    392],⟨areaIndex (0,6,8),false,(263081/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[393,
    5,
    37,
    397,
    411,
    335],⟨areaIndex (2,6,8),false,(414263/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[394,
    6,
    38,
    398,
    406,
    22,
    355],⟨areaIndex (4,5,6),true,(93037/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[381,
    8,
    377,
    19,
    36,
    363,
    64],⟨areaIndex (3,6,9),true,(135867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[365,
    351,
    358,
    364,
    413,
    4,
    40],⟨areaIndex (0,6,9),true,(38219/250000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,6,9),true,(38219/250000)⟩,
    ⟨areaIndex (3,6,9),true,(135867/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(93037/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(414263/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(263081/500000)⟩,
    ⟨areaIndex (0,4,6),true,(43687/250000)⟩,
    ⟨areaIndex (6,7,9),false,(8379/31250)⟩,
    ⟨areaIndex (5,7,9),false,(23391/50000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[366,
    352,
    359,
    365,
    45,
    43,
    398],⟨areaIndex (0,7,9),true,(409247/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[367,
    353,
    360,
    366,
    41,
    386,
    38],⟨areaIndex (1,5,9),true,(99733/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[368,
    354,
    361,
    367,
    32,
    374,
    38],⟨areaIndex (2,5,9),true,(84639/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[369,
    355,
    362,
    368,
    21,
    374,
    92],⟨areaIndex (2,6,9),true,(106577/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[370,
    356,
    363,
    369,
    19,
    6,
    37],⟨areaIndex (5,6,9),true,(150629/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[371,
    357,
    364,
    370,
    31,
    30,
    37],⟨areaIndex (5,7,9),true,(35361/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[360,
    28,
    358,
    34,
    415,
    48,
    35],⟨areaIndex (0,5,9),true,(139853/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[421,
    158,
    25],⟨areaIndex (0,2,3),true,(156963/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,2,3),true,(156963/500000)⟩,
    ⟨areaIndex (0,5,9),true,(139853/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(35361/200000)⟩,
    ⟨areaIndex (5,6,9),true,(150629/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(106577/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(84639/500000)⟩,
    ⟨areaIndex (1,5,9),true,(99733/500000)⟩,
    ⟨areaIndex (0,7,9),true,(409247/1000000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 13,[31,
    159,
    378],⟨areaIndex (0,2,5),true,(192167/500000)⟩⟩,
    .regular ⟨.polynomial 14,[423,
    410,
    20],⟨areaIndex (0,3,7),true,(327189/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[405,
    24,
    369],⟨areaIndex (0,3,8),true,(161291/500000)⟩⟩,
    .regular ⟨.polynomial 16,[16,
    412,
    21],⟨areaIndex (0,4,7),true,(410537/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[35,
    413,
    28],⟨areaIndex (0,5,7),true,(25383/62500)⟩⟩,
    .regular ⟨.polynomial 17,[408,
    13,
    357],⟨areaIndex (0,6,8),true,(84719/250000)⟩⟩,
    .regular ⟨.polynomial 19,[34,
    403,
    29],⟨areaIndex (1,3,5),true,(191543/500000)⟩⟩,
    .regular ⟨.polynomial 21,[404,
    392,
    16],⟨areaIndex (1,3,9),true,(321867/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (1,3,9),true,(321867/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(191543/500000)⟩,
    ⟨areaIndex (0,6,8),true,(84719/250000)⟩,
    ⟨areaIndex (0,5,7),true,(25383/62500)⟩,
    ⟨areaIndex (0,4,7),true,(410537/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(161291/500000)⟩,
    ⟨areaIndex (0,3,7),true,(327189/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(192167/500000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.polynomial 22,[392,
    14,
    363],⟨areaIndex (1,5,8),true,(192733/500000)⟩⟩,
    .regular ⟨.polynomial 23,[105,
    14,
    364],⟨areaIndex (2,5,8),true,(412013/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[370,
    30,
    362],⟨areaIndex (4,6,8),true,(18363/62500)⟩⟩,
    .regular ⟨.polynomial 25,[371,
    47,
    41],⟨areaIndex (4,7,8),true,(388197/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[367,
    15,
    364],⟨areaIndex (5,6,8),true,(336629/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[368,
    15,
    43],⟨areaIndex (5,7,8),true,(436963/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[419,
    423,
    8],⟨areaIndex (6,7,8),false,(220081/500000)⟩⟩,
    .regular ⟨.polynomial 2,[15,
    5,
    14,
    114,
    438],⟨areaIndex (2,3,5),true,(95681/500000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (2,3,5),true,(95681/500000)⟩,
    ⟨areaIndex (6,7,8),false,(220081/500000)⟩,
    ⟨areaIndex (5,7,8),true,(436963/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(336629/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(388197/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(18363/62500)⟩,
    ⟨areaIndex (2,5,8),true,(412013/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(192733/500000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 4,[15,
    37,
    440,
    433,
    443],⟨areaIndex (0,5,8),true,(3763/25000)⟩⟩,
    .regular ⟨.polynomial 29,[176,
    7,
    441,
    395,
    442],⟨areaIndex (2,6,8),true,(30861/200000)⟩⟩,
    .regular ⟨.polynomial 30,[442,
    370,
    421,
    0,
    30],⟨areaIndex (2,8,9),true,(18717/125000)⟩⟩,
    .regular ⟨.polynomial 31,[51,
    93,
    26,
    392,
    95],⟨areaIndex (4,7,9),true,(64021/500000)⟩⟩,
    .regular ⟨.polynomial 6,[18,
    3,
    17,
    15,
    425],⟨areaIndex (0,3,5),true,(51677/250000)⟩⟩,
    .regular ⟨.polynomial 7,[19,
    7,
    16,
    389,
    426],⟨areaIndex (3,5,7),true,(10363/50000)⟩⟩,
    .regular ⟨.polynomial 8,[439,
    10,
    18,
    388,
    435],⟨areaIndex (4,5,7),true,(93099/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[24,
    3,
    30,
    90,
    38],⟨areaIndex (0,4,9),true,(59821/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,4,9),true,(59821/500000)⟩,
    ⟨areaIndex (4,5,7),true,(93099/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(10363/50000)⟩,
    ⟨areaIndex (0,3,5),true,(51677/250000)⟩,
    ⟨areaIndex (4,7,9),true,(64021/500000)⟩,
    ⟨areaIndex (2,8,9),true,(18717/125000)⟩,
    ⟨areaIndex (2,6,8),true,(30861/200000)⟩,
    ⟨areaIndex (0,5,8),true,(3763/25000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 33,[20,
    18,
    45,
    433,
    429],⟨areaIndex (0,4,6),true,(174753/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[434,
    12,
    19,
    49,
    10],⟨areaIndex (0,5,6),true,(35279/200000)⟩⟩,
    .regular ⟨.polynomial 35,[92,
    15,
    412,
    405,
    37],⟨areaIndex (1,4,6),true,(22441/200000)⟩⟩,
    .regular ⟨.polynomial 36,[93,
    14,
    413,
    405,
    38],⟨areaIndex (1,5,6),true,(31379/250000)⟩⟩,
    .regular ⟨.polynomial 37,[20,
    95,
    34,
    401,
    44],⟨areaIndex (1,4,9),true,(32027/200000)⟩⟩,
    .regular ⟨.polynomial 38,[349,
    38,
    33,
    48,
    43],⟨areaIndex (2,3,6),true,(105987/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[350,
    18,
    377,
    48,
    15],⟨areaIndex (2,4,7),true,(1623/12500)⟩⟩,
    .regular ⟨.polynomial 39,[409,
    48,
    351,
    18,
    42],⟨areaIndex (5,6,7),true,(136737/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (5,6,7),true,(136737/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(1623/12500)⟩,
    ⟨areaIndex (2,3,6),true,(105987/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(32027/200000)⟩,
    ⟨areaIndex (1,5,6),true,(31379/250000)⟩,
    ⟨areaIndex (1,4,6),true,(22441/200000)⟩,
    ⟨areaIndex (0,5,6),true,(35279/200000)⟩,
    ⟨areaIndex (0,4,6),true,(174753/1000000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 10,[51,
    19,
    97,
    0,
    17],⟨areaIndex (3,5,6),true,(6583/40000)⟩⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [22,
    45] ⟨areaIndex (0,4,8),true,(142693/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[464,
    431,
    456,
    463,
    10,
    5,
    407],⟨areaIndex (4,6,9),true,(107809/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[460,
    413,
    9,
    194,
    31,
    4,
    12],⟨areaIndex (4,6,7),true,(17849/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[48,
    388,
    439,
    44,
    458,
    454],⟨areaIndex (0,3,9),false,(17231/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[49,
    389,
    440,
    45,
    16,
    4,
    408],⟨areaIndex (3,5,9),false,(151393/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[50,
    390,
    441,
    46,
    33,
    6,
    394],⟨areaIndex (5,7,9),false,(233909/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[444,
    56,
    33,
    448,
    462,
    386],⟨areaIndex (2,6,8),false,(414261/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (2,6,8),false,(414261/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(233909/500000)⟩,
    ⟨areaIndex (3,5,9),false,(151393/500000)⟩,
    ⟨areaIndex (0,3,9),false,(17231/40000)⟩,
    ⟨areaIndex (4,6,7),true,(17849/125000)⟩,
    ⟨areaIndex (4,6,9),true,(107809/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(142693/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(6583/40000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[445,
    57,
    34,
    449,
    457,
    17,
    406],⟨areaIndex (4,5,6),true,(46519/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[432,
    5,
    428,
    14,
    33,
    414,
    115],⟨areaIndex (3,6,9),true,(33967/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[416,
    402,
    409,
    415,
    464,
    17,
    36],⟨areaIndex (0,6,9),true,(152877/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[417,
    403,
    410,
    416,
    41,
    39,
    449],⟨areaIndex (0,7,9),true,(409249/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[418,
    404,
    411,
    417,
    37,
    437,
    35],⟨areaIndex (1,5,9),true,(199467/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[419,
    405,
    412,
    418,
    29,
    425,
    35],⟨areaIndex (2,5,9),true,(169279/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[420,
    406,
    413,
    419,
    13,
    5,
    33],⟨areaIndex (5,6,9),true,(15063/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[421,
    407,
    414,
    420,
    25,
    24,
    33],⟨areaIndex (5,7,9),true,(176807/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (5,7,9),true,(176807/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(15063/100000)⟩,
    ⟨areaIndex (2,5,9),true,(169279/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(199467/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(409249/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(152877/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(33967/250000)⟩,
    ⟨areaIndex (4,5,6),true,(46519/500000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[410,
    78,
    408,
    28,
    465,
    43,
    31],⟨areaIndex (0,5,9),true,(69927/500000)⟩⟩,
    .regular ⟨.polynomial 12,[471,
    208,
    19],⟨areaIndex (0,2,3),true,(39241/125000)⟩⟩,
    .regular ⟨.polynomial 13,[24,
    209,
    428],⟨areaIndex (0,2,5),true,(24021/62500)⟩⟩,
    .regular ⟨.polynomial 16,[26,
    460,
    15],⟨areaIndex (0,4,7),true,(82109/200000)⟩⟩,
    .regular ⟨.polynomial 41,[26,
    461,
    20],⟨areaIndex (0,5,7),true,(101533/250000)⟩⟩,
    .regular ⟨.polynomial 17,[456,
    10,
    405],⟨areaIndex (0,6,8),true,(338877/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[26,
    451,
    21],⟨areaIndex (1,3,5),true,(383091/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[452,
    440,
    13],⟨areaIndex (1,3,9),true,(80467/250000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (1,3,9),true,(80467/250000)⟩,
    ⟨areaIndex (1,3,5),true,(383091/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(338877/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(101533/250000)⟩,
    ⟨areaIndex (0,4,7),true,(82109/200000)⟩,
    ⟨areaIndex (0,2,5),true,(24021/62500)⟩,
    ⟨areaIndex (0,2,3),true,(39241/125000)⟩,
    ⟨areaIndex (0,5,9),true,(69927/500000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.polynomial 22,[440,
    11,
    411],⟨areaIndex (1,5,8),true,(385467/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[38,
    11,
    412],⟨areaIndex (2,5,8),true,(82403/200000)⟩⟩,
    .regular ⟨.polynomial 24,[418,
    23,
    410],⟨areaIndex (4,6,8),true,(293809/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[419,
    39,
    89],⟨areaIndex (4,7,8),true,(1941/5000)⟩⟩,
    .regular ⟨.polynomial 26,[415,
    13,
    412],⟨areaIndex (5,6,8),true,(33663/100000)⟩⟩,
    .regular ⟨.polynomial 27,[416,
    13,
    91],⟨areaIndex (5,7,8),true,(87393/200000)⟩⟩,
    .regular ⟨.polynomial 0,[467,
    471,
    8],⟨areaIndex (6,7,8),false,(440161/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[13,
    5,
    12,
    162,
    486],⟨areaIndex (2,3,5),true,(47841/250000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (2,3,5),true,(47841/250000)⟩,
    ⟨areaIndex (6,7,8),false,(440161/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(87393/200000)⟩,
    ⟨areaIndex (5,6,8),true,(33663/100000)⟩,
    ⟨areaIndex (4,7,8),true,(1941/5000)⟩,
    ⟨areaIndex (4,6,8),true,(293809/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(82403/200000)⟩,
    ⟨areaIndex (1,5,8),true,(385467/1000000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 31,[40,
    138,
    20,
    437,
    27],⟨areaIndex (4,7,9),true,(32011/250000)⟩⟩,
    .regular ⟨.polynomial 7,[63,
    3,
    12,
    433,
    470],⟨areaIndex (3,5,7),true,(103631/500000)⟩⟩,
    .regular ⟨.polynomial 8,[483,
    6,
    14,
    432,
    479],⟨areaIndex (4,5,7),true,(931/10000)⟩⟩,
    .regular ⟨.polynomial 32,[18,
    2,
    23,
    134,
    28],⟨areaIndex (0,4,9),true,(29911/250000)⟩⟩,
    .regular ⟨.polynomial 33,[16,
    14,
    34,
    477,
    473],⟨areaIndex (0,4,6),true,(43689/250000)⟩⟩,
    .regular ⟨.polynomial 34,[478,
    8,
    15,
    37,
    6],⟨areaIndex (0,5,6),true,(88199/500000)⟩⟩,
    .regular ⟨.polynomial 35,[136,
    11,
    456,
    449,
    30],⟨areaIndex (1,4,6),true,(56103/500000)⟩⟩,
    .regular ⟨.polynomial 37,[15,
    138,
    26,
    444,
    33],⟨areaIndex (1,4,9),true,(160137/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (1,4,9),true,(160137/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(56103/500000)⟩,
    ⟨areaIndex (0,5,6),true,(88199/500000)⟩,
    ⟨areaIndex (0,4,6),true,(43689/250000)⟩,
    ⟨areaIndex (0,4,9),true,(29911/250000)⟩,
    ⟨areaIndex (4,5,7),true,(931/10000)⟩,
    ⟨areaIndex (3,5,7),true,(103631/500000)⟩,
    ⟨areaIndex (4,7,9),true,(32011/250000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.polynomial 9,[392,
    12,
    419,
    36,
    9],⟨areaIndex (2,4,7),true,(64921/500000)⟩⟩,
    .regular ⟨.polynomial 39,[451,
    90,
    393,
    12,
    33],⟨areaIndex (5,6,7),true,(68369/500000)⟩⟩,
    .regular ⟨.polynomial 10,[93,
    13,
    139,
    0,
    11],⟨areaIndex (3,5,6),true,(5143/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[505,
    472,
    497,
    504,
    7,
    3,
    448],⟨areaIndex (4,6,9),true,(10781/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[501,
    454,
    6,
    235,
    24,
    3,
    9],⟨areaIndex (4,6,7),true,(28559/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[502,
    455,
    7,
    236,
    483,
    424,
    15],⟨areaIndex (6,7,8),true,(252877/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[483,
    0,
    24,
    487,
    483],⟨areaIndex (0,6,8),false,(526161/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[484,
    1,
    25,
    488,
    502,
    426],⟨areaIndex (2,6,8),false,(20713/50000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,6,8),false,(20713/50000)⟩,
    ⟨areaIndex (0,6,8),false,(526161/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(252877/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(28559/200000)⟩,
    ⟨areaIndex (4,6,9),true,(10781/100000)⟩,
    ⟨areaIndex (3,5,6),true,(5143/31250)⟩,
    ⟨areaIndex (5,6,7),true,(68369/500000)⟩,
    ⟨areaIndex (2,4,7),true,(64921/500000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[471,
    3,
    467,
    9,
    24,
    453,
    154],⟨areaIndex (3,6,9),true,(135869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[455,
    441,
    448,
    454,
    503,
    12,
    27],⟨areaIndex (0,6,9),true,(76439/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[456,
    442,
    449,
    455,
    80,
    30,
    488],⟨areaIndex (0,7,9),true,(409251/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[457,
    443,
    450,
    456,
    28,
    476,
    26],⟨areaIndex (1,5,9),true,(49867/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[458,
    444,
    451,
    457,
    20,
    464,
    26],⟨areaIndex (2,5,9),true,(529/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[459,
    445,
    452,
    458,
    10,
    44,
    24],⟨areaIndex (5,6,9),true,(150631/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[460,
    446,
    453,
    459,
    20,
    19,
    24],⟨areaIndex (5,7,9),true,(176809/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[17,
    246,
    465],⟨areaIndex (0,2,5),true,(384339/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,2,5),true,(384339/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(176809/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(150631/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(529/3125)⟩,
    ⟨areaIndex (1,5,9),true,(49867/250000)⟩,
    ⟨areaIndex (0,7,9),true,(409251/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(76439/500000)⟩,
    ⟨areaIndex (3,6,9),true,(135869/1000000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.polynomial 16,[19,
    497,
    11],⟨areaIndex (0,4,7),true,(410551/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[19,
    498,
    15],⟨areaIndex (0,5,7),true,(50767/125000)⟩⟩,
    .regular ⟨.polynomial 17,[493,
    8,
    442],⟨areaIndex (0,6,8),true,(169439/500000)⟩⟩,
    .regular ⟨.polynomial 21,[488,
    476,
    10],⟨areaIndex (1,3,9),true,(321869/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[476,
    8,
    447],⟨areaIndex (1,5,8),true,(96367/250000)⟩⟩,
    .regular ⟨.polynomial 23,[74,
    8,
    448],⟨areaIndex (2,5,8),true,(25751/62500)⟩⟩,
    .regular ⟨.polynomial 24,[454,
    18,
    446],⟨areaIndex (4,6,8),true,(29381/100000)⟩⟩,
    .regular ⟨.polynomial 25,[455,
    30,
    125],⟨areaIndex (4,7,8),true,(194101/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (4,7,8),true,(194101/500000)⟩,
    ⟨areaIndex (4,6,8),true,(29381/100000)⟩,
    ⟨areaIndex (2,5,8),true,(25751/62500)⟩,
    ⟨areaIndex (1,5,8),true,(96367/250000)⟩,
    ⟨areaIndex (1,3,9),true,(321869/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(169439/500000)⟩,
    ⟨areaIndex (0,5,7),true,(50767/125000)⟩,
    ⟨areaIndex (0,4,7),true,(410551/1000000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.polynomial 26,[451,
    10,
    448],⟨areaIndex (5,6,8),true,(336631/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[452,
    10,
    127],⟨areaIndex (5,7,8),true,(436967/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[503,
    507,
    7],⟨areaIndex (6,7,8),false,(2751/6250)⟩⟩,
    .regular ⟨.polynomial 4,[11,
    65,
    523,
    516,
    526],⟨areaIndex (0,5,8),true,(75261/500000)⟩⟩,
    .regular ⟨.polynomial 31,[32,
    174,
    17,
    473,
    63],⟨areaIndex (4,7,9),true,(25609/200000)⟩⟩,
    .regular ⟨.polynomial 7,[99,
    3,
    11,
    469,
    506],⟨areaIndex (3,5,7),true,(207263/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[519,
    6,
    13,
    468,
    515],⟨areaIndex (4,5,7),true,(93101/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[14,
    12,
    69,
    512,
    508],⟨areaIndex (0,4,6),true,(174759/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,4,6),true,(174759/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(93101/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(207263/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(25609/200000)⟩,
    ⟨areaIndex (0,5,8),true,(75261/500000)⟩,
    ⟨areaIndex (6,7,8),false,(2751/6250)⟩,
    ⟨areaIndex (5,7,8),true,(436967/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(336631/1000000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 34,[513,
    7,
    13,
    30,
    5],⟨areaIndex (0,5,6),true,(176399/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[511,
    457,
    508,
    27,
    26],⟨areaIndex (7,8,9),true,(167159/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[172,
    11,
    492,
    485,
    26],⟨areaIndex (1,4,6),true,(112207/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[427,
    11,
    454,
    30,
    8],⟨areaIndex (2,4,7),true,(129843/1000000)⟩⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [13,
    29] ⟨areaIndex (0,4,8),true,(71347/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[534,
    487,
    4,
    268,
    20,
    1,
    6],⟨areaIndex (4,6,7),true,(35699/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[31,
    462,
    513,
    28,
    20,
    36,
    466],⟨areaIndex (5,7,9),false,(58477/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[32,
    463,
    514,
    29,
    520,
    12],⟨areaIndex (6,7,9),false,(67031/250000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (6,7,9),false,(67031/250000)⟩,
    ⟨areaIndex (5,7,9),false,(58477/125000)⟩,
    ⟨areaIndex (4,6,7),true,(35699/250000)⟩,
    ⟨areaIndex (0,4,8),true,(71347/500000)⟩,
    ⟨areaIndex (2,4,7),true,(129843/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(112207/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(167159/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176399/1000000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[517,
    34,
    21,
    521,
    535,
    459],⟨areaIndex (2,6,8),false,(414259/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[518,
    35,
    22,
    522,
    530,
    10,
    479],⟨areaIndex (4,5,6),true,(93039/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[505,
    4,
    501,
    7,
    22,
    487,
    188],⟨areaIndex (3,6,9),true,(13587/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[489,
    475,
    482,
    488,
    537,
    11,
    24],⟨areaIndex (0,6,9),true,(152879/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[490,
    476,
    483,
    489,
    114,
    27,
    522],⟨areaIndex (0,7,9),true,(102313/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[491,
    477,
    484,
    490,
    42,
    3,
    20],⟨areaIndex (5,6,9),true,(18829/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[492,
    478,
    485,
    491,
    16,
    15,
    20],⟨areaIndex (5,7,9),true,(17681/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[481,
    13,
    479,
    18,
    536,
    29,
    19],⟨areaIndex (0,5,9),true,(8741/62500)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,5,9),true,(8741/62500)⟩,
    ⟨areaIndex (5,7,9),true,(17681/100000)⟩,
    ⟨areaIndex (5,6,9),true,(18829/125000)⟩,
    ⟨areaIndex (0,7,9),true,(102313/250000)⟩,
    ⟨areaIndex (0,6,9),true,(152879/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(13587/100000)⟩,
    ⟨areaIndex (4,5,6),true,(93039/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(414259/1000000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 16,[16,
    529,
    10],⟨areaIndex (0,4,7),true,(82111/200000)⟩⟩,
    .regular ⟨.polynomial 41,[16,
    530,
    47],⟨areaIndex (0,5,7),true,(406137/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[525,
    6,
    474],⟨areaIndex (0,6,8),true,(338879/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[520,
    508,
    8],⟨areaIndex (1,3,9),true,(32187/100000)⟩⟩,
    .regular ⟨.polynomial 25,[484,
    23,
    18],⟨areaIndex (4,7,8),true,(97051/250000)⟩⟩,
    .regular ⟨.polynomial 26,[480,
    7,
    477],⟨areaIndex (5,6,8),true,(42079/125000)⟩⟩,
    .regular ⟨.polynomial 27,[481,
    7,
    20],⟨areaIndex (5,7,8),true,(436969/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[532,
    536,
    4],⟨areaIndex (6,7,8),false,(440159/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (6,7,8),false,(440159/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(436969/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(42079/125000)⟩,
    ⟨areaIndex (4,7,8),true,(97051/250000)⟩,
    ⟨areaIndex (1,3,9),true,(32187/100000)⟩,
    ⟨areaIndex (0,6,8),true,(338879/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(406137/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(82111/200000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.polynomial 5,[477,
    5,
    552,
    537,
    533],⟨areaIndex (0,2,6),true,(57471/500000)⟩⟩,
    .regular ⟨.polynomial 7,[127,
    2,
    7,
    497,
    534],⟨areaIndex (3,5,7),true,(6477/31250)⟩⟩,
    .regular ⟨.polynomial 8,[547,
    5,
    9,
    496,
    543],⟨areaIndex (4,5,7),true,(46551/500000)⟩⟩,
    .regular ⟨.polynomial 32,[11,
    30,
    14,
    198,
    20],⟨areaIndex (0,4,9),true,(59823/500000)⟩⟩,
    .regular ⟨.polynomial 33,[11,
    9,
    23,
    541,
    537],⟨areaIndex (0,4,6),true,(174761/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[542,
    7,
    10,
    59,
    5],⟨areaIndex (0,5,6),true,(441/2500)⟩⟩,
    .regular ⟨.polynomial 36,[200,
    8,
    520,
    512,
    21],⟨areaIndex (1,5,6),true,(62759/500000)⟩⟩,
    .regular ⟨.polynomial 38,[455,
    20,
    139,
    154,
    23],⟨areaIndex (2,3,6),true,(10599/100000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (2,3,6),true,(10599/100000)⟩,
    ⟨areaIndex (1,5,6),true,(62759/500000)⟩,
    ⟨areaIndex (0,5,6),true,(441/2500)⟩,
    ⟨areaIndex (0,4,6),true,(174761/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(59823/500000)⟩,
    ⟨areaIndex (4,5,7),true,(46551/500000)⟩,
    ⟨areaIndex (3,5,7),true,(6477/31250)⟩,
    ⟨areaIndex (0,2,6),true,(57471/500000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 9,[456,
    11,
    483,
    26,
    8],⟨areaIndex (2,4,7),true,(32461/250000)⟩⟩,
    .regular ⟨.polynomial 39,[515,
    59,
    457,
    11,
    24],⟨areaIndex (5,6,7),true,(136739/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[157,
    12,
    203,
    0,
    10],⟨areaIndex (3,5,6),true,(82289/500000)⟩⟩,
    .support 11 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [15,
    569] ⟨areaIndex (0,3,9),true,(17073/125000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[565,
    518,
    6,
    11,
    564,
    46],⟨areaIndex (2,6,8),true,(77153/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[566,
    519,
    7,
    12,
    139,
    523,
    11],⟨areaIndex (3,6,7),true,(14119/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[567,
    520,
    8,
    13,
    21,
    5,
    11],⟨areaIndex (4,6,7),true,(71399/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[568,
    521,
    9,
    14,
    549,
    490,
    16],⟨areaIndex (6,7,8),true,(126439/500000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (6,7,8),true,(126439/500000)⟩,
    ⟨areaIndex (4,6,7),true,(71399/500000)⟩,
    ⟨areaIndex (3,6,7),true,(14119/100000)⟩,
    ⟨areaIndex (2,6,8),true,(77153/500000)⟩,
    ⟨areaIndex (0,3,9),true,(17073/125000)⟩,
    ⟨areaIndex (3,5,6),true,(82289/500000)⟩,
    ⟨areaIndex (5,6,7),true,(136739/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(32461/250000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,3,7,true⟩,[65,
    496,
    547,
    28,
    142,
    2,
    512],⟨areaIndex (3,7,9),true,(142911/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[550,
    1,
    22,
    554,
    550],⟨areaIndex (0,6,8),false,(6577/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[551,
    2,
    23,
    555,
    569,
    493],⟨areaIndex (2,6,8),false,(414257/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[538,
    4,
    534,
    40,
    23,
    520,
    2],⟨areaIndex (3,6,9),true,(135871/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[522,
    508,
    515,
    521,
    146,
    27,
    554],⟨areaIndex (0,7,9),true,(409253/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[523,
    509,
    516,
    522,
    13,
    528,
    8],⟨areaIndex (2,6,9),true,(53289/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[524,
    510,
    517,
    523,
    20,
    19,
    23],⟨areaIndex (5,7,9),true,(176811/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[573,
    22,
    15],⟨areaIndex (0,2,3),true,(78483/250000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,2,3),true,(78483/250000)⟩,
    ⟨areaIndex (5,7,9),true,(176811/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(53289/500000)⟩,
    ⟨areaIndex (0,7,9),true,(409253/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(135871/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(414257/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(6577/12500)⟩,
    ⟨areaIndex (3,7,9),true,(142911/1000000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.polynomial 13,[18,
    23,
    530],⟨areaIndex (0,2,5),true,(192171/500000)⟩⟩,
    .regular ⟨.polynomial 14,[575,
    562,
    11],⟨areaIndex (0,3,7),true,(32719/100000)⟩⟩,
    .regular ⟨.polynomial 15,[557,
    14,
    521],⟨areaIndex (0,3,8),true,(40323/125000)⟩⟩,
    .regular ⟨.polynomial 16,[22,
    564,
    12],⟨areaIndex (0,4,7),true,(410559/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[22,
    565,
    18],⟨areaIndex (0,5,7),true,(406139/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[22,
    554,
    18],⟨areaIndex (1,3,5),true,(47887/125000)⟩⟩,
    .regular ⟨.polynomial 21,[555,
    543,
    10],⟨areaIndex (1,3,9),true,(321871/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[514,
    8,
    53],⟨areaIndex (5,7,8),true,(43697/100000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (5,7,8),true,(43697/100000)⟩,
    ⟨areaIndex (1,3,9),true,(321871/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(47887/125000)⟩,
    ⟨areaIndex (0,5,7),true,(406139/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(410559/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(40323/125000)⟩,
    ⟨areaIndex (0,3,7),true,(32719/100000)⟩,
    ⟨areaIndex (0,2,5),true,(192171/500000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.polynomial 2,[8,
    66,
    7,
    259,
    583],⟨areaIndex (2,3,5),true,(191367/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[8,
    52,
    585,
    578,
    588],⟨areaIndex (0,5,8),true,(150523/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[30,
    17,
    13,
    535,
    125],⟨areaIndex (4,7,9),true,(64023/500000)⟩⟩,
    .regular ⟨.polynomial 6,[9,
    1,
    8,
    6,
    568],⟨areaIndex (0,3,5),true,(41343/200000)⟩⟩,
    .regular ⟨.polynomial 7,[10,
    4,
    7,
    532,
    569],⟨areaIndex (3,5,7),true,(41453/200000)⟩⟩,
    .regular ⟨.polynomial 33,[9,
    42,
    56,
    574,
    570],⟨areaIndex (0,4,6),true,(174763/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[575,
    40,
    43,
    28,
    38],⟨areaIndex (0,5,6),true,(176401/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[487,
    42,
    514,
    24,
    39],⟨areaIndex (2,4,7),true,(25969/200000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,4,7),true,(25969/200000)⟩,
    ⟨areaIndex (0,5,6),true,(176401/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174763/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(41453/200000)⟩,
    ⟨areaIndex (0,3,5),true,(41343/200000)⟩,
    ⟨areaIndex (4,7,9),true,(64023/500000)⟩,
    ⟨areaIndex (0,5,8),true,(150523/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(191367/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.polynomial 39,[546,
    24,
    488,
    42,
    21],⟨areaIndex (5,6,7),true,(6837/50000)⟩⟩,
    .regular ⟨.polynomial 10,[27,
    43,
    234,
    0,
    41],⟨areaIndex (3,5,6),true,(164579/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[595,
    548,
    3,
    41,
    14,
    2,
    39],⟨areaIndex (4,6,7),true,(142799/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[25,
    523,
    574,
    55,
    593,
    589],⟨areaIndex (0,3,9),false,(215387/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[26,
    524,
    575,
    56,
    8,
    2,
    543],⟨areaIndex (3,5,9),false,(302783/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[27,
    525,
    576,
    57,
    16,
    4,
    529],⟨areaIndex (5,7,9),false,(233907/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[28,
    526,
    577,
    58,
    583,
    46],⟨areaIndex (6,7,9),false,(268123/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[549,
    535,
    542,
    548,
    21,
    19,
    581],⟨areaIndex (0,7,9),true,(204627/500000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (0,7,9),true,(204627/500000)⟩,
    ⟨areaIndex (6,7,9),false,(268123/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(233907/500000)⟩,
    ⟨areaIndex (3,5,9),false,(302783/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(215387/500000)⟩,
    ⟨areaIndex (4,6,7),true,(142799/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(164579/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(6837/50000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[550,
    536,
    543,
    549,
    18,
    569,
    83],⟨areaIndex (1,5,9),true,(199469/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[551,
    537,
    544,
    550,
    16,
    557,
    83],⟨areaIndex (2,5,9),true,(169281/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[12,
    587,
    7],⟨areaIndex (0,4,7),true,(205281/500000)⟩⟩,
    .regular ⟨.polynomial 41,[12,
    588,
    10],⟨areaIndex (0,5,7),true,(406141/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[564,
    3,
    535],⟨areaIndex (1,5,8),true,(385469/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[162,
    3,
    536],⟨areaIndex (2,5,8),true,(412017/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[542,
    19,
    76],⟨areaIndex (4,7,8),true,(77641/200000)⟩⟩,
    .regular ⟨.polynomial 31,[51,
    38,
    7,
    556,
    11],⟨areaIndex (4,7,9),true,(128047/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (4,7,9),true,(128047/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(77641/200000)⟩,
    ⟨areaIndex (2,5,8),true,(412017/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(385469/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(406141/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(205281/500000)⟩,
    ⟨areaIndex (2,5,9),true,(169281/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(199469/1000000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 8,[601,
    1,
    5,
    550,
    597],⟨areaIndex (4,5,7),true,(93103/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[65,
    1,
    9,
    252,
    11],⟨areaIndex (0,4,9),true,(119647/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[7,
    63,
    77,
    595,
    591],⟨areaIndex (0,4,6),true,(43691/250000)⟩⟩,
    .regular ⟨.polynomial 34,[596,
    61,
    64,
    18,
    59],⟨areaIndex (0,5,6),true,(88201/500000)⟩⟩,
    .regular ⟨.polynomial 37,[29,
    255,
    11,
    561,
    15],⟨areaIndex (1,4,9),true,(8007/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[619,
    586,
    611,
    618,
    3,
    0,
    562],⟨areaIndex (4,6,9),true,(107811/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[615,
    568,
    2,
    61,
    11,
    22,
    5],⟨areaIndex (4,6,7),true,(357/2500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,4,5,false⟩,[596,
    47,
    68,
    600,
    608,
    6,
    557],⟨areaIndex (4,5,6),true,(1163/12500)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (4,5,6),true,(1163/12500)⟩,
    ⟨areaIndex (4,6,7),true,(357/2500)⟩,
    ⟨areaIndex (4,6,9),true,(107811/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(8007/50000)⟩,
    ⟨areaIndex (0,5,6),true,(88201/500000)⟩,
    ⟨areaIndex (0,4,6),true,(43691/250000)⟩,
    ⟨areaIndex (0,4,9),true,(119647/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(93103/1000000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[566,
    552,
    559,
    565,
    614,
    5,
    69],⟨areaIndex (0,6,9),true,(1911/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[567,
    553,
    560,
    566,
    39,
    14,
    599],⟨areaIndex (0,7,9),true,(81851/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[568,
    554,
    561,
    567,
    24,
    2,
    68],⟨areaIndex (5,6,9),true,(150633/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[569,
    555,
    562,
    568,
    30,
    10,
    35],⟨areaIndex (5,7,9),true,(44203/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[558,
    90,
    556,
    12,
    613,
    16,
    34],⟨areaIndex (0,5,9),true,(139857/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[10,
    606,
    6],⟨areaIndex (0,4,7),true,(102641/250000)⟩⟩,
    .regular ⟨.polynomial 41,[10,
    607,
    29],⟨areaIndex (0,5,7),true,(203071/500000)⟩⟩,
    .regular ⟨.polynomial 17,[602,
    6,
    551],⟨areaIndex (0,6,8),true,(1059/3125)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (0,6,8),true,(1059/3125)⟩,
    ⟨areaIndex (0,5,7),true,(203071/500000)⟩,
    ⟨areaIndex (0,4,7),true,(102641/250000)⟩,
    ⟨areaIndex (0,5,9),true,(139857/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(44203/250000)⟩,
    ⟨areaIndex (5,6,9),true,(150633/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(81851/200000)⟩,
    ⟨areaIndex (0,6,9),true,(1911/12500)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.polynomial 24,[560,
    10,
    552],⟨areaIndex (4,6,8),true,(293811/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[561,
    17,
    95],⟨areaIndex (4,7,8),true,(194103/500000)⟩⟩,
    .regular ⟨.polynomial 26,[557,
    7,
    554],⟨areaIndex (5,6,8),true,(336633/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[558,
    7,
    97],⟨areaIndex (5,7,8),true,(436971/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[609,
    613,
    4],⟨areaIndex (6,7,8),false,(220079/500000)⟩⟩,
    .regular ⟨.polynomial 32,[8,
    21,
    11,
    272,
    31],⟨areaIndex (0,4,9),true,(3739/31250)⟩⟩,
    .regular ⟨.polynomial 33,[8,
    6,
    97,
    615,
    611],⟨areaIndex (0,4,6),true,(34953/200000)⟩⟩,
    .regular ⟨.polynomial 34,[616,
    4,
    7,
    38,
    2],⟨areaIndex (0,5,6),true,(176403/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,5,6),true,(176403/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(34953/200000)⟩,
    ⟨areaIndex (0,4,9),true,(3739/31250)⟩,
    ⟨areaIndex (6,7,8),false,(220079/500000)⟩,
    ⟨areaIndex (5,7,8),true,(436971/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(336633/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(194103/500000)⟩,
    ⟨areaIndex (4,6,8),true,(293811/1000000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.polynomial 35,[274,
    7,
    594,
    587,
    61],⟨areaIndex (1,4,6),true,(7013/62500)⟩⟩,
    .regular ⟨.polynomial 36,[275,
    6,
    595,
    587,
    62],⟨areaIndex (1,5,6),true,(125519/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[530,
    8,
    557,
    19,
    5],⟨areaIndex (2,4,7),true,(64923/500000)⟩⟩,
    .support 40 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [10,
    65] ⟨areaIndex (0,4,8),true,(28539/200000)⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[66,
    564,
    615,
    19,
    13,
    43,
    568],⟨areaIndex (5,7,9),false,(467813/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[5,
    84,
    591],⟨areaIndex (0,2,5),true,(76869/200000)⟩⟩,
    .regular ⟨.polynomial 16,[7,
    623,
    23],⟨areaIndex (0,4,7),true,(82113/200000)⟩⟩,
    .regular ⟨.polynomial 41,[7,
    624,
    46],⟨areaIndex (0,5,7),true,(406143/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (0,5,7),true,(406143/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(82113/200000)⟩,
    ⟨areaIndex (0,2,5),true,(76869/200000)⟩,
    ⟨areaIndex (5,7,9),false,(467813/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(28539/200000)⟩,
    ⟨areaIndex (2,4,7),true,(64923/500000)⟩,
    ⟨areaIndex (1,5,6),true,(125519/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(7013/62500)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.polynomial 19,[6,
    613,
    46],⟨areaIndex (1,3,5),true,(191549/500000)⟩⟩,
    .regular ⟨.polynomial 4,[3,
    5,
    641,
    634,
    644],⟨areaIndex (0,5,8),true,(37631/250000)⟩⟩,
    .regular ⟨.polynomial 6,[64,
    0,
    63,
    2,
    623],⟨areaIndex (0,3,5),true,(206717/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[65,
    15,
    3,
    587,
    624],⟨areaIndex (3,5,7),true,(103633/500000)⟩⟩,
    .regular ⟨.polynomial 33,[5,
    20,
    8,
    629,
    625],⟨areaIndex (0,4,6),true,(87383/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[595,
    581,
    588,
    594,
    4,
    614,
    40],⟨areaIndex (1,5,9),true,(19947/100000)⟩⟩,
    .regular ⟨.polynomial 16,[1,
    631,
    31],⟨areaIndex (0,4,7),true,(205283/500000)⟩⟩,
    .regular ⟨.polynomial 22,[607,
    1,
    578],⟨areaIndex (1,5,8),true,(38547/100000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (1,5,8),true,(38547/100000)⟩,
    ⟨areaIndex (0,4,7),true,(205283/500000)⟩,
    ⟨areaIndex (1,5,9),true,(19947/100000)⟩,
    ⟨areaIndex (0,4,6),true,(87383/500000)⟩,
    ⟨areaIndex (3,5,7),true,(103633/500000)⟩,
    ⟨areaIndex (0,3,5),true,(206717/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(37631/250000)⟩,
    ⟨areaIndex (1,3,5),true,(191549/500000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[649,
    602,
    16,
    95,
    1,
    13,
    39],⟨areaIndex (4,6,7),true,(142801/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[616,
    0,
    612,
    16,
    66,
    598,
    80],⟨areaIndex (3,6,9),true,(2123/15625)⟩⟩,
    .regular ⟨.polynomial 16,[5,
    635,
    1],⟨areaIndex (0,4,7),true,(410567/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[624,
    612,
    1],⟨areaIndex (1,3,9),true,(20117/62500)⟩⟩,
    .regular ⟨.polynomial 8,[645,
    26,
    1,
    594,
    641],⟨areaIndex (4,5,7),true,(5819/62500)⟩⟩,
    .regular ⟨.polynomial 33,[2,
    29,
    17,
    638,
    634],⟨areaIndex (0,4,6),true,(174767/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[550,
    4,
    80,
    88,
    55],⟨areaIndex (2,3,6),true,(13249/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,4,5,false⟩,[636,
    125,
    634,
    37,
    648,
    2,
    597],⟨areaIndex (4,5,9),true,(93011/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (4,5,9),true,(93011/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(13249/125000)⟩,
    ⟨areaIndex (0,4,6),true,(174767/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(5819/62500)⟩,
    ⟨areaIndex (1,3,9),true,(20117/62500)⟩,
    ⟨areaIndex (0,4,7),true,(410567/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(2123/15625)⟩,
    ⟨areaIndex (4,6,7),true,(142801/1000000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[606,
    592,
    599,
    605,
    78,
    5,
    638],⟨areaIndex (0,7,9),true,(51157/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[607,
    593,
    600,
    606,
    13,
    4,
    29],⟨areaIndex (5,7,9),true,(176813/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[656,
    105,
    3],⟨areaIndex (0,2,3),true,(156967/500000)⟩⟩,
    .regular ⟨.polynomial 16,[5,
    644,
    10],⟨areaIndex (0,4,7),true,(51321/125000)⟩⟩,
    .regular ⟨.polynomial 27,[591,
    2,
    130],⟨areaIndex (5,7,8),true,(109243/250000)⟩⟩,
    .regular ⟨.polynomial 31,[31,
    92,
    4,
    610,
    65],⟨areaIndex (4,7,9),true,(8003/62500)⟩⟩,
    .regular ⟨.polynomial 32,[41,
    0,
    5,
    6,
    25],⟨areaIndex (0,4,9),true,(119649/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[11,
    7,
    17,
    612,
    66],⟨areaIndex (1,4,9),true,(80071/500000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (1,4,9),true,(80071/500000)⟩,
    ⟨areaIndex (0,4,9),true,(119649/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(8003/62500)⟩,
    ⟨areaIndex (5,7,8),true,(109243/250000)⟩,
    ⟨areaIndex (0,4,7),true,(51321/125000)⟩,
    ⟨areaIndex (0,2,3),true,(156967/500000)⟩,
    ⟨areaIndex (5,7,9),true,(176813/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(51157/125000)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.polynomial 25,[600,
    2,
    134],⟨areaIndex (4,7,8),true,(388207/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[561,
    0,
    588,
    16,
    36],⟨areaIndex (2,4,7),true,(129847/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[667,
    620,
    34,
    113,
    6,
    0,
    13],⟨areaIndex (4,6,7),true,(71401/500000)⟩⟩,
    .regular ⟨.polynomial 16,[13,
    652,
    0],⟨areaIndex (0,4,7),true,(410569/1000000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (0,4,7),true,(410569/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(71401/500000)⟩,
    ⟨areaIndex (2,4,7),true,(129847/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(388207/1000000)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def bounds : List Endpoint := state74

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage149Coordinates.final_holds S ht hg
  have hs := Context54.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed79 S ht hg hbox hs,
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
  exact h75

theorem bound245 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,7),true,(105639/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound248 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,7,8),true,(132701/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound743 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,8),true,(61489/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound813 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,2,6),true,(12877/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound846 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,8),true,(73637/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1175 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (7,8,9),true,(167159/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1244 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,6),true,(57471/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1271 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,7,9),true,(142911/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1277 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),false,(6577/12500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1297 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,7),true,(32719/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1331 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,7),true,(6837/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1333 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,5,6),true,(164579/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1351 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (6,7,9),false,(268123/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1373 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,5,8),true,(412017/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1394 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,5,6),true,(1163/12500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1398 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,9),true,(1911/12500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1402 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,9),true,(139857/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1407 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),true,(1059/3125)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1416 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,8),true,(336633/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1425 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,6),true,(176403/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1428 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,6),true,(125519/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1432 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,8),true,(28539/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1435 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,9),false,(467813/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1448 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,5),true,(76869/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1450 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,7),true,(406143/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1454 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,5),true,(191549/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1461 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,5),true,(206717/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1462 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,5,7),true,(103633/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1471 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,8),true,(38547/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1475 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,9),true,(2123/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1477 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,9),true,(20117/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1480 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,5,7),true,(5819/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1481 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,6),true,(174767/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1483 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,6),true,(13249/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1484 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,5,9),true,(93011/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1487 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,3),true,(156967/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1492 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,8),true,(109243/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1495 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,7,9),true,(8003/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1496 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,9),true,(119649/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1497 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,4,9),true,(80071/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1506 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,4,7),true,(129847/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1510 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,7),true,(410569/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage149Areas
