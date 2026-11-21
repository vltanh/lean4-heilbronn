module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage76Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage77Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 77 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage77Areas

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
local notation "facts" => Context27.facts

theorem previous76 (hg : AllHold (SFact.Holds W) Context27.given) :
    AllHold (SFact.Holds W) Context26.given := by
  have hn : Context26.given.all (Context27.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(449215619397/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (449215619397/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(96047998623/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (96047998623/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (34948624513/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),false,(215489/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound23 S ht (previous76 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(183737406581/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (183737406581/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(167361/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound28 S ht (previous76 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(323659/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound30 S ht (previous76 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(352301/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound38 S ht (previous76 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (2547412821/3906250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(166301/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound40 S ht (previous76 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(110793/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound41 S ht (previous76 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(80549/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound46 S ht (previous76 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(163217/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound48 S ht (previous76 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(67984781/100000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (67984781/100000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(326437/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound50 S ht (previous76 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(216737/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (216737/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),false,(182181/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound59 S ht (previous76 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(100317/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound60 S ht (previous76 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(51393/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound66 S ht (previous76 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(216737/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (216737/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),false,(214248504987/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,3) true false [((1),[2,3]),
    ((-1),[1,3])] (214248504987/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(698973/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (698973/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(62607/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound76 S ht (previous76 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(698973/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (698973/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(137659/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound84 S ht (previous76 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(327239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound88 S ht (previous76 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(308449/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound94 S ht (previous76 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(6218559153/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (6218559153/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(521687/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (521687/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(23584897877/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (23584897877/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(167127/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound110 S ht (previous76 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(1)⟩ : Endpoint).Holds (areaVars W) := by
  exact (S.domain.area_vars (areaIndex (1,5,8))).2

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(308267/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound114 S ht (previous76 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(91707/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound122 S ht (previous76 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),false,(201559686217/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,8) true false [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9])] (201559686217/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(45207/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound124 S ht (previous76 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(3682767397/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (3682767397/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(103623/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound148 S ht (previous76 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(58327/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound156 S ht (previous76 hg)

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(15483/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound162 S ht (previous76 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),false,(107337176733/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,8) true false [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9])] (107337176733/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(1637/12500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound168 S ht (previous76 hg)

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(4205593/10000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (4205593/10000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(23703/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound180 S ht (previous76 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(5833/10000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (5833/10000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),false,(17/32)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound189 S ht (previous76 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(126493/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound204 S ht (previous76 hg)

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),false,(61731/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound209 S ht (previous76 hg)

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(301749/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound212 S ht (previous76 hg)

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(733/3125)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound217 S ht (previous76 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(308519/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound221 S ht (previous76 hg)

theorem seed88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(68919/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound224 S ht (previous76 hg)

theorem seed89 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed90 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),false,(7619/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound229 S ht (previous76 hg)

theorem seed91 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(357633/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage76Areas.bound231 S ht (previous76 hg)

theorem seed92 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed93 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage77Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,8),false,(357633/500000)⟩,
    ⟨areaIndex (5,8,9),false,(7619/25000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,8),true,(68919/200000)⟩,
    ⟨areaIndex (5,6,8),false,(308519/500000)⟩,
    ⟨areaIndex (5,6,8),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(733/3125)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(301749/1000000)⟩,
    ⟨areaIndex (4,6,8),false,(61731/125000)⟩,
    ⟨areaIndex (4,5,9),true,(126493/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),false,(17/32)⟩,
    ⟨areaIndex (3,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(5833/10000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(23703/250000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(4205593/10000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,5),true,(1637/12500)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),false,(107337176733/250000000000)⟩,
    ⟨areaIndex (2,6,9),true,(15483/125000)⟩,
    ⟨areaIndex (2,5,9),true,(58327/500000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(103623/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(3682767397/10000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),true,(45207/250000)⟩,
    ⟨areaIndex (1,7,8),false,(201559686217/250000000000)⟩,
    ⟨areaIndex (1,7,8),true,(91707/250000)⟩,
    ⟨areaIndex (1,5,9),true,(308267/1000000)⟩,
    ⟨areaIndex (1,5,8),false,(1)⟩,
    ⟨areaIndex (1,5,7),true,(167127/500000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(23584897877/31250000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),false,(521687/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(279/1000)⟩,
    ⟨areaIndex (1,3,8),false,(6218559153/10000000000)⟩,
    ⟨areaIndex (1,3,8),true,(308449/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(327239/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(137659/1000000)⟩,
    ⟨areaIndex (1,2,8),false,(698973/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(62607/200000)⟩,
    ⟨areaIndex (1,2,4),false,(698973/1000000)⟩,
    ⟨areaIndex (1,2,3),false,(214248504987/500000000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),false,(216737/250000)⟩,
    ⟨areaIndex (0,7,8),true,(51393/125000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(100317/1000000)⟩,
    ⟨areaIndex (0,5,9),false,(182181/250000)⟩,
    ⟨areaIndex (0,5,8),false,(216737/250000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),true,(326437/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(67984781/100000000)⟩,
    ⟨areaIndex (0,4,8),true,(163217/500000)⟩,
    ⟨areaIndex (0,4,7),true,(80549/250000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(110793/250000)⟩,
    ⟨areaIndex (0,3,9),true,(166301/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩,
    ⟨areaIndex (0,3,8),true,(352301/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),true,(323659/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(167361/1000000)⟩,
    ⟨areaIndex (0,2,8),false,(183737406581/200000000000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),false,(215489/500000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩,
    ⟨areaIndex (0,2,4),false,(96047998623/125000000000)⟩,
    ⟨areaIndex (0,2,4),true,(279/1000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(449215619397/1000000000000)⟩,
    ⟨areaIndex (0,1,4),true,(279/1000)⟩,
    ⟨areaIndex (0,1,3),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,2,8) 9
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,2,8) 9
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .fan (2,4,8) 9
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .fan (2,5,8) 9
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .fan (2,6,8) 9
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨0,1,2,4,8⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨8,0,1,3,4⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨2,0,3,7,8⟩
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨3,0,2,7,8⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨9,0,2,4,8⟩
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨1,2,4,5,8⟩
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨4,1,2,5,8⟩
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨1,4,5,7,8⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def terms14 : SignedPoly := [((1),[(0,2,8),
    (0,3,8)]),
    ((-1023/1000),[(0,2,8)]),
    ((1023/1000),[(0,2,3)])]
def clause14 : Clause := [(terms14.index facts).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[(1,2,8),
    (1,3,8)]),
    ((-1023/1000),[(1,2,8)]),
    ((1023/1000),[(1,2,3)])]
def clause15 : Clause := [(terms15.index facts).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause17 : Clause := [(terms17.index facts).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((1),[(2,6,8),
    (3,6,8)]),
    ((1023/1000),[(2,6,8)]),
    ((1023/1000),[(2,3,6)])]
def clause18 : Clause := [(terms18.index facts).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 6) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation19 : Relation := .affine (0,2,8,9)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (0,3,4,6)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (0,4,6,7)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (0,4,6,8)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,7,8,9)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (1,2,5,6)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (1,2,8,9)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .affine (2,5,8,9)
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .affine (2,6,8,9)
def clause27 : Clause := [(relation27.index facts false).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel)

def relation28 : Relation := .affine (5,7,8,9)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .plucker ⟨9,0,2,3,4⟩
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .plucker ⟨6,0,2,5,8⟩
def clause30 : Clause := [(relation30.index facts false).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel)

def relation31 : Relation := .plucker ⟨0,3,4,6,8⟩
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .plucker ⟨0,4,6,7,8⟩
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .plucker ⟨3,1,2,7,8⟩
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .affine (0,2,4,6)
def clause36 : Clause := [(relation36.index facts true).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel)

def relation37 : Relation := .affine (0,4,6,9)
def clause37 : Clause := [(relation37.index facts true).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel)

def relation38 : Relation := .affine (1,5,6,9)
def clause38 : Clause := [(relation38.index facts true).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel)

def relation39 : Relation := .affine (1,7,8,9)
def clause39 : Clause := [(relation39.index facts true).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel)

def relation40 : Relation := .affine (2,4,8,9)
def clause40 : Clause := [(relation40.index facts false).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel)

def relation41 : Relation := .affine (4,7,8,9)
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .plucker ⟨0,1,2,3,4⟩
def clause42 : Clause := [(relation42.index facts false).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel)

def relation43 : Relation := .plucker ⟨0,2,4,6,8⟩
def clause43 : Clause := [(relation43.index facts true).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel)

def relation44 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause44 : Clause := [(relation44.index facts false).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel)

def relation45 : Relation := .plucker ⟨5,1,2,4,8⟩
def clause45 : Clause := [(relation45.index facts true).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel)

def relation46 : Relation := .plucker ⟨9,1,3,5,8⟩
def clause46 : Clause := [(relation46.index facts false).getD []]
theorem clause46_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause46 :=
  UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel)

def relation47 : Relation := .affine (0,3,8,9)
def clause47 : Clause := [(relation47.index facts true).getD []]
theorem clause47_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause47 :=
  UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel)

def relation48 : Relation := .affine (1,3,5,6)
def clause48 : Clause := [(relation48.index facts true).getD []]
theorem clause48_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause48 :=
  UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel)

def relation49 : Relation := .affine (1,3,8,9)
def clause49 : Clause := [(relation49.index facts true).getD []]
theorem clause49_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause49 :=
  UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel)

def relation50 : Relation := .affine (1,5,6,7)
def clause50 : Clause := [(relation50.index facts true).getD []]
theorem clause50_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause50 :=
  UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel)

def relation51 : Relation := .affine (3,6,8,9)
def clause51 : Clause := [(relation51.index facts false).getD []]
theorem clause51_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause51 :=
  UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel)

def relation52 : Relation := .plucker ⟨1,0,2,4,8⟩
def clause52 : Clause := [(relation52.index facts false).getD []]
theorem clause52_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause52 :=
  UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel)

def relation53 : Relation := .plucker ⟨8,0,1,3,6⟩
def clause53 : Clause := [(relation53.index facts true).getD []]
theorem clause53_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause53 :=
  UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel)

def relation54 : Relation := .plucker ⟨3,1,4,5,8⟩
def clause54 : Clause := [(relation54.index facts true).getD []]
theorem clause54_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause54 :=
  UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel)

def relation55 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause55 : Clause := [(relation55.index facts false).getD []]
theorem clause55_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause55 :=
  UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel)

def relation56 : Relation := .affine (1,5,6,8)
def clause56 : Clause := [(relation56.index facts true).getD []]
theorem clause56_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause56 :=
  UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel)

def relation57 : Relation := .plucker ⟨8,1,2,5,9⟩
def clause57 : Clause := [(relation57.index facts true).getD []]
theorem clause57_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause57 :=
  UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel)

def relation58 : Relation := .affine (3,5,8,9)
def clause58 : Clause := [(relation58.index facts false).getD []]
theorem clause58_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause58 :=
  UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel)

def relation59 : Relation := .plucker ⟨4,0,1,2,6⟩
def clause59 : Clause := [(relation59.index facts false).getD []]
theorem clause59_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause59 :=
  UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel)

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
    clause51,
    clause52,
    clause53,
    clause54,
    clause55,
    clause56,
    clause57,
    clause58,
    clause59]

def steps0 : List Step := [.regular ⟨.polynomial 0,[80,
    28,
    61],⟨areaIndex (0,2,8),true,(353361/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[56,
    29,
    41],⟨areaIndex (1,2,8),true,(323659/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[58,
    30,
    42],⟨areaIndex (1,2,9),false,(512973/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[36,
    13,
    31],⟨areaIndex (2,4,8),true,(289623/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[35,
    8,
    32],⟨areaIndex (2,5,8),true,(151327/500000)⟩⟩,
    .regular ⟨.polynomial 4,[35,
    6,
    33],⟨areaIndex (2,6,8),true,(38733/125000)⟩⟩,
    .regular ⟨.polynomial 5,[99,
    77,
    97,
    5,
    92],⟨areaIndex (0,1,8),true,(83907/500000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    33,
    78,
    60,
    83],⟨areaIndex (1,4,8),true,(14137/62500)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,4,8),true,(14137/62500)⟩,
    ⟨areaIndex (0,1,8),true,(83907/500000)⟩,
    ⟨areaIndex (2,6,8),true,(38733/125000)⟩,
    ⟨areaIndex (2,5,8),true,(151327/500000)⟩,
    ⟨areaIndex (2,4,8),true,(289623/1000000)⟩,
    ⟨areaIndex (1,2,9),false,(512973/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(323659/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(353361/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 7,[90,
    46,
    7,
    47,
    37],⟨areaIndex (0,2,3),true,(24171/250000)⟩⟩,
    .regular ⟨.polynomial 8,[0,
    26,
    86,
    48,
    46],⟨areaIndex (0,3,7),true,(113381/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[79,
    38,
    71,
    43,
    19],⟨areaIndex (0,2,9),true,(170513/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[69,
    3,
    9,
    62,
    56],⟨areaIndex (1,2,4),true,(80553/500000)⟩⟩,
    .regular ⟨.polynomial 11,[0,
    26,
    63,
    8,
    60],⟨areaIndex (2,4,5),true,(63459/500000)⟩⟩,
    .regular ⟨.polynomial 12,[64,
    56,
    5,
    59,
    58],⟨areaIndex (1,4,7),true,(3559/20000)⟩⟩,
    .regular ⟨.polynomial 13,[65,
    25,
    0,
    28,
    62],⟨areaIndex (4,5,7),true,(33369/250000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [14,
    91] ⟨areaIndex (0,2,3),true,(128101/1000000)⟩]
def state1 : List Endpoint := [⟨areaIndex (0,2,3),true,(128101/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(33369/250000)⟩,
    ⟨areaIndex (1,4,7),true,(3559/20000)⟩,
    ⟨areaIndex (2,4,5),true,(63459/500000)⟩,
    ⟨areaIndex (1,2,4),true,(80553/500000)⟩,
    ⟨areaIndex (0,2,9),true,(170513/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(113381/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(24171/250000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [14,
    68] ⟨areaIndex (1,2,3),true,(63457/500000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [13,
    42] ⟨areaIndex (2,3,4),true,(170557/1000000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [13,
    38] ⟨areaIndex (2,3,5),true,(26017/200000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [13,
    37] ⟨areaIndex (2,3,6),true,(148949/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[105,
    52,
    88,
    104,
    99,
    2,
    47],⟨areaIndex (3,4,6),true,(161867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[106,
    53,
    89,
    105,
    93,
    55,
    6],⟨areaIndex (4,6,7),true,(1611/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[107,
    54,
    90,
    106,
    93,
    18,
    36],⟨areaIndex (4,6,8),true,(7511/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[104,
    51,
    84,
    12,
    13,
    62,
    40],⟨areaIndex (3,7,9),true,(95063/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (3,7,9),true,(95063/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(7511/50000)⟩,
    ⟨areaIndex (4,6,7),true,(1611/12500)⟩,
    ⟨areaIndex (3,4,6),true,(161867/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(148949/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(26017/200000)⟩,
    ⟨areaIndex (2,3,4),true,(170557/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(63457/500000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,3,8),9,1,2,false⟩,[100,
    40,
    85,
    99,
    117,
    7,
    22],⟨areaIndex (1,2,9),true,(9791/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[92,
    32,
    89,
    93,
    118,
    83,
    23],⟨areaIndex (1,2,6),true,(141347/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,0,7,true⟩,[82,
    54,
    66,
    1,
    114,
    108,
    88],⟨areaIndex (0,7,9),false,(305751/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,1,7,true⟩,[83,
    55,
    67,
    2,
    84,
    69],⟨areaIndex (1,7,9),false,(579321/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[53,
    38,
    44,
    52,
    120,
    119,
    21],⟨areaIndex (0,1,9),true,(75337/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[54,
    39,
    45,
    53,
    13,
    116,
    28],⟨areaIndex (0,2,9),true,(105641/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[55,
    40,
    46,
    54,
    20,
    102,
    93],⟨areaIndex (0,7,9),true,(112701/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[56,
    41,
    47,
    55,
    12,
    18,
    26],⟨areaIndex (2,5,9),true,(166479/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,5,9),true,(166479/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(112701/500000)⟩,
    ⟨areaIndex (0,2,9),true,(105641/500000)⟩,
    ⟨areaIndex (0,1,9),true,(75337/500000)⟩,
    ⟨areaIndex (1,7,9),false,(579321/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(305751/500000)⟩,
    ⟨areaIndex (1,2,6),true,(141347/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(9791/62500)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[57,
    42,
    48,
    56,
    12,
    67,
    26],⟨areaIndex (2,6,9),true,(9583/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[58,
    43,
    49,
    57,
    55,
    18,
    38],⟨areaIndex (5,7,9),true,(158597/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[54,
    38,
    50,
    53,
    17,
    92,
    32],⟨areaIndex (1,2,9),true,(187957/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[96,
    5,
    63],⟨areaIndex (0,2,8),true,(198641/500000)⟩⟩,
    .regular ⟨.polynomial 20,[109,
    114,
    15],⟨areaIndex (0,3,4),true,(347867/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[110,
    102,
    15],⟨areaIndex (0,4,7),true,(322197/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[111,
    102,
    15],⟨areaIndex (0,4,8),true,(16811/50000)⟩⟩,
    .regular ⟨.polynomial 23,[100,
    8,
    39],⟨areaIndex (0,7,8),true,(205701/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,7,8),true,(205701/500000)⟩,
    ⟨areaIndex (0,4,8),true,(16811/50000)⟩,
    ⟨areaIndex (0,4,7),true,(322197/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(347867/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(198641/500000)⟩,
    ⟨areaIndex (1,2,9),true,(187957/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(158597/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(9583/62500)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 24,[87,
    14,
    72],⟨areaIndex (1,2,5),true,(327347/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[81,
    6,
    69],⟨areaIndex (1,2,8),true,(373957/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[70,
    10,
    46],⟨areaIndex (2,5,8),true,(352479/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[71,
    10,
    44],⟨areaIndex (2,6,8),true,(5302/15625)⟩⟩,
    .regular ⟨.polynomial 28,[48,
    10,
    44],⟨areaIndex (5,7,8),true,(344597/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[138,
    6,
    136,
    9,
    131],⟨areaIndex (0,1,8),true,(92473/500000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    72,
    7,
    99,
    122],⟨areaIndex (1,4,8),true,(4763/20000)⟩⟩,
    .regular ⟨.polynomial 29,[17,
    71,
    116,
    83,
    121],⟨areaIndex (2,4,9),true,(2821/25000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,4,9),true,(2821/25000)⟩,
    ⟨areaIndex (1,4,8),true,(4763/20000)⟩,
    ⟨areaIndex (0,1,8),true,(92473/500000)⟩,
    ⟨areaIndex (5,7,8),true,(344597/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(5302/15625)⟩,
    ⟨areaIndex (2,5,8),true,(352479/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(373957/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(327347/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 8,[32,
    65,
    125,
    87,
    85],⟨areaIndex (0,3,7),true,(60657/500000)⟩⟩,
    .regular ⟨.polynomial 30,[117,
    5,
    113,
    81,
    132],⟨areaIndex (5,6,8),true,(93291/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[13,
    114,
    127,
    123,
    120],⟨areaIndex (0,3,6),true,(95779/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[120,
    27,
    20,
    75,
    125],⟨areaIndex (4,7,9),true,(117323/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[125,
    12,
    14,
    116,
    122],⟨areaIndex (0,6,7),true,(1568/15625)⟩⟩,
    .regular ⟨.polynomial 34,[36,
    70,
    106,
    92,
    90],⟨areaIndex (1,3,7),true,(109941/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[13,
    7,
    12,
    105,
    99],⟨areaIndex (1,2,4),true,(182291/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[0,
    69,
    106,
    51,
    103],⟨areaIndex (2,4,5),true,(129529/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,4,5),true,(129529/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(182291/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(109941/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(1568/15625)⟩,
    ⟨areaIndex (4,7,9),true,(117323/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(95779/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(93291/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(60657/500000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 12,[107,
    99,
    9,
    102,
    101],⟨areaIndex (1,4,7),true,(181947/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[108,
    68,
    0,
    71,
    105],⟨areaIndex (4,5,7),true,(133969/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[39,
    75,
    97,
    79,
    95],⟨areaIndex (3,5,7),true,(20661/200000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [23,
    135] ⟨areaIndex (0,2,3),true,(18003/125000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [18,
    112] ⟨areaIndex (1,2,3),true,(146637/1000000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [18,
    81] ⟨areaIndex (2,3,5),true,(303/2000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [18,
    80] ⟨areaIndex (2,3,6),true,(20389/125000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[153,
    112,
    136,
    152,
    150,
    8],⟨areaIndex (2,4,6),true,(95499/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,4,6),true,(95499/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(20389/125000)⟩,
    ⟨areaIndex (2,3,5),true,(303/2000)⟩,
    ⟨areaIndex (1,2,3),true,(146637/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(18003/125000)⟩,
    ⟨areaIndex (3,5,7),true,(20661/200000)⟩,
    ⟨areaIndex (4,5,7),true,(133969/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(181947/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[149,
    96,
    132,
    148,
    27,
    46,
    91],⟨areaIndex (3,4,6),true,(5159/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[150,
    97,
    133,
    149,
    27,
    99,
    7],⟨areaIndex (4,6,7),true,(64473/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[151,
    98,
    134,
    150,
    27,
    62,
    80],⟨areaIndex (4,6,8),true,(75761/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[152,
    99,
    135,
    151,
    136,
    19,
    80],⟨areaIndex (4,6,9),true,(35769/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[149,
    96,
    129,
    38,
    19,
    107,
    85],⟨areaIndex (3,7,9),true,(47933/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[136,
    19,
    133,
    137,
    162,
    28,
    27],⟨areaIndex (1,2,6),true,(74139/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[137,
    20,
    134,
    138,
    41,
    114,
    110],⟨areaIndex (1,6,9),true,(61149/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[113,
    71,
    111,
    112,
    160,
    18,
    135],⟨areaIndex (0,6,9),true,(11731/125000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,6,9),true,(11731/125000)⟩,
    ⟨areaIndex (1,6,9),true,(61149/500000)⟩,
    ⟨areaIndex (1,2,6),true,(74139/500000)⟩,
    ⟨areaIndex (3,7,9),true,(47933/500000)⟩,
    ⟨areaIndex (4,6,9),true,(35769/250000)⟩,
    ⟨areaIndex (4,6,8),true,(75761/500000)⟩,
    ⟨areaIndex (4,6,7),true,(64473/500000)⟩,
    ⟨areaIndex (3,4,6),true,(5159/31250)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[97,
    82,
    88,
    96,
    164,
    163,
    26],⟨areaIndex (0,1,9),true,(154463/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[98,
    83,
    89,
    97,
    13,
    160,
    37],⟨areaIndex (0,2,9),true,(1839/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[99,
    84,
    90,
    98,
    25,
    36,
    34],⟨areaIndex (0,7,9),true,(57471/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[100,
    85,
    91,
    99,
    13,
    19,
    32],⟨areaIndex (2,5,9),true,(183689/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[101,
    86,
    92,
    100,
    13,
    12,
    32],⟨areaIndex (2,6,9),true,(164369/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[102,
    87,
    93,
    101,
    100,
    92,
    27],⟨areaIndex (5,6,9),true,(11633/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[103,
    88,
    94,
    102,
    19,
    20,
    33],⟨areaIndex (5,7,9),true,(163443/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[99,
    83,
    95,
    98,
    18,
    38,
    37],⟨areaIndex (1,2,9),true,(52923/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,2,9),true,(52923/250000)⟩,
    ⟨areaIndex (5,7,9),true,(163443/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(11633/125000)⟩,
    ⟨areaIndex (2,6,9),true,(164369/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(183689/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(57471/250000)⟩,
    ⟨areaIndex (0,2,9),true,(1839/8000)⟩,
    ⟨areaIndex (0,1,9),true,(154463/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[100,
    84,
    96,
    99,
    26,
    126,
    123],⟨areaIndex (1,7,9),true,(93331/500000)⟩⟩,
    .regular ⟨.polynomial 36,[154,
    165,
    17],⟨areaIndex (0,2,4),true,(281499/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[143,
    8,
    110],⟨areaIndex (0,2,8),true,(3327/8000)⟩⟩,
    .regular ⟨.polynomial 20,[156,
    32,
    18],⟨areaIndex (0,3,4),true,(353867/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[157,
    31,
    18],⟨areaIndex (0,4,7),true,(161149/500000)⟩⟩,
    .regular ⟨.polynomial 22,[158,
    149,
    18],⟨areaIndex (0,4,8),true,(168761/500000)⟩⟩,
    .regular ⟨.polynomial 37,[159,
    14,
    18],⟨areaIndex (0,4,9),true,(82481/250000)⟩⟩,
    .regular ⟨.polynomial 23,[148,
    12,
    87],⟨areaIndex (0,7,8),true,(103971/250000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,7,8),true,(103971/250000)⟩,
    ⟨areaIndex (0,4,9),true,(82481/250000)⟩,
    ⟨areaIndex (0,4,8),true,(168761/500000)⟩,
    ⟨areaIndex (0,4,7),true,(161149/500000)⟩,
    ⟨areaIndex (0,3,4),true,(353867/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(3327/8000)⟩,
    ⟨areaIndex (0,2,4),true,(281499/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(93331/500000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 24,[135,
    18,
    120],⟨areaIndex (1,2,5),true,(167139/500000)⟩⟩,
    .regular ⟨.polynomial 25,[129,
    9,
    117],⟨areaIndex (1,2,8),true,(99423/250000)⟩⟩,
    .regular ⟨.polynomial 38,[137,
    19,
    12],⟨areaIndex (1,5,9),true,(154181/500000)⟩⟩,
    .regular ⟨.polynomial 39,[131,
    10,
    91],⟨areaIndex (1,7,8),true,(186331/500000)⟩⟩,
    .regular ⟨.polynomial 40,[120,
    44,
    102],⟨areaIndex (2,4,8),true,(7471/25000)⟩⟩,
    .regular ⟨.polynomial 26,[121,
    17,
    97],⟨areaIndex (2,5,8),true,(369689/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[122,
    17,
    95],⟨areaIndex (2,6,8),true,(350369/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[105,
    43,
    95],⟨areaIndex (4,7,8),true,(303323/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,7,8),true,(303323/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(350369/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(369689/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(7471/25000)⟩,
    ⟨areaIndex (1,7,8),true,(186331/500000)⟩,
    ⟨areaIndex (1,5,9),true,(154181/500000)⟩,
    ⟨areaIndex (1,2,8),true,(99423/250000)⟩,
    ⟨areaIndex (1,2,5),true,(167139/500000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 28,[100,
    17,
    96],⟨areaIndex (5,7,8),true,(349443/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[190,
    13,
    188,
    37,
    183],⟨areaIndex (0,1,3),true,(23781/250000)⟩⟩,
    .regular ⟨.polynomial 5,[191,
    12,
    189,
    15,
    184],⟨areaIndex (0,1,8),true,(38371/200000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    125,
    13,
    152,
    175],⟨areaIndex (1,4,8),true,(241721/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[26,
    124,
    13,
    136,
    174],⟨areaIndex (2,4,9),true,(58737/500000)⟩⟩,
    .regular ⟨.polynomial 8,[41,
    118,
    178,
    140,
    138],⟨areaIndex (0,3,7),true,(25067/200000)⟩⟩,
    .regular ⟨.polynomial 43,[20,
    166,
    19,
    175,
    172],⟨areaIndex (0,2,6),true,(95397/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[171,
    8,
    167,
    135,
    186],⟨areaIndex (5,6,8),true,(95673/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (5,6,8),true,(95673/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(95397/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(25067/200000)⟩,
    ⟨areaIndex (2,4,9),true,(58737/500000)⟩,
    ⟨areaIndex (1,4,8),true,(241721/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(38371/200000)⟩,
    ⟨areaIndex (0,1,3),true,(23781/250000)⟩,
    ⟨areaIndex (5,7,8),true,(349443/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 31,[20,
    168,
    181,
    177,
    174],⟨areaIndex (0,3,6),true,(483/5000)⟩⟩,
    .regular ⟨.polynomial 32,[18,
    36,
    30,
    129,
    179],⟨areaIndex (4,7,9),true,(119609/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[19,
    122,
    167,
    130,
    115],⟨areaIndex (0,3,9),true,(167683/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[180,
    19,
    22,
    171,
    177],⟨areaIndex (0,6,7),true,(100979/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[47,
    125,
    161,
    147,
    145],⟨areaIndex (1,3,7),true,(114921/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[20,
    9,
    19,
    160,
    154],⟨areaIndex (1,2,4),true,(95879/500000)⟩⟩,
    .regular ⟨.polynomial 45,[21,
    124,
    161,
    16,
    155],⟨areaIndex (2,4,5),true,(134231/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[20,
    127,
    151,
    130,
    114],⟨areaIndex (1,3,9),true,(61239/500000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,3,9),true,(61239/500000)⟩,
    ⟨areaIndex (2,4,5),true,(134231/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(95879/500000)⟩,
    ⟨areaIndex (1,3,7),true,(114921/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(100979/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(167683/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(119609/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(483/5000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 12,[163,
    20,
    12,
    158,
    157],⟨areaIndex (1,4,7),true,(2887/15625)⟩⟩,
    .regular ⟨.polynomial 13,[164,
    17,
    0,
    127,
    161],⟨areaIndex (4,5,7),true,(134899/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[52,
    131,
    153,
    135,
    151],⟨areaIndex (3,5,7),true,(108713/1000000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [32,
    191] ⟨areaIndex (0,2,3),true,(37691/250000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [26,
    168] ⟨areaIndex (1,2,3),true,(31189/200000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [24,
    142] ⟨areaIndex (2,3,4),true,(35197/200000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [24,
    138] ⟨areaIndex (2,3,5),true,(158897/1000000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [24,
    137] ⟨areaIndex (2,3,6),true,(8421/50000)⟩]
def state14 : List Endpoint := [⟨areaIndex (2,3,6),true,(8421/50000)⟩,
    ⟨areaIndex (2,3,5),true,(158897/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(35197/200000)⟩,
    ⟨areaIndex (1,2,3),true,(31189/200000)⟩,
    ⟨areaIndex (0,2,3),true,(37691/250000)⟩,
    ⟨areaIndex (3,5,7),true,(108713/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(134899/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(2887/15625)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[210,
    169,
    193,
    209,
    38,
    10],⟨areaIndex (2,4,6),true,(97977/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[211,
    170,
    194,
    210,
    14,
    9,
    145],⟨areaIndex (3,6,9),true,(28641/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[207,
    154,
    190,
    19,
    38,
    4,
    149],⟨areaIndex (3,4,6),true,(166609/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[208,
    155,
    191,
    20,
    38,
    157,
    9],⟨areaIndex (4,6,7),true,(129227/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[209,
    156,
    192,
    21,
    38,
    31,
    138],⟨areaIndex (4,6,8),true,(152921/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[210,
    157,
    193,
    22,
    38,
    24,
    138],⟨areaIndex (4,6,9),true,(146971/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[207,
    154,
    187,
    52,
    24,
    165,
    143],⟨areaIndex (3,7,9),true,(96273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[194,
    23,
    191,
    195,
    220,
    38,
    37],⟨areaIndex (1,2,6),true,(151567/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,2,6),true,(151567/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(96273/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(146971/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(152921/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(129227/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(166609/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(28641/250000)⟩,
    ⟨areaIndex (2,4,6),true,(97977/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[195,
    24,
    192,
    196,
    30,
    182,
    181],⟨areaIndex (1,3,6),true,(142907/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[196,
    25,
    193,
    197,
    217,
    175,
    37],⟨areaIndex (1,6,7),true,(1861/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[197,
    26,
    194,
    198,
    57,
    39,
    170],⟨areaIndex (1,6,9),true,(24577/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[183,
    147,
    171,
    19,
    33,
    207],⟨areaIndex (0,3,9),false,(88571/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[174,
    132,
    172,
    51,
    221,
    24,
    196],⟨areaIndex (0,6,9),true,(587/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[158,
    143,
    149,
    157,
    35,
    224,
    34],⟨areaIndex (0,1,9),true,(6287/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[159,
    144,
    150,
    158,
    18,
    52,
    51],⟨areaIndex (0,2,9),true,(238299/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[160,
    145,
    151,
    159,
    33,
    50,
    47],⟨areaIndex (0,7,9),true,(11657/50000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,7,9),true,(11657/50000)⟩,
    ⟨areaIndex (0,2,9),true,(238299/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(6287/40000)⟩,
    ⟨areaIndex (0,6,9),true,(587/6250)⟩,
    ⟨areaIndex (0,3,9),false,(88571/200000)⟩,
    ⟨areaIndex (1,6,9),true,(24577/200000)⟩,
    ⟨areaIndex (1,6,7),true,(1861/12500)⟩,
    ⟨areaIndex (1,3,6),true,(142907/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[161,
    146,
    152,
    160,
    17,
    25,
    42],⟨areaIndex (2,5,9),true,(191753/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[162,
    147,
    153,
    161,
    17,
    16,
    42],⟨areaIndex (2,6,9),true,(84683/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[163,
    148,
    154,
    162,
    161,
    153,
    34],⟨areaIndex (5,6,9),true,(93591/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[164,
    149,
    155,
    163,
    24,
    25,
    42],⟨areaIndex (5,7,9),true,(167737/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[160,
    144,
    156,
    159,
    23,
    51,
    50],⟨areaIndex (1,2,9),true,(222921/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[161,
    145,
    157,
    160,
    32,
    187,
    49],⟨areaIndex (1,7,9),true,(23873/125000)⟩⟩,
    .regular ⟨.polynomial 36,[215,
    39,
    21],⟨areaIndex (0,2,4),true,(143187/500000)⟩⟩,
    .regular ⟨.polynomial 19,[204,
    8,
    171],⟨areaIndex (0,2,8),true,(424299/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,2,8),true,(424299/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(143187/500000)⟩,
    ⟨areaIndex (1,7,9),true,(23873/125000)⟩,
    ⟨areaIndex (1,2,9),true,(222921/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(167737/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(93591/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(84683/500000)⟩,
    ⟨areaIndex (2,5,9),true,(191753/1000000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 20,[217,
    39,
    21],⟨areaIndex (0,3,4),true,(356209/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[206,
    38,
    161],⟨areaIndex (0,3,8),true,(353683/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[219,
    38,
    22],⟨areaIndex (0,4,7),true,(161603/500000)⟩⟩,
    .regular ⟨.polynomial 22,[220,
    211,
    22],⟨areaIndex (0,4,8),true,(338921/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[221,
    15,
    22],⟨areaIndex (0,4,9),true,(333891/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[210,
    13,
    149],⟨areaIndex (0,7,8),true,(20957/50000)⟩⟩,
    .regular ⟨.polynomial 24,[197,
    22,
    182],⟨areaIndex (1,2,5),true,(337567/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[191,
    10,
    179],⟨areaIndex (1,2,8),true,(408921/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,2,8),true,(408921/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(337567/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(20957/50000)⟩,
    ⟨areaIndex (0,4,9),true,(333891/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(338921/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(161603/500000)⟩,
    ⟨areaIndex (0,3,8),true,(353683/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(356209/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 48,[199,
    23,
    175],⟨areaIndex (1,3,5),true,(328907/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[193,
    41,
    169],⟨areaIndex (1,3,8),true,(154239/500000)⟩⟩,
    .regular ⟨.polynomial 50,[201,
    24,
    162],⟨areaIndex (1,5,7),true,(2093/6250)⟩⟩,
    .regular ⟨.polynomial 38,[202,
    24,
    16],⟨areaIndex (1,5,9),true,(77369/250000)⟩⟩,
    .regular ⟨.polynomial 39,[196,
    14,
    156],⟨areaIndex (1,7,8),true,(47123/125000)⟩⟩,
    .regular ⟨.polynomial 40,[185,
    56,
    167],⟨areaIndex (2,4,8),true,(151737/500000)⟩⟩,
    .regular ⟨.polynomial 26,[186,
    21,
    162],⟨areaIndex (2,5,8),true,(377753/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[187,
    21,
    160],⟨areaIndex (2,6,8),true,(177683/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (2,6,8),true,(177683/500000)⟩,
    ⟨areaIndex (2,5,8),true,(377753/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(151737/500000)⟩,
    ⟨areaIndex (1,7,8),true,(47123/125000)⟩,
    ⟨areaIndex (1,5,9),true,(77369/250000)⟩,
    ⟨areaIndex (1,5,7),true,(2093/6250)⟩,
    ⟨areaIndex (1,3,8),true,(154239/500000)⟩,
    ⟨areaIndex (1,3,5),true,(328907/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 51,[176,
    38,
    161],⟨areaIndex (3,6,8),true,(75141/250000)⟩⟩,
    .regular ⟨.polynomial 41,[171,
    55,
    161],⟨areaIndex (4,7,8),true,(305609/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[166,
    22,
    162],⟨areaIndex (5,7,8),true,(353737/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[256,
    18,
    254,
    47,
    249],⟨areaIndex (0,1,3),true,(19571/200000)⟩⟩,
    .regular ⟨.polynomial 52,[257,
    64,
    255,
    12,
    223],⟨areaIndex (0,1,8),true,(39077/200000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    191,
    17,
    11,
    241],⟨areaIndex (1,4,8),true,(60977/250000)⟩⟩,
    .regular ⟨.polynomial 53,[1,
    5,
    230,
    12,
    242],⟨areaIndex (1,6,8),true,(67021/500000)⟩⟩,
    .regular ⟨.polynomial 29,[32,
    191,
    18,
    203,
    35],⟨areaIndex (2,4,9),true,(751/6250)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,4,9),true,(751/6250)⟩,
    ⟨areaIndex (1,6,8),true,(67021/500000)⟩,
    ⟨areaIndex (1,4,8),true,(60977/250000)⟩,
    ⟨areaIndex (0,1,8),true,(39077/200000)⟩,
    ⟨areaIndex (0,1,3),true,(19571/200000)⟩,
    ⟨areaIndex (5,7,8),true,(353737/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(305609/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(75141/250000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 8,[52,
    185,
    22,
    207,
    205],⟨areaIndex (0,3,7),true,(63693/500000)⟩⟩,
    .regular ⟨.polynomial 43,[26,
    233,
    25,
    242,
    239],⟨areaIndex (0,2,6),true,(1519/15625)⟩⟩,
    .regular ⟨.polynomial 30,[238,
    10,
    234,
    202,
    253],⟨areaIndex (5,6,8),true,(6047/62500)⟩⟩,
    .regular ⟨.polynomial 31,[26,
    235,
    25,
    244,
    241],⟨areaIndex (0,3,6),true,(97109/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[23,
    45,
    36,
    196,
    40],⟨areaIndex (4,7,9),true,(15193/125000)⟩⟩,
    .regular ⟨.polynomial 44,[24,
    189,
    234,
    197,
    182],⟨areaIndex (0,3,9),true,(21157/125000)⟩⟩,
    .regular ⟨.polynomial 33,[247,
    24,
    27,
    238,
    244],⟨areaIndex (0,6,7),true,(101549/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[58,
    192,
    21,
    214,
    212],⟨areaIndex (1,3,7),true,(117279/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (1,3,7),true,(117279/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(101549/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(21157/125000)⟩,
    ⟨areaIndex (4,7,9),true,(15193/125000)⟩,
    ⟨areaIndex (0,3,6),true,(97109/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(6047/62500)⟩,
    ⟨areaIndex (0,2,6),true,(1519/15625)⟩,
    ⟨areaIndex (0,3,7),true,(63693/500000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 10,[25,
    10,
    24,
    227,
    221],⟨areaIndex (1,2,4),true,(24553/125000)⟩⟩,
    .regular ⟨.polynomial 45,[26,
    191,
    228,
    18,
    222],⟨areaIndex (2,4,5),true,(68393/500000)⟩⟩,
    .regular ⟨.polynomial 54,[25,
    204,
    24,
    205,
    198],⟨areaIndex (1,3,4),true,(113289/500000)⟩⟩,
    .regular ⟨.polynomial 55,[0,
    193,
    230,
    205,
    227],⟨areaIndex (3,4,5),true,(131059/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[24,
    196,
    220,
    199,
    183],⟨areaIndex (1,3,9),true,(61409/500000)⟩⟩,
    .regular ⟨.polynomial 12,[232,
    24,
    15,
    26,
    226],⟨areaIndex (1,4,7),true,(93429/500000)⟩⟩,
    .regular ⟨.polynomial 13,[233,
    20,
    0,
    196,
    230],⟨areaIndex (4,5,7),true,(136001/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[64,
    200,
    222,
    204,
    220],⟨areaIndex (3,5,7),true,(110581/1000000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,5,7),true,(110581/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(136001/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(93429/500000)⟩,
    ⟨areaIndex (1,3,9),true,(61409/500000)⟩,
    ⟨areaIndex (3,4,5),true,(131059/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(113289/500000)⟩,
    ⟨areaIndex (2,4,5),true,(68393/500000)⟩,
    ⟨areaIndex (1,2,4),true,(24553/125000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [40,
    260] ⟨areaIndex (0,2,3),true,(76909/500000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [33,
    237] ⟨areaIndex (1,2,3),true,(40087/250000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    211] ⟨areaIndex (2,3,4),true,(89357/500000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    207] ⟨areaIndex (2,3,5),true,(162363/1000000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [28,
    206] ⟨areaIndex (2,3,6),true,(85411/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[279,
    238,
    262,
    278,
    46,
    12],⟨areaIndex (2,4,6),true,(6247/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[280,
    239,
    263,
    279,
    16,
    9,
    214],⟨areaIndex (3,6,9),true,(1437/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[276,
    223,
    259,
    21,
    46,
    4,
    11],⟨areaIndex (3,4,6),true,(41839/250000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,4,6),true,(41839/250000)⟩,
    ⟨areaIndex (3,6,9),true,(1437/12500)⟩,
    ⟨areaIndex (2,4,6),true,(6247/62500)⟩,
    ⟨areaIndex (2,3,6),true,(85411/500000)⟩,
    ⟨areaIndex (2,3,5),true,(162363/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(89357/500000)⟩,
    ⟨areaIndex (1,2,3),true,(40087/250000)⟩,
    ⟨areaIndex (0,2,3),true,(76909/500000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[277,
    224,
    260,
    22,
    45,
    226,
    9],⟨areaIndex (4,6,7),true,(12961/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[278,
    225,
    261,
    23,
    45,
    35,
    207],⟨areaIndex (4,6,8),true,(38431/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[279,
    226,
    262,
    24,
    45,
    26,
    207],⟨areaIndex (4,6,9),true,(74739/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[276,
    223,
    256,
    60,
    26,
    234,
    212],⟨areaIndex (3,7,9),true,(603/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[263,
    25,
    260,
    264,
    289,
    45,
    44],⟨areaIndex (1,2,6),true,(49/320)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[264,
    26,
    261,
    265,
    33,
    44,
    43],⟨areaIndex (1,3,6),true,(72617/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[265,
    27,
    262,
    266,
    286,
    43,
    41],⟨areaIndex (1,6,7),true,(14941/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[266,
    28,
    263,
    267,
    65,
    43,
    239],⟨areaIndex (1,6,9),true,(123383/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (1,6,9),true,(123383/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(14941/100000)⟩,
    ⟨areaIndex (1,3,6),true,(72617/500000)⟩,
    ⟨areaIndex (1,2,6),true,(49/320)⟩,
    ⟨areaIndex (3,7,9),true,(603/6250)⟩,
    ⟨areaIndex (4,6,9),true,(74739/500000)⟩,
    ⟨areaIndex (4,6,8),true,(38431/250000)⟩,
    ⟨areaIndex (4,6,7),true,(12961/100000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[252,
    216,
    240,
    19,
    36,
    276],⟨areaIndex (0,3,9),false,(221223/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[253,
    217,
    241,
    20,
    252,
    21,
    215],⟨areaIndex (4,5,9),true,(31627/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[244,
    202,
    242,
    60,
    291,
    27,
    266],⟨areaIndex (0,6,9),true,(46993/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[228,
    213,
    219,
    227,
    39,
    294,
    38],⟨areaIndex (0,1,9),true,(159479/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[229,
    214,
    220,
    228,
    19,
    61,
    60],⟨areaIndex (0,2,9),true,(242943/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[230,
    215,
    221,
    229,
    36,
    58,
    55],⟨areaIndex (0,7,9),true,(47041/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[231,
    216,
    222,
    230,
    18,
    28,
    47],⟨areaIndex (2,5,9),true,(195727/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[232,
    217,
    223,
    231,
    18,
    17,
    47],⟨areaIndex (2,6,9),true,(21513/125000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,6,9),true,(21513/125000)⟩,
    ⟨areaIndex (2,5,9),true,(195727/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(47041/200000)⟩,
    ⟨areaIndex (0,2,9),true,(242943/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(159479/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(46993/500000)⟩,
    ⟨areaIndex (4,5,9),true,(31627/250000)⟩,
    ⟨areaIndex (0,3,9),false,(221223/500000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[233,
    218,
    224,
    232,
    231,
    223,
    37],⟨areaIndex (5,6,9),true,(93829/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[234,
    219,
    225,
    233,
    25,
    26,
    46],⟨areaIndex (5,7,9),true,(42493/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[230,
    214,
    226,
    229,
    24,
    59,
    58],⟨areaIndex (1,2,9),true,(45647/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[231,
    215,
    227,
    230,
    35,
    56,
    54],⟨areaIndex (1,7,9),true,(193379/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[285,
    42,
    22],⟨areaIndex (0,2,4),true,(36271/125000)⟩⟩,
    .regular ⟨.polynomial 19,[274,
    8,
    241],⟨areaIndex (0,2,8),true,(428943/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[287,
    42,
    22],⟨areaIndex (0,3,4),true,(71493/200000)⟩⟩,
    .regular ⟨.polynomial 47,[276,
    41,
    231],⟨areaIndex (0,3,8),true,(44407/125000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,3,8),true,(44407/125000)⟩,
    ⟨areaIndex (0,3,4),true,(71493/200000)⟩,
    ⟨areaIndex (0,2,8),true,(428943/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(36271/125000)⟩,
    ⟨areaIndex (1,7,9),true,(193379/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(45647/200000)⟩,
    ⟨areaIndex (5,7,9),true,(42493/250000)⟩,
    ⟨areaIndex (5,6,9),true,(93829/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 21,[289,
    41,
    23],⟨areaIndex (0,4,7),true,(324159/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[290,
    281,
    23],⟨areaIndex (0,4,8),true,(84931/250000)⟩⟩,
    .regular ⟨.polynomial 37,[291,
    15,
    23],⟨areaIndex (0,4,9),true,(21029/62500)⟩⟩,
    .regular ⟨.polynomial 23,[280,
    13,
    219],⟨areaIndex (0,7,8),true,(84241/200000)⟩⟩,
    .regular ⟨.polynomial 24,[267,
    23,
    252],⟨areaIndex (1,2,5),true,(2713/8000)⟩⟩,
    .regular ⟨.polynomial 25,[261,
    10,
    249],⟨areaIndex (1,2,8),true,(82847/200000)⟩⟩,
    .regular ⟨.polynomial 48,[269,
    24,
    245],⟨areaIndex (1,3,5),true,(165617/500000)⟩⟩,
    .regular ⟨.polynomial 49,[263,
    42,
    239],⟨areaIndex (1,3,8),true,(154409/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (1,3,8),true,(154409/500000)⟩,
    ⟨areaIndex (1,3,5),true,(165617/500000)⟩,
    ⟨areaIndex (1,2,8),true,(82847/200000)⟩,
    ⟨areaIndex (1,2,5),true,(2713/8000)⟩,
    ⟨areaIndex (0,7,8),true,(84241/200000)⟩,
    ⟨areaIndex (0,4,9),true,(21029/62500)⟩,
    ⟨areaIndex (0,4,8),true,(84931/250000)⟩,
    ⟨areaIndex (0,4,7),true,(324159/1000000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 50,[271,
    25,
    232],⟨areaIndex (1,5,7),true,(33541/100000)⟩⟩,
    .regular ⟨.polynomial 56,[272,
    58,
    54],⟨areaIndex (1,5,8),true,(161897/500000)⟩⟩,
    .regular ⟨.polynomial 38,[273,
    26,
    17],⟨areaIndex (1,5,9),true,(77553/250000)⟩⟩,
    .regular ⟨.polynomial 39,[267,
    15,
    227],⟨areaIndex (1,7,8),true,(379379/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[256,
    60,
    238],⟨areaIndex (2,4,8),true,(3827/12500)⟩⟩,
    .regular ⟨.polynomial 26,[257,
    22,
    233],⟨areaIndex (2,5,8),true,(381727/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[258,
    22,
    231],⟨areaIndex (2,6,8),true,(44763/125000)⟩⟩,
    .regular ⟨.polynomial 51,[247,
    40,
    232],⟨areaIndex (3,6,8),true,(1881/6250)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (3,6,8),true,(1881/6250)⟩,
    ⟨areaIndex (2,6,8),true,(44763/125000)⟩,
    ⟨areaIndex (2,5,8),true,(381727/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(3827/12500)⟩,
    ⟨areaIndex (1,7,8),true,(379379/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(77553/250000)⟩,
    ⟨areaIndex (1,5,8),true,(161897/500000)⟩,
    ⟨areaIndex (1,5,7),true,(33541/100000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 41,[242,
    59,
    232],⟨areaIndex (4,7,8),true,(38443/125000)⟩⟩,
    .regular ⟨.polynomial 28,[237,
    23,
    233],⟨areaIndex (5,7,8),true,(88993/250000)⟩⟩,
    .regular ⟨.polynomial 42,[327,
    19,
    325,
    49,
    320],⟨areaIndex (0,1,3),true,(24779/250000)⟩⟩,
    .regular ⟨.polynomial 52,[328,
    69,
    326,
    13,
    294],⟨areaIndex (0,1,8),true,(197797/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    262,
    18,
    12,
    312],⟨areaIndex (1,4,8),true,(245497/1000000)⟩⟩,
    .regular ⟨.polynomial 53,[1,
    5,
    301,
    13,
    313],⟨areaIndex (1,6,8),true,(67661/500000)⟩⟩,
    .regular ⟨.polynomial 29,[33,
    262,
    19,
    274,
    37],⟨areaIndex (2,4,9),true,(30447/250000)⟩⟩,
    .regular ⟨.polynomial 8,[54,
    256,
    23,
    278,
    276],⟨areaIndex (0,3,7),true,(25711/200000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,3,7),true,(25711/200000)⟩,
    ⟨areaIndex (2,4,9),true,(30447/250000)⟩,
    ⟨areaIndex (1,6,8),true,(67661/500000)⟩,
    ⟨areaIndex (1,4,8),true,(245497/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(197797/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(24779/250000)⟩,
    ⟨areaIndex (5,7,8),true,(88993/250000)⟩,
    ⟨areaIndex (4,7,8),true,(38443/125000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 43,[27,
    304,
    26,
    313,
    310],⟨areaIndex (0,2,6),true,(98371/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[309,
    10,
    305,
    273,
    324],⟨areaIndex (5,6,8),true,(48671/500000)⟩⟩,
    .regular ⟨.polynomial 31,[27,
    306,
    26,
    315,
    312],⟨areaIndex (0,3,6),true,(12187/125000)⟩⟩,
    .regular ⟨.polynomial 32,[24,
    47,
    37,
    267,
    42],⟨areaIndex (4,7,9),true,(15351/125000)⟩⟩,
    .regular ⟨.polynomial 44,[25,
    260,
    305,
    268,
    253],⟨areaIndex (0,3,9),true,(42569/250000)⟩⟩,
    .regular ⟨.polynomial 33,[318,
    25,
    28,
    309,
    315],⟨areaIndex (0,6,7),true,(50981/500000)⟩⟩,
    .regular ⟨.polynomial 34,[60,
    263,
    22,
    285,
    283],⟨areaIndex (1,3,7),true,(118477/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[26,
    10,
    25,
    298,
    292],⟨areaIndex (1,2,4),true,(7953/40000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,2,4),true,(7953/40000)⟩,
    ⟨areaIndex (1,3,7),true,(118477/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(50981/500000)⟩,
    ⟨areaIndex (0,3,9),true,(42569/250000)⟩,
    ⟨areaIndex (4,7,9),true,(15351/125000)⟩,
    ⟨areaIndex (0,3,6),true,(12187/125000)⟩,
    ⟨areaIndex (5,6,8),true,(48671/500000)⟩,
    ⟨areaIndex (0,2,6),true,(98371/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 45,[27,
    262,
    299,
    18,
    293],⟨areaIndex (2,4,5),true,(3451/25000)⟩⟩,
    .regular ⟨.polynomial 57,[23,
    277,
    289,
    19,
    305],⟨areaIndex (5,8,9),true,(93871/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[27,
    276,
    26,
    70,
    270],⟨areaIndex (1,3,4),true,(11391/50000)⟩⟩,
    .regular ⟨.polynomial 55,[0,
    265,
    302,
    277,
    299],⟨areaIndex (3,4,5),true,(32803/250000)⟩⟩,
    .regular ⟨.polynomial 46,[25,
    268,
    292,
    271,
    255],⟨areaIndex (1,3,9),true,(123043/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[304,
    25,
    16,
    28,
    298],⟨areaIndex (1,4,7),true,(47047/250000)⟩⟩,
    .regular ⟨.polynomial 13,[305,
    21,
    0,
    268,
    302],⟨areaIndex (4,5,7),true,(1711/12500)⟩⟩,
    .regular ⟨.polynomial 35,[67,
    272,
    294,
    276,
    292],⟨areaIndex (3,5,7),true,(3483/31250)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,5,7),true,(3483/31250)⟩,
    ⟨areaIndex (4,5,7),true,(1711/12500)⟩,
    ⟨areaIndex (1,4,7),true,(47047/250000)⟩,
    ⟨areaIndex (1,3,9),true,(123043/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(32803/250000)⟩,
    ⟨areaIndex (1,3,4),true,(11391/50000)⟩,
    ⟨areaIndex (5,8,9),true,(93871/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(3451/25000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [42,
    332] ⟨areaIndex (0,2,3),true,(77751/500000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [35,
    309] ⟨areaIndex (1,2,3),true,(162431/1000000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [29,
    283] ⟨areaIndex (2,3,4),true,(22537/125000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    279] ⟨areaIndex (2,3,5),true,(164071/1000000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [29,
    278] ⟨areaIndex (2,3,6),true,(86069/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[351,
    310,
    334,
    350,
    48,
    13],⟨areaIndex (2,4,6),true,(20247/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[352,
    311,
    335,
    351,
    17,
    9,
    286],⟨areaIndex (3,6,9),true,(115217/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[348,
    295,
    331,
    22,
    48,
    4,
    11],⟨areaIndex (3,4,6),true,(83923/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,4,6),true,(83923/500000)⟩,
    ⟨areaIndex (3,6,9),true,(115217/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(20247/200000)⟩,
    ⟨areaIndex (2,3,6),true,(86069/500000)⟩,
    ⟨areaIndex (2,3,5),true,(164071/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(22537/125000)⟩,
    ⟨areaIndex (1,2,3),true,(162431/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(77751/500000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[349,
    296,
    332,
    23,
    47,
    298,
    9],⟨areaIndex (4,6,7),true,(129931/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[350,
    297,
    333,
    24,
    47,
    36,
    279],⟨areaIndex (4,6,8),true,(38547/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[351,
    298,
    334,
    25,
    47,
    27,
    64],⟨areaIndex (4,6,9),true,(30203/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[348,
    295,
    328,
    62,
    27,
    306,
    284],⟨areaIndex (3,7,9),true,(96599/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[335,
    26,
    332,
    336,
    361,
    47,
    46],⟨areaIndex (1,2,6),true,(76931/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[336,
    27,
    333,
    337,
    34,
    46,
    45],⟨areaIndex (1,3,6),true,(146511/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[337,
    28,
    334,
    338,
    358,
    45,
    42],⟨areaIndex (1,6,7),true,(37431/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[338,
    29,
    335,
    339,
    67,
    44,
    311],⟨areaIndex (1,6,9),true,(24753/200000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,6,9),true,(24753/200000)⟩,
    ⟨areaIndex (1,6,7),true,(37431/250000)⟩,
    ⟨areaIndex (1,3,6),true,(146511/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(76931/500000)⟩,
    ⟨areaIndex (3,7,9),true,(96599/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(30203/200000)⟩,
    ⟨areaIndex (4,6,8),true,(38547/250000)⟩,
    ⟨areaIndex (4,6,7),true,(129931/1000000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[324,
    288,
    312,
    19,
    37,
    348],⟨areaIndex (0,3,9),false,(221129/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[325,
    289,
    313,
    20,
    324,
    21,
    287],⟨areaIndex (4,5,9),true,(126531/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[324,
    289,
    321,
    323,
    314,
    284,
    24],⟨areaIndex (6,8,9),true,(18631/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[317,
    275,
    315,
    63,
    364,
    29,
    339],⟨areaIndex (0,6,9),true,(94033/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[301,
    286,
    292,
    300,
    41,
    367,
    40],⟨areaIndex (0,1,9),true,(40179/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[302,
    287,
    293,
    301,
    20,
    64,
    63],⟨areaIndex (0,2,9),true,(61437/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[303,
    288,
    294,
    302,
    38,
    61,
    58],⟨areaIndex (0,7,9),true,(59131/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[304,
    289,
    295,
    303,
    19,
    30,
    49],⟨areaIndex (2,5,9),true,(197683/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (2,5,9),true,(197683/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(59131/250000)⟩,
    ⟨areaIndex (0,2,9),true,(61437/250000)⟩,
    ⟨areaIndex (0,1,9),true,(40179/250000)⟩,
    ⟨areaIndex (0,6,9),true,(94033/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(18631/200000)⟩,
    ⟨areaIndex (4,5,9),true,(126531/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(221129/500000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[305,
    290,
    296,
    304,
    19,
    18,
    49],⟨areaIndex (2,6,9),true,(43429/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[306,
    291,
    297,
    305,
    304,
    296,
    39],⟨areaIndex (5,6,9),true,(2349/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[307,
    292,
    298,
    306,
    26,
    27,
    48],⟨areaIndex (5,7,9),true,(42787/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[303,
    33,
    299,
    302,
    25,
    62,
    61],⟨areaIndex (1,2,9),true,(230749/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[304,
    34,
    300,
    303,
    37,
    59,
    56],⟨areaIndex (1,7,9),true,(194661/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[358,
    44,
    23],⟨areaIndex (0,2,4),true,(146303/500000)⟩⟩,
    .regular ⟨.polynomial 19,[347,
    8,
    314],⟨areaIndex (0,2,8),true,(107937/250000)⟩⟩,
    .regular ⟨.polynomial 20,[360,
    44,
    23],⟨areaIndex (0,3,4),true,(179171/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,3,4),true,(179171/500000)⟩,
    ⟨areaIndex (0,2,8),true,(107937/250000)⟩,
    ⟨areaIndex (0,2,4),true,(146303/500000)⟩,
    ⟨areaIndex (1,7,9),true,(194661/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(230749/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(42787/250000)⟩,
    ⟨areaIndex (5,6,9),true,(2349/25000)⟩,
    ⟨areaIndex (2,6,9),true,(43429/250000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.polynomial 47,[349,
    43,
    304],⟨areaIndex (0,3,8),true,(89069/250000)⟩⟩,
    .regular ⟨.polynomial 21,[362,
    43,
    24],⟨areaIndex (0,4,7),true,(324893/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[363,
    354,
    24],⟨areaIndex (0,4,8),true,(85047/250000)⟩⟩,
    .regular ⟨.polynomial 37,[364,
    15,
    24],⟨areaIndex (0,4,9),true,(5282/15625)⟩⟩,
    .regular ⟨.polynomial 23,[353,
    13,
    292],⟨areaIndex (0,7,8),true,(105631/250000)⟩⟩,
    .regular ⟨.polynomial 24,[340,
    24,
    325],⟨areaIndex (1,2,5),true,(169931/500000)⟩⟩,
    .regular ⟨.polynomial 25,[334,
    10,
    322],⟨areaIndex (1,2,8),true,(416749/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[342,
    25,
    318],⟨areaIndex (1,3,5),true,(332511/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (1,3,5),true,(332511/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(416749/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(169931/500000)⟩,
    ⟨areaIndex (0,7,8),true,(105631/250000)⟩,
    ⟨areaIndex (0,4,9),true,(5282/15625)⟩,
    ⟨areaIndex (0,4,8),true,(85047/250000)⟩,
    ⟨areaIndex (0,4,7),true,(324893/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(89069/250000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.polynomial 49,[336,
    43,
    312],⟨areaIndex (1,3,8),true,(309043/1000000)⟩⟩,
    .regular ⟨.polynomial 50,[344,
    26,
    305],⟨areaIndex (1,5,7),true,(83931/250000)⟩⟩,
    .regular ⟨.polynomial 56,[345,
    60,
    56],⟨areaIndex (1,5,8),true,(10177/31250)⟩⟩,
    .regular ⟨.polynomial 38,[346,
    27,
    17],⟨areaIndex (1,5,9),true,(12429/40000)⟩⟩,
    .regular ⟨.polynomial 39,[340,
    15,
    300],⟨areaIndex (1,7,8),true,(380661/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[329,
    62,
    311],⟨areaIndex (2,4,8),true,(76947/250000)⟩⟩,
    .regular ⟨.polynomial 26,[330,
    22,
    52],⟨areaIndex (2,5,8),true,(192277/500000)⟩⟩,
    .regular ⟨.polynomial 27,[331,
    22,
    28],⟨areaIndex (2,6,8),true,(359871/1000000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,6,8),true,(359871/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(192277/500000)⟩,
    ⟨areaIndex (2,4,8),true,(76947/250000)⟩,
    ⟨areaIndex (1,7,8),true,(380661/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(12429/40000)⟩,
    ⟨areaIndex (1,5,8),true,(10177/31250)⟩,
    ⟨areaIndex (1,5,7),true,(83931/250000)⟩,
    ⟨areaIndex (1,3,8),true,(309043/1000000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 58,[320,
    323,
    54],⟨areaIndex (3,5,8),true,(279871/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[321,
    42,
    30],⟨areaIndex (3,6,8),true,(75343/250000)⟩⟩,
    .regular ⟨.polynomial 41,[316,
    62,
    306],⟨areaIndex (4,7,8),true,(38601/125000)⟩⟩,
    .regular ⟨.polynomial 28,[57,
    24,
    307],⟨areaIndex (5,7,8),true,(358019/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[401,
    20,
    399,
    51,
    394],⟨areaIndex (0,1,3),true,(49917/500000)⟩⟩,
    .regular ⟨.polynomial 52,[402,
    72,
    400,
    14,
    368],⟨areaIndex (0,1,8),true,(49753/250000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    336,
    19,
    13,
    386],⟨areaIndex (1,4,8),true,(123177/500000)⟩⟩,
    .regular ⟨.polynomial 53,[1,
    5,
    375,
    14,
    387],⟨areaIndex (1,6,8),true,(136041/1000000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (1,6,8),true,(136041/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(123177/500000)⟩,
    ⟨areaIndex (0,1,8),true,(49753/250000)⟩,
    ⟨areaIndex (0,1,3),true,(49917/500000)⟩,
    ⟨areaIndex (5,7,8),true,(358019/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(38601/125000)⟩,
    ⟨areaIndex (3,6,8),true,(75343/250000)⟩,
    ⟨areaIndex (3,5,8),true,(279871/1000000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 29,[34,
    336,
    20,
    348,
    39],⟨areaIndex (2,4,9),true,(122763/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[56,
    330,
    24,
    352,
    350],⟨areaIndex (0,3,7),true,(64619/500000)⟩⟩,
    .regular ⟨.polynomial 43,[28,
    378,
    27,
    387,
    384],⟨areaIndex (0,2,6),true,(6193/62500)⟩⟩,
    .regular ⟨.polynomial 30,[383,
    11,
    379,
    347,
    398],⟨areaIndex (5,6,8),true,(24431/250000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    380,
    27,
    389,
    386],⟨areaIndex (0,3,6),true,(24439/250000)⟩⟩,
    .regular ⟨.polynomial 32,[25,
    49,
    38,
    341,
    44],⟨areaIndex (4,7,9),true,(61787/500000)⟩⟩,
    .regular ⟨.polynomial 44,[26,
    334,
    379,
    342,
    327],⟨areaIndex (0,3,9),true,(21363/125000)⟩⟩,
    .regular ⟨.polynomial 33,[392,
    26,
    29,
    383,
    389],⟨areaIndex (0,6,7),true,(102243/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,6,7),true,(102243/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(21363/125000)⟩,
    ⟨areaIndex (4,7,9),true,(61787/500000)⟩,
    ⟨areaIndex (0,3,6),true,(24439/250000)⟩,
    ⟨areaIndex (5,6,8),true,(24431/250000)⟩,
    ⟨areaIndex (0,2,6),true,(6193/62500)⟩,
    ⟨areaIndex (0,3,7),true,(64619/500000)⟩,
    ⟨areaIndex (2,4,9),true,(122763/1000000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 34,[62,
    337,
    23,
    359,
    357],⟨areaIndex (1,3,7),true,(5953/50000)⟩⟩,
    .regular ⟨.polynomial 10,[27,
    10,
    26,
    372,
    366],⟨areaIndex (1,2,4),true,(199999/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[28,
    336,
    373,
    19,
    367],⟨areaIndex (2,4,5),true,(138897/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[24,
    351,
    363,
    20,
    379],⟨areaIndex (5,8,9),true,(2953/31250)⟩⟩,
    .regular ⟨.polynomial 54,[28,
    350,
    27,
    72,
    344],⟨areaIndex (1,3,4),true,(114281/500000)⟩⟩,
    .regular ⟨.polynomial 55,[0,
    339,
    376,
    351,
    373],⟨areaIndex (3,4,5),true,(131303/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[26,
    342,
    366,
    345,
    329],⟨areaIndex (1,3,9),true,(123199/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[378,
    26,
    16,
    29,
    372],⟨areaIndex (1,4,7),true,(188911/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,4,7),true,(188911/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(123199/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(131303/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(114281/500000)⟩,
    ⟨areaIndex (5,8,9),true,(2953/31250)⟩,
    ⟨areaIndex (2,4,5),true,(138897/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(199999/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(5953/50000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 13,[379,
    21,
    0,
    342,
    376],⟨areaIndex (4,5,7),true,(137437/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[69,
    346,
    368,
    24,
    366],⟨areaIndex (3,5,7),true,(112107/1000000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [43,
    406] ⟨areaIndex (0,2,3),true,(156519/1000000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [36,
    383] ⟨areaIndex (1,2,3),true,(163417/1000000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    357] ⟨areaIndex (2,3,4),true,(36251/200000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [30,
    353] ⟨areaIndex (2,3,5),true,(82643/500000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [30,
    352] ⟨areaIndex (2,3,6),true,(172987/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[425,
    384,
    408,
    424,
    49,
    13],⟨areaIndex (2,4,6),true,(50991/500000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (2,4,6),true,(50991/500000)⟩,
    ⟨areaIndex (2,3,6),true,(172987/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(82643/500000)⟩,
    ⟨areaIndex (2,3,4),true,(36251/200000)⟩,
    ⟨areaIndex (1,2,3),true,(163417/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(156519/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(112107/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(137437/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[426,
    385,
    409,
    425,
    17,
    9,
    360],⟨areaIndex (3,6,9),true,(5769/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[422,
    369,
    405,
    22,
    49,
    4,
    11],⟨areaIndex (3,4,6),true,(168157/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[423,
    370,
    406,
    23,
    48,
    372,
    9],⟨areaIndex (4,6,7),true,(130153/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[424,
    371,
    407,
    24,
    48,
    37,
    353],⟨areaIndex (4,6,8),true,(154467/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[425,
    372,
    408,
    25,
    48,
    27,
    66],⟨areaIndex (4,6,9),true,(151941/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[422,
    369,
    402,
    63,
    27,
    380,
    358],⟨areaIndex (3,7,9),true,(24167/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[409,
    26,
    406,
    410,
    435,
    48,
    47],⟨areaIndex (1,2,6),true,(154211/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[410,
    27,
    407,
    411,
    34,
    47,
    46],⟨areaIndex (1,3,6),true,(36809/250000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (1,3,6),true,(36809/250000)⟩,
    ⟨areaIndex (1,2,6),true,(154211/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(24167/250000)⟩,
    ⟨areaIndex (4,6,9),true,(151941/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(154467/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(130153/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(168157/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(5769/50000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[411,
    28,
    408,
    412,
    432,
    46,
    43],⟨areaIndex (1,6,7),true,(29979/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[412,
    29,
    409,
    413,
    68,
    45,
    385],⟨areaIndex (1,6,9),true,(123989/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[398,
    362,
    386,
    19,
    37,
    422],⟨areaIndex (0,3,9),false,(8843/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[399,
    363,
    387,
    20,
    398,
    21,
    361],⟨areaIndex (4,5,9),true,(25309/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[398,
    363,
    395,
    397,
    388,
    358,
    24],⟨areaIndex (6,8,9),true,(46633/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[391,
    349,
    389,
    64,
    438,
    29,
    413],⟨areaIndex (0,6,9),true,(47033/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[375,
    360,
    366,
    374,
    41,
    441,
    40],⟨areaIndex (0,1,9),true,(32277/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[376,
    361,
    367,
    375,
    20,
    65,
    64],⟨areaIndex (0,2,9),true,(123737/500000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (0,2,9),true,(123737/500000)⟩,
    ⟨areaIndex (0,1,9),true,(32277/200000)⟩,
    ⟨areaIndex (0,6,9),true,(47033/500000)⟩,
    ⟨areaIndex (6,8,9),true,(46633/500000)⟩,
    ⟨areaIndex (4,5,9),true,(25309/200000)⟩,
    ⟨areaIndex (0,3,9),false,(8843/20000)⟩,
    ⟨areaIndex (1,6,9),true,(123989/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(29979/200000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[377,
    362,
    368,
    376,
    38,
    62,
    59],⟨areaIndex (0,7,9),true,(237359/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[378,
    363,
    369,
    377,
    19,
    30,
    50],⟨areaIndex (2,5,9),true,(39811/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[379,
    364,
    370,
    378,
    19,
    18,
    50],⟨areaIndex (2,6,9),true,(174711/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[380,
    365,
    371,
    379,
    378,
    370,
    39],⟨areaIndex (5,6,9),true,(23511/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[381,
    366,
    372,
    380,
    26,
    27,
    48],⟨areaIndex (5,7,9),true,(172087/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[377,
    33,
    373,
    376,
    25,
    63,
    62],⟨areaIndex (1,2,9),true,(231939/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[378,
    34,
    374,
    377,
    37,
    60,
    57],⟨areaIndex (1,7,9),true,(195313/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[432,
    44,
    23],⟨areaIndex (0,2,4),true,(29407/100000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,2,4),true,(29407/100000)⟩,
    ⟨areaIndex (1,7,9),true,(195313/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(231939/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(172087/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(23511/250000)⟩,
    ⟨areaIndex (2,6,9),true,(174711/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(39811/200000)⟩,
    ⟨areaIndex (0,7,9),true,(237359/1000000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.polynomial 19,[421,
    8,
    388],⟨areaIndex (0,2,8),true,(216737/500000)⟩⟩,
    .regular ⟨.polynomial 20,[434,
    44,
    23],⟨areaIndex (0,3,4),true,(358913/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[423,
    43,
    378],⟨areaIndex (0,3,8),true,(44613/125000)⟩⟩,
    .regular ⟨.polynomial 21,[436,
    43,
    24],⟨areaIndex (0,4,7),true,(81349/250000)⟩⟩,
    .regular ⟨.polynomial 22,[437,
    428,
    24],⟨areaIndex (0,4,8),true,(340467/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[438,
    15,
    24],⟨areaIndex (0,4,9),true,(339007/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[427,
    13,
    366],⟨areaIndex (0,7,8),true,(423359/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[414,
    24,
    399],⟨areaIndex (1,2,5),true,(340211/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (1,2,5),true,(340211/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(423359/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(339007/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(340467/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(81349/250000)⟩,
    ⟨areaIndex (0,3,8),true,(44613/125000)⟩,
    ⟨areaIndex (0,3,4),true,(358913/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(216737/500000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 25,[408,
    10,
    396],⟨areaIndex (1,2,8),true,(417939/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[416,
    25,
    392],⟨areaIndex (1,3,5),true,(83309/250000)⟩⟩,
    .regular ⟨.polynomial 49,[410,
    43,
    386],⟨areaIndex (1,3,8),true,(309199/1000000)⟩⟩,
    .regular ⟨.polynomial 50,[418,
    26,
    379],⟨areaIndex (1,5,7),true,(67179/200000)⟩⟩,
    .regular ⟨.polynomial 56,[419,
    60,
    56],⟨areaIndex (1,5,8),true,(65353/200000)⟩⟩,
    .regular ⟨.polynomial 38,[420,
    27,
    17],⟨areaIndex (1,5,9),true,(311033/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[414,
    15,
    374],⟨areaIndex (1,7,8),true,(381313/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[403,
    62,
    385],⟨areaIndex (2,4,8),true,(308763/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (2,4,8),true,(308763/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(381313/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(311033/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(65353/200000)⟩,
    ⟨areaIndex (1,5,7),true,(67179/200000)⟩,
    ⟨areaIndex (1,3,8),true,(309199/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(83309/250000)⟩,
    ⟨areaIndex (1,2,8),true,(417939/1000000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 26,[404,
    22,
    52],⟨areaIndex (2,5,8),true,(386551/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[405,
    22,
    28],⟨areaIndex (2,6,8),true,(360977/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[394,
    397,
    54],⟨areaIndex (3,5,8),true,(17531/62500)⟩⟩,
    .regular ⟨.polynomial 51,[395,
    42,
    30],⟨areaIndex (3,6,8),true,(150823/500000)⟩⟩,
    .regular ⟨.polynomial 41,[390,
    62,
    380],⟨areaIndex (4,7,8),true,(154787/500000)⟩⟩,
    .regular ⟨.polynomial 28,[57,
    24,
    381],⟨areaIndex (5,7,8),true,(359583/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[475,
    20,
    473,
    51,
    468],⟨areaIndex (0,1,3),true,(6267/62500)⟩⟩,
    .regular ⟨.polynomial 52,[476,
    72,
    474,
    14,
    442],⟨areaIndex (0,1,8),true,(199601/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,1,8),true,(199601/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(6267/62500)⟩,
    ⟨areaIndex (5,7,8),true,(359583/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(154787/500000)⟩,
    ⟨areaIndex (3,6,8),true,(150823/500000)⟩,
    ⟨areaIndex (3,5,8),true,(17531/62500)⟩,
    ⟨areaIndex (2,6,8),true,(360977/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(386551/1000000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 6,[0,
    410,
    19,
    13,
    460],⟨areaIndex (1,4,8),true,(12341/50000)⟩⟩,
    .regular ⟨.polynomial 53,[1,
    5,
    449,
    14,
    461],⟨areaIndex (1,6,8),true,(136419/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[34,
    410,
    20,
    422,
    39],⟨areaIndex (2,4,9),true,(123357/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[56,
    404,
    24,
    426,
    424],⟨areaIndex (0,3,7),true,(129653/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[28,
    452,
    27,
    461,
    458],⟨areaIndex (0,2,6),true,(24881/250000)⟩⟩,
    .regular ⟨.polynomial 30,[457,
    11,
    453,
    421,
    472],⟨areaIndex (5,6,8),true,(48981/500000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    454,
    27,
    463,
    460],⟨areaIndex (0,3,6),true,(306/3125)⟩⟩,
    .regular ⟨.polynomial 32,[25,
    49,
    38,
    415,
    44],⟨areaIndex (4,7,9),true,(62021/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (4,7,9),true,(62021/500000)⟩,
    ⟨areaIndex (0,3,6),true,(306/3125)⟩,
    ⟨areaIndex (5,6,8),true,(48981/500000)⟩,
    ⟨areaIndex (0,2,6),true,(24881/250000)⟩,
    ⟨areaIndex (0,3,7),true,(129653/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(123357/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(136419/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(12341/50000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 44,[26,
    408,
    453,
    416,
    401],⟨areaIndex (0,3,9),true,(34257/200000)⟩⟩,
    .regular ⟨.polynomial 33,[466,
    26,
    29,
    457,
    463],⟨areaIndex (0,6,7),true,(51213/500000)⟩⟩,
    .regular ⟨.polynomial 34,[62,
    411,
    23,
    433,
    431],⟨areaIndex (1,3,7),true,(29837/250000)⟩⟩,
    .regular ⟨.polynomial 10,[27,
    10,
    26,
    446,
    440],⟨areaIndex (1,2,4),true,(8023/40000)⟩⟩,
    .regular ⟨.polynomial 45,[28,
    410,
    447,
    19,
    441],⟨areaIndex (2,4,5),true,(139487/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[24,
    425,
    437,
    20,
    453],⟨areaIndex (5,8,9),true,(23727/250000)⟩⟩,
    .regular ⟨.polynomial 54,[28,
    424,
    27,
    72,
    418],⟨areaIndex (1,3,4),true,(3578/15625)⟩⟩,
    .regular ⟨.polynomial 55,[0,
    413,
    450,
    425,
    447],⟨areaIndex (3,4,5),true,(32839/250000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (3,4,5),true,(32839/250000)⟩,
    ⟨areaIndex (1,3,4),true,(3578/15625)⟩,
    ⟨areaIndex (5,8,9),true,(23727/250000)⟩,
    ⟨areaIndex (2,4,5),true,(139487/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(8023/40000)⟩,
    ⟨areaIndex (1,3,7),true,(29837/250000)⟩,
    ⟨areaIndex (0,6,7),true,(51213/500000)⟩,
    ⟨areaIndex (0,3,9),true,(34257/200000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 46,[26,
    416,
    440,
    419,
    403],⟨areaIndex (1,3,9),true,(123293/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[452,
    26,
    16,
    29,
    446],⟨areaIndex (1,4,7),true,(189291/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[453,
    21,
    0,
    416,
    450],⟨areaIndex (4,5,7),true,(137767/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[69,
    420,
    442,
    24,
    440],⟨areaIndex (3,5,7),true,(28143/250000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [43,
    480] ⟨areaIndex (0,2,3),true,(19643/125000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [36,
    457] ⟨areaIndex (1,2,3),true,(40971/250000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    431] ⟨areaIndex (2,3,4),true,(181829/1000000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [30,
    427] ⟨areaIndex (2,3,5),true,(33229/200000)⟩]
def state50 : List Endpoint := [⟨areaIndex (2,3,5),true,(33229/200000)⟩,
    ⟨areaIndex (2,3,4),true,(181829/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(40971/250000)⟩,
    ⟨areaIndex (0,2,3),true,(19643/125000)⟩,
    ⟨areaIndex (3,5,7),true,(28143/250000)⟩,
    ⟨areaIndex (4,5,7),true,(137767/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(189291/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(123293/1000000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [30,
    426] ⟨areaIndex (2,3,6),true,(173519/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[499,
    458,
    482,
    498,
    49,
    13],⟨areaIndex (2,4,6),true,(20481/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[500,
    459,
    483,
    499,
    17,
    9,
    434],⟨areaIndex (3,6,9),true,(57739/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[496,
    443,
    479,
    22,
    49,
    4,
    11],⟨areaIndex (3,4,6),true,(42087/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[497,
    444,
    480,
    23,
    48,
    446,
    9],⟨areaIndex (4,6,7),true,(26059/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[498,
    445,
    481,
    24,
    48,
    37,
    427],⟨areaIndex (4,6,8),true,(154633/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[499,
    446,
    482,
    25,
    48,
    27,
    66],⟨areaIndex (4,6,9),true,(152503/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[496,
    443,
    476,
    63,
    27,
    454,
    432],⟨areaIndex (3,7,9),true,(9671/100000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (3,7,9),true,(9671/100000)⟩,
    ⟨areaIndex (4,6,9),true,(152503/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(154633/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(26059/200000)⟩,
    ⟨areaIndex (3,4,6),true,(42087/250000)⟩,
    ⟨areaIndex (3,6,9),true,(57739/500000)⟩,
    ⟨areaIndex (2,4,6),true,(20481/200000)⟩,
    ⟨areaIndex (2,3,6),true,(173519/1000000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[483,
    26,
    480,
    484,
    509,
    48,
    47],⟨areaIndex (1,2,6),true,(19297/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[484,
    27,
    481,
    485,
    34,
    47,
    46],⟨areaIndex (1,3,6),true,(73837/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[485,
    28,
    482,
    486,
    506,
    46,
    43],⟨areaIndex (1,6,7),true,(4687/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[486,
    29,
    483,
    487,
    68,
    45,
    459],⟨areaIndex (1,6,9),true,(31029/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[472,
    436,
    460,
    19,
    37,
    496],⟨areaIndex (0,3,9),false,(88417/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[473,
    437,
    461,
    20,
    472,
    21,
    435],⟨areaIndex (4,5,9),true,(15819/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[472,
    437,
    469,
    471,
    462,
    432,
    24],⟨areaIndex (6,8,9),true,(4667/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[465,
    423,
    463,
    64,
    512,
    29,
    487],⟨areaIndex (0,6,9),true,(94087/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,6,9),true,(94087/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(4667/50000)⟩,
    ⟨areaIndex (4,5,9),true,(15819/125000)⟩,
    ⟨areaIndex (0,3,9),false,(88417/200000)⟩,
    ⟨areaIndex (1,6,9),true,(31029/250000)⟩,
    ⟨areaIndex (1,6,7),true,(4687/31250)⟩,
    ⟨areaIndex (1,3,6),true,(73837/500000)⟩,
    ⟨areaIndex (1,2,6),true,(19297/125000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[449,
    434,
    440,
    448,
    41,
    515,
    40],⟨areaIndex (0,1,9),true,(161759/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[450,
    435,
    441,
    449,
    20,
    65,
    64],⟨areaIndex (0,2,9),true,(15533/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[451,
    436,
    442,
    450,
    38,
    62,
    59],⟨areaIndex (0,7,9),true,(118943/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[452,
    437,
    443,
    451,
    19,
    30,
    50],⟨areaIndex (2,5,9),true,(12501/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[453,
    438,
    444,
    452,
    19,
    18,
    50],⟨areaIndex (2,6,9),true,(175309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[454,
    439,
    445,
    453,
    452,
    444,
    39],⟨areaIndex (5,6,9),true,(94097/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[455,
    440,
    446,
    454,
    26,
    27,
    48],⟨areaIndex (5,7,9),true,(86383/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[451,
    33,
    447,
    450,
    25,
    63,
    62],⟨areaIndex (1,2,9),true,(232503/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (1,2,9),true,(232503/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(86383/500000)⟩,
    ⟨areaIndex (5,6,9),true,(94097/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(175309/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(12501/62500)⟩,
    ⟨areaIndex (0,7,9),true,(118943/500000)⟩,
    ⟨areaIndex (0,2,9),true,(15533/62500)⟩,
    ⟨areaIndex (0,1,9),true,(161759/1000000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[452,
    34,
    448,
    451,
    37,
    60,
    57],⟨areaIndex (1,7,9),true,(4891/25000)⟩⟩,
    .regular ⟨.polynomial 36,[506,
    44,
    23],⟨areaIndex (0,2,4),true,(294929/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[495,
    8,
    462],⟨areaIndex (0,2,8),true,(13579/31250)⟩⟩,
    .regular ⟨.polynomial 20,[508,
    44,
    23],⟨areaIndex (0,3,4),true,(89817/250000)⟩⟩,
    .regular ⟨.polynomial 47,[497,
    43,
    452],⟨areaIndex (0,3,8),true,(71457/200000)⟩⟩,
    .regular ⟨.polynomial 21,[510,
    43,
    24],⟨areaIndex (0,4,7),true,(325721/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[511,
    502,
    24],⟨areaIndex (0,4,8),true,(340633/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[512,
    15,
    24],⟨areaIndex (0,4,9),true,(33959/100000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,4,9),true,(33959/100000)⟩,
    ⟨areaIndex (0,4,8),true,(340633/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(325721/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(71457/200000)⟩,
    ⟨areaIndex (0,3,4),true,(89817/250000)⟩,
    ⟨areaIndex (0,2,8),true,(13579/31250)⟩,
    ⟨areaIndex (0,2,4),true,(294929/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(4891/25000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.polynomial 23,[501,
    13,
    440],⟨areaIndex (0,7,8),true,(211943/500000)⟩⟩,
    .regular ⟨.polynomial 24,[488,
    24,
    473],⟨areaIndex (1,2,5),true,(42547/125000)⟩⟩,
    .regular ⟨.polynomial 25,[482,
    10,
    470],⟨areaIndex (1,2,8),true,(418503/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[490,
    25,
    466],⟨areaIndex (1,3,5),true,(166837/500000)⟩⟩,
    .regular ⟨.polynomial 49,[484,
    43,
    460],⟨areaIndex (1,3,8),true,(309293/1000000)⟩⟩,
    .regular ⟨.polynomial 50,[492,
    26,
    453],⟨areaIndex (1,5,7),true,(20999/62500)⟩⟩,
    .regular ⟨.polynomial 56,[493,
    60,
    56],⟨areaIndex (1,5,8),true,(327381/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[494,
    27,
    17],⟨areaIndex (1,5,9),true,(311213/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (1,5,9),true,(311213/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(327381/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(20999/62500)⟩,
    ⟨areaIndex (1,3,8),true,(309293/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(166837/500000)⟩,
    ⟨areaIndex (1,2,8),true,(418503/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(42547/125000)⟩,
    ⟨areaIndex (0,7,8),true,(211943/500000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.polynomial 39,[488,
    15,
    448],⟨areaIndex (1,7,8),true,(9541/25000)⟩⟩,
    .regular ⟨.polynomial 40,[477,
    62,
    459],⟨areaIndex (2,4,8),true,(309357/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[478,
    22,
    52],⟨areaIndex (2,5,8),true,(96981/250000)⟩⟩,
    .regular ⟨.polynomial 27,[479,
    22,
    28],⟨areaIndex (2,6,8),true,(361649/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[468,
    471,
    54],⟨areaIndex (3,5,8),true,(70227/250000)⟩⟩,
    .regular ⟨.polynomial 51,[469,
    42,
    30],⟨areaIndex (3,6,8),true,(150909/500000)⟩⟩,
    .regular ⟨.polynomial 41,[464,
    62,
    454],⟨areaIndex (4,7,8),true,(155021/500000)⟩⟩,
    .regular ⟨.polynomial 28,[57,
    24,
    455],⟨areaIndex (5,7,8),true,(180337/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (5,7,8),true,(180337/500000)⟩,
    ⟨areaIndex (4,7,8),true,(155021/500000)⟩,
    ⟨areaIndex (3,6,8),true,(150909/500000)⟩,
    ⟨areaIndex (3,5,8),true,(70227/250000)⟩,
    ⟨areaIndex (2,6,8),true,(361649/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(96981/250000)⟩,
    ⟨areaIndex (2,4,8),true,(309357/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(9541/25000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 42,[549,
    20,
    547,
    51,
    542],⟨areaIndex (0,1,3),true,(50271/500000)⟩⟩,
    .regular ⟨.polynomial 52,[550,
    72,
    548,
    14,
    516],⟨areaIndex (0,1,8),true,(12493/62500)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    484,
    19,
    13,
    534],⟨areaIndex (1,4,8),true,(24707/100000)⟩⟩,
    .regular ⟨.polynomial 53,[1,
    5,
    523,
    14,
    535],⟨areaIndex (1,6,8),true,(68309/500000)⟩⟩,
    .regular ⟨.polynomial 29,[34,
    484,
    20,
    496,
    39],⟨areaIndex (2,4,9),true,(3093/25000)⟩⟩,
    .regular ⟨.polynomial 8,[56,
    478,
    24,
    500,
    498],⟨areaIndex (0,3,7),true,(129907/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[28,
    526,
    27,
    535,
    532],⟨areaIndex (0,2,6),true,(49893/500000)⟩⟩,
    .regular ⟨.polynomial 30,[531,
    11,
    527,
    495,
    546],⟨areaIndex (5,6,8),true,(98107/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (5,6,8),true,(98107/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(49893/500000)⟩,
    ⟨areaIndex (0,3,7),true,(129907/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(3093/25000)⟩,
    ⟨areaIndex (1,6,8),true,(68309/500000)⟩,
    ⟨areaIndex (1,4,8),true,(24707/100000)⟩,
    ⟨areaIndex (0,1,8),true,(12493/62500)⟩,
    ⟨areaIndex (0,1,3),true,(50271/500000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 31,[28,
    528,
    27,
    537,
    534],⟨areaIndex (0,3,6),true,(98021/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[25,
    49,
    38,
    489,
    44],⟨areaIndex (4,7,9),true,(124331/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[26,
    482,
    527,
    490,
    475],⟨areaIndex (0,3,9),true,(42879/250000)⟩⟩,
    .regular ⟨.polynomial 33,[540,
    26,
    29,
    531,
    537],⟨areaIndex (0,6,7),true,(51271/500000)⟩⟩,
    .regular ⟨.polynomial 34,[62,
    485,
    23,
    507,
    505],⟨areaIndex (1,3,7),true,(11949/100000)⟩⟩,
    .regular ⟨.polynomial 10,[27,
    10,
    26,
    520,
    514],⟨areaIndex (1,2,4),true,(200859/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[28,
    484,
    521,
    19,
    515],⟨areaIndex (2,4,5),true,(27977/200000)⟩⟩,
    .regular ⟨.polynomial 57,[24,
    499,
    511,
    20,
    527],⟨areaIndex (5,8,9),true,(95173/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (5,8,9),true,(95173/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(27977/200000)⟩,
    ⟨areaIndex (1,2,4),true,(200859/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(11949/100000)⟩,
    ⟨areaIndex (0,6,7),true,(51271/500000)⟩,
    ⟨areaIndex (0,3,9),true,(42879/250000)⟩,
    ⟨areaIndex (4,7,9),true,(124331/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(98021/1000000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 54,[28,
    498,
    27,
    72,
    492],⟨areaIndex (1,3,4),true,(229251/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[0,
    487,
    524,
    499,
    521],⟨areaIndex (3,4,5),true,(32847/250000)⟩⟩,
    .regular ⟨.polynomial 46,[26,
    490,
    514,
    493,
    477],⟨areaIndex (1,3,9),true,(30837/250000)⟩⟩,
    .regular ⟨.polynomial 12,[526,
    26,
    16,
    29,
    520],⟨areaIndex (1,4,7),true,(189489/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[527,
    21,
    0,
    490,
    524],⟨areaIndex (4,5,7),true,(34491/250000)⟩⟩,
    .regular ⟨.polynomial 35,[69,
    494,
    516,
    24,
    514],⟨areaIndex (3,5,7),true,(112893/1000000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [43,
    554] ⟨areaIndex (0,2,3),true,(78763/500000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [36,
    531] ⟨areaIndex (1,2,3),true,(32821/200000)⟩]
def state59 : List Endpoint := [⟨areaIndex (1,2,3),true,(32821/200000)⟩,
    ⟨areaIndex (0,2,3),true,(78763/500000)⟩,
    ⟨areaIndex (3,5,7),true,(112893/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(34491/250000)⟩,
    ⟨areaIndex (1,4,7),true,(189489/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(30837/250000)⟩,
    ⟨areaIndex (3,4,5),true,(32847/250000)⟩,
    ⟨areaIndex (1,3,4),true,(229251/1000000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    505] ⟨areaIndex (2,3,4),true,(182179/1000000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [30,
    501] ⟨areaIndex (2,3,5),true,(33347/200000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [30,
    500] ⟨areaIndex (2,3,6),true,(86921/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[573,
    532,
    556,
    572,
    49,
    13],⟨areaIndex (2,4,6),true,(102641/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[574,
    533,
    557,
    573,
    17,
    9,
    508],⟨areaIndex (3,6,9),true,(115537/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[570,
    517,
    553,
    22,
    49,
    4,
    11],⟨areaIndex (3,4,6),true,(33693/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[571,
    518,
    554,
    23,
    48,
    520,
    9],⟨areaIndex (4,6,7),true,(130383/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[572,
    519,
    555,
    24,
    48,
    37,
    501],⟨areaIndex (4,6,8),true,(30947/200000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (4,6,8),true,(30947/200000)⟩,
    ⟨areaIndex (4,6,7),true,(130383/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(33693/200000)⟩,
    ⟨areaIndex (3,6,9),true,(115537/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(102641/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(86921/500000)⟩,
    ⟨areaIndex (2,3,5),true,(33347/200000)⟩,
    ⟨areaIndex (2,3,4),true,(182179/1000000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[573,
    520,
    556,
    25,
    48,
    27,
    66],⟨areaIndex (4,6,9),true,(76423/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[570,
    517,
    550,
    63,
    27,
    528,
    506],⟨areaIndex (3,7,9),true,(3023/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[557,
    26,
    554,
    558,
    583,
    48,
    47],⟨areaIndex (1,2,6),true,(77227/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[558,
    27,
    555,
    559,
    34,
    47,
    46],⟨areaIndex (1,3,6),true,(18493/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[559,
    28,
    556,
    560,
    580,
    46,
    43],⟨areaIndex (1,6,7),true,(37507/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[560,
    29,
    557,
    561,
    68,
    45,
    533],⟨areaIndex (1,6,9),true,(124189/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[546,
    510,
    534,
    19,
    37,
    570],⟨areaIndex (0,3,9),false,(110511/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[547,
    511,
    535,
    20,
    546,
    21,
    509],⟨areaIndex (4,5,9),true,(126557/1000000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (4,5,9),true,(126557/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(110511/250000)⟩,
    ⟨areaIndex (1,6,9),true,(124189/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(37507/250000)⟩,
    ⟨areaIndex (1,3,6),true,(18493/125000)⟩,
    ⟨areaIndex (1,2,6),true,(77227/500000)⟩,
    ⟨areaIndex (3,7,9),true,(3023/31250)⟩,
    ⟨areaIndex (4,6,9),true,(76423/500000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[546,
    511,
    543,
    545,
    536,
    506,
    24],⟨areaIndex (6,8,9),true,(93387/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[539,
    497,
    537,
    64,
    586,
    29,
    561],⟨areaIndex (0,6,9),true,(941/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[523,
    508,
    514,
    522,
    41,
    589,
    40],⟨areaIndex (0,1,9),true,(161973/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[524,
    509,
    515,
    523,
    20,
    65,
    64],⟨areaIndex (0,2,9),true,(49833/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[525,
    510,
    516,
    524,
    38,
    62,
    59],⟨areaIndex (0,7,9),true,(29777/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[526,
    511,
    517,
    525,
    19,
    30,
    50],⟨areaIndex (2,5,9),true,(6271/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[527,
    512,
    518,
    526,
    19,
    18,
    50],⟨areaIndex (2,6,9),true,(175661/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[528,
    513,
    519,
    527,
    526,
    518,
    39],⟨areaIndex (5,6,9),true,(94129/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (5,6,9),true,(94129/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(175661/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(6271/31250)⟩,
    ⟨areaIndex (0,7,9),true,(29777/125000)⟩,
    ⟨areaIndex (0,2,9),true,(49833/200000)⟩,
    ⟨areaIndex (0,1,9),true,(161973/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(941/10000)⟩,
    ⟨areaIndex (6,8,9),true,(93387/1000000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[529,
    514,
    520,
    528,
    26,
    27,
    48],⟨areaIndex (5,7,9),true,(173229/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[525,
    33,
    521,
    524,
    25,
    63,
    62],⟨areaIndex (1,2,9),true,(232769/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[526,
    34,
    522,
    525,
    37,
    60,
    57],⟨areaIndex (1,7,9),true,(195803/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[580,
    44,
    23],⟨areaIndex (0,2,4),true,(295427/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[569,
    8,
    536],⟨areaIndex (0,2,8),true,(87033/200000)⟩⟩,
    .regular ⟨.polynomial 20,[582,
    44,
    23],⟨areaIndex (0,3,4),true,(179743/500000)⟩⟩,
    .regular ⟨.polynomial 47,[571,
    43,
    526],⟨areaIndex (0,3,8),true,(89379/250000)⟩⟩,
    .regular ⟨.polynomial 21,[584,
    43,
    24],⟨areaIndex (0,4,7),true,(13037/40000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,4,7),true,(13037/40000)⟩,
    ⟨areaIndex (0,3,8),true,(89379/250000)⟩,
    ⟨areaIndex (0,3,4),true,(179743/500000)⟩,
    ⟨areaIndex (0,2,8),true,(87033/200000)⟩,
    ⟨areaIndex (0,2,4),true,(295427/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(195803/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(232769/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(173229/1000000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.polynomial 22,[585,
    576,
    24],⟨areaIndex (0,4,8),true,(68147/200000)⟩⟩,
    .regular ⟨.polynomial 37,[586,
    15,
    24],⟨areaIndex (0,4,9),true,(169973/500000)⟩⟩,
    .regular ⟨.polynomial 23,[575,
    13,
    514],⟨areaIndex (0,7,8),true,(53027/125000)⟩⟩,
    .regular ⟨.polynomial 24,[562,
    24,
    547],⟨areaIndex (1,2,5),true,(170227/500000)⟩⟩,
    .regular ⟨.polynomial 25,[556,
    10,
    544],⟨areaIndex (1,2,8),true,(418769/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[564,
    25,
    540],⟨areaIndex (1,3,5),true,(41743/125000)⟩⟩,
    .regular ⟨.polynomial 49,[558,
    43,
    534],⟨areaIndex (1,3,8),true,(77337/250000)⟩⟩,
    .regular ⟨.polynomial 50,[566,
    26,
    527],⟨areaIndex (1,5,7),true,(84007/250000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (1,5,7),true,(84007/250000)⟩,
    ⟨areaIndex (1,3,8),true,(77337/250000)⟩,
    ⟨areaIndex (1,3,5),true,(41743/125000)⟩,
    ⟨areaIndex (1,2,8),true,(418769/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(170227/500000)⟩,
    ⟨areaIndex (0,7,8),true,(53027/125000)⟩,
    ⟨areaIndex (0,4,9),true,(169973/500000)⟩,
    ⟨areaIndex (0,4,8),true,(68147/200000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.polynomial 56,[567,
    60,
    56],⟨areaIndex (1,5,8),true,(13109/40000)⟩⟩,
    .regular ⟨.polynomial 38,[568,
    27,
    17],⟨areaIndex (1,5,9),true,(155659/500000)⟩⟩,
    .regular ⟨.polynomial 39,[562,
    15,
    522],⟨areaIndex (1,7,8),true,(381803/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[551,
    62,
    533],⟨areaIndex (2,4,8),true,(7743/25000)⟩⟩,
    .regular ⟨.polynomial 26,[552,
    22,
    52],⟨areaIndex (2,5,8),true,(77769/200000)⟩⟩,
    .regular ⟨.polynomial 27,[553,
    22,
    28],⟨areaIndex (2,6,8),true,(5657/15625)⟩⟩,
    .regular ⟨.polynomial 58,[542,
    545,
    54],⟨areaIndex (3,5,8),true,(281173/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[543,
    42,
    30],⟨areaIndex (3,6,8),true,(75481/250000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (3,6,8),true,(75481/250000)⟩,
    ⟨areaIndex (3,5,8),true,(281173/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(5657/15625)⟩,
    ⟨areaIndex (2,5,8),true,(77769/200000)⟩,
    ⟨areaIndex (2,4,8),true,(7743/25000)⟩,
    ⟨areaIndex (1,7,8),true,(381803/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(155659/500000)⟩,
    ⟨areaIndex (1,5,8),true,(13109/40000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.polynomial 41,[538,
    62,
    528],⟨areaIndex (4,7,8),true,(310331/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[57,
    24,
    529],⟨areaIndex (5,7,8),true,(180701/500000)⟩⟩,
    .regular ⟨.polynomial 42,[623,
    20,
    621,
    51,
    616],⟨areaIndex (0,1,3),true,(100707/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[624,
    72,
    622,
    14,
    590],⟨areaIndex (0,1,8),true,(200027/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    558,
    19,
    13,
    608],⟨areaIndex (1,4,8),true,(247207/1000000)⟩⟩,
    .regular ⟨.polynomial 53,[1,
    5,
    597,
    14,
    609],⟨areaIndex (1,6,8),true,(136723/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[34,
    558,
    20,
    570,
    39],⟨areaIndex (2,4,9),true,(6197/50000)⟩⟩,
    .regular ⟨.polynomial 8,[56,
    552,
    24,
    574,
    572],⟨areaIndex (0,3,7),true,(65031/500000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (0,3,7),true,(65031/500000)⟩,
    ⟨areaIndex (2,4,9),true,(6197/50000)⟩,
    ⟨areaIndex (1,6,8),true,(136723/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(247207/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(200027/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(100707/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(180701/500000)⟩,
    ⟨areaIndex (4,7,8),true,(310331/1000000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 43,[28,
    600,
    27,
    609,
    606],⟨areaIndex (0,2,6),true,(99941/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[605,
    11,
    601,
    569,
    620],⟨areaIndex (5,6,8),true,(49097/500000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    602,
    27,
    611,
    608],⟨areaIndex (0,3,6),true,(49041/500000)⟩⟩,
    .regular ⟨.polynomial 32,[25,
    49,
    38,
    563,
    44],⟨areaIndex (4,7,9),true,(12451/100000)⟩⟩,
    .regular ⟨.polynomial 44,[26,
    556,
    601,
    564,
    549],⟨areaIndex (0,3,9),true,(171657/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[614,
    26,
    29,
    605,
    611],⟨areaIndex (0,6,7),true,(20523/200000)⟩⟩,
    .regular ⟨.polynomial 34,[62,
    559,
    23,
    581,
    579],⟨areaIndex (1,3,7),true,(119559/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[27,
    10,
    26,
    594,
    588],⟨areaIndex (1,2,4),true,(200999/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (1,2,4),true,(200999/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(119559/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(20523/200000)⟩,
    ⟨areaIndex (0,3,9),true,(171657/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(12451/100000)⟩,
    ⟨areaIndex (0,3,6),true,(49041/500000)⟩,
    ⟨areaIndex (5,6,8),true,(49097/500000)⟩,
    ⟨areaIndex (0,2,6),true,(99941/1000000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.polynomial 45,[28,
    558,
    595,
    19,
    589],⟨areaIndex (2,4,5),true,(140149/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[24,
    573,
    585,
    20,
    601],⟨areaIndex (5,8,9),true,(95341/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[28,
    572,
    27,
    72,
    566],⟨areaIndex (1,3,4),true,(22941/100000)⟩⟩,
    .regular ⟨.polynomial 55,[0,
    561,
    598,
    573,
    595],⟨areaIndex (3,4,5),true,(8213/62500)⟩⟩,
    .regular ⟨.polynomial 46,[26,
    564,
    588,
    567,
    551],⟨areaIndex (1,3,9),true,(6169/50000)⟩⟩,
    .regular ⟨.polynomial 12,[600,
    26,
    16,
    29,
    594],⟨areaIndex (1,4,7),true,(189591/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[601,
    21,
    0,
    564,
    598],⟨areaIndex (4,5,7),true,(34521/250000)⟩⟩,
    .regular ⟨.polynomial 35,[69,
    568,
    590,
    24,
    588],⟨areaIndex (3,5,7),true,(113109/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (3,5,7),true,(113109/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(34521/250000)⟩,
    ⟨areaIndex (1,4,7),true,(189591/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(6169/50000)⟩,
    ⟨areaIndex (3,4,5),true,(8213/62500)⟩,
    ⟨areaIndex (1,3,4),true,(22941/100000)⟩,
    ⟨areaIndex (5,8,9),true,(95341/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(140149/1000000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [43,
    628] ⟨areaIndex (0,2,3),true,(157757/1000000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [36,
    605] ⟨areaIndex (1,2,3),true,(164209/1000000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    579] ⟨areaIndex (2,3,4),true,(22799/125000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [30,
    575] ⟨areaIndex (2,3,5),true,(167131/1000000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [30,
    574] ⟨areaIndex (2,3,6),true,(87017/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[647,
    606,
    630,
    646,
    49,
    13],⟨areaIndex (2,4,6),true,(102773/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[648,
    607,
    631,
    647,
    17,
    9,
    582],⟨areaIndex (3,6,9),true,(115573/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[644,
    591,
    627,
    22,
    49,
    4,
    11],⟨areaIndex (3,4,6),true,(168537/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (3,4,6),true,(168537/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(115573/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(102773/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(87017/500000)⟩,
    ⟨areaIndex (2,3,5),true,(167131/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(22799/125000)⟩,
    ⟨areaIndex (1,2,3),true,(164209/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(157757/1000000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[645,
    592,
    628,
    23,
    48,
    594,
    9],⟨areaIndex (4,6,7),true,(130437/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[646,
    593,
    629,
    24,
    48,
    37,
    575],⟨areaIndex (4,6,8),true,(38699/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[647,
    594,
    630,
    25,
    48,
    27,
    66],⟨areaIndex (4,6,9),true,(76527/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[644,
    591,
    624,
    63,
    27,
    602,
    580],⟨areaIndex (3,7,9),true,(96751/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[631,
    26,
    628,
    632,
    657,
    48,
    47],⟨areaIndex (1,2,6),true,(154491/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[632,
    27,
    629,
    633,
    34,
    47,
    46],⟨areaIndex (1,3,6),true,(37027/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[633,
    28,
    630,
    634,
    654,
    46,
    43],⟨areaIndex (1,6,7),true,(150051/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[634,
    29,
    631,
    635,
    68,
    45,
    607],⟨areaIndex (1,6,9),true,(124231/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (1,6,9),true,(124231/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(150051/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(37027/250000)⟩,
    ⟨areaIndex (1,2,6),true,(154491/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(96751/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(76527/500000)⟩,
    ⟨areaIndex (4,6,8),true,(38699/250000)⟩,
    ⟨areaIndex (4,6,7),true,(130437/1000000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[620,
    584,
    608,
    19,
    37,
    644],⟨areaIndex (0,3,9),false,(22101/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[621,
    585,
    609,
    20,
    620,
    21,
    583],⟨areaIndex (4,5,9),true,(791/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[620,
    585,
    617,
    619,
    610,
    580,
    24],⟨areaIndex (6,8,9),true,(93417/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[613,
    571,
    611,
    64,
    660,
    29,
    635],⟨areaIndex (0,6,9),true,(94109/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[597,
    582,
    588,
    596,
    41,
    663,
    40],⟨areaIndex (0,1,9),true,(10131/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[598,
    583,
    589,
    597,
    20,
    65,
    64],⟨areaIndex (0,2,9),true,(31193/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[599,
    584,
    590,
    598,
    38,
    62,
    59],⟨areaIndex (0,7,9),true,(238421/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[600,
    585,
    591,
    599,
    19,
    30,
    50],⟨areaIndex (2,5,9),true,(20111/100000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (2,5,9),true,(20111/100000)⟩,
    ⟨areaIndex (0,7,9),true,(238421/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(31193/125000)⟩,
    ⟨areaIndex (0,1,9),true,(10131/62500)⟩,
    ⟨areaIndex (0,6,9),true,(94109/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(93417/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(791/6250)⟩,
    ⟨areaIndex (0,3,9),false,(22101/50000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[601,
    586,
    592,
    600,
    19,
    18,
    50],⟨areaIndex (2,6,9),true,(35173/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[602,
    587,
    593,
    601,
    600,
    592,
    39],⟨areaIndex (5,6,9),true,(23537/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[603,
    588,
    594,
    602,
    26,
    27,
    48],⟨areaIndex (5,7,9),true,(173537/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[599,
    33,
    595,
    598,
    25,
    63,
    62],⟨areaIndex (1,2,9),true,(46579/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[600,
    34,
    596,
    599,
    37,
    60,
    57],⟨areaIndex (1,7,9),true,(195883/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[654,
    44,
    23],⟨areaIndex (0,2,4),true,(147857/500000)⟩⟩,
    .regular ⟨.polynomial 19,[643,
    8,
    610],⟨areaIndex (0,2,8),true,(54443/125000)⟩⟩,
    .regular ⟨.polynomial 20,[656,
    44,
    23],⟨areaIndex (0,3,4),true,(359619/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,3,4),true,(359619/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(54443/125000)⟩,
    ⟨areaIndex (0,2,4),true,(147857/500000)⟩,
    ⟨areaIndex (1,7,9),true,(195883/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(46579/200000)⟩,
    ⟨areaIndex (5,7,9),true,(173537/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(23537/250000)⟩,
    ⟨areaIndex (2,6,9),true,(35173/200000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.regular ⟨.polynomial 47,[645,
    43,
    600],⟨areaIndex (0,3,8),true,(357657/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[658,
    43,
    24],⟨areaIndex (0,4,7),true,(81513/250000)⟩⟩,
    .regular ⟨.polynomial 22,[659,
    650,
    24],⟨areaIndex (0,4,8),true,(85199/250000)⟩⟩,
    .regular ⟨.polynomial 37,[660,
    15,
    24],⟨areaIndex (0,4,9),true,(340163/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[649,
    13,
    588],⟨areaIndex (0,7,8),true,(424421/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[636,
    24,
    621],⟨areaIndex (1,2,5),true,(340491/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[630,
    10,
    618],⟨areaIndex (1,2,8),true,(83779/200000)⟩⟩,
    .regular ⟨.polynomial 48,[638,
    25,
    614],⟨areaIndex (1,3,5),true,(83527/250000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (1,3,5),true,(83527/250000)⟩,
    ⟨areaIndex (1,2,8),true,(83779/200000)⟩,
    ⟨areaIndex (1,2,5),true,(340491/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(424421/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(340163/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(85199/250000)⟩,
    ⟨areaIndex (0,4,7),true,(81513/250000)⟩,
    ⟨areaIndex (0,3,8),true,(357657/1000000)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.polynomial 49,[632,
    43,
    608],⟨areaIndex (1,3,8),true,(15469/50000)⟩⟩,
    .regular ⟨.polynomial 50,[640,
    26,
    601],⟨areaIndex (1,5,7),true,(336051/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[641,
    60,
    56],⟨areaIndex (1,5,8),true,(327917/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[642,
    27,
    17],⟨areaIndex (1,5,9),true,(311379/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[636,
    15,
    596],⟨areaIndex (1,7,8),true,(381883/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[625,
    62,
    607],⟨areaIndex (2,4,8),true,(15497/50000)⟩⟩,
    .regular ⟨.polynomial 26,[626,
    22,
    52],⟨areaIndex (2,5,8),true,(389451/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[627,
    22,
    28],⟨areaIndex (2,6,8),true,(181141/500000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (2,6,8),true,(181141/500000)⟩,
    ⟨areaIndex (2,5,8),true,(389451/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(15497/50000)⟩,
    ⟨areaIndex (1,7,8),true,(381883/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(311379/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(327917/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(336051/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(15469/50000)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step := [.regular ⟨.polynomial 58,[616,
    619,
    54],⟨areaIndex (3,5,8),true,(281341/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[617,
    42,
    30],⟨areaIndex (3,6,8),true,(30199/100000)⟩⟩,
    .regular ⟨.polynomial 41,[612,
    62,
    602],⟨areaIndex (4,7,8),true,(31051/100000)⟩⟩,
    .regular ⟨.polynomial 28,[57,
    24,
    603],⟨areaIndex (5,7,8),true,(180939/500000)⟩⟩,
    .regular ⟨.polynomial 42,[697,
    20,
    695,
    51,
    690],⟨areaIndex (0,1,3),true,(100807/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[698,
    72,
    696,
    14,
    664],⟨areaIndex (0,1,8),true,(6253/31250)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    632,
    19,
    13,
    682],⟨areaIndex (1,4,8),true,(123641/500000)⟩⟩,
    .regular ⟨.polynomial 53,[1,
    5,
    671,
    14,
    683],⟨areaIndex (1,6,8),true,(136779/1000000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (1,6,8),true,(136779/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(123641/500000)⟩,
    ⟨areaIndex (0,1,8),true,(6253/31250)⟩,
    ⟨areaIndex (0,1,3),true,(100807/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(180939/500000)⟩,
    ⟨areaIndex (4,7,8),true,(31051/100000)⟩,
    ⟨areaIndex (3,6,8),true,(30199/100000)⟩,
    ⟨areaIndex (3,5,8),true,(281341/1000000)⟩] ++ state74
theorem checked75 : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step := [.regular ⟨.polynomial 29,[34,
    632,
    20,
    644,
    39],⟨areaIndex (2,4,9),true,(124073/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[56,
    626,
    24,
    648,
    646],⟨areaIndex (0,3,7),true,(32539/250000)⟩⟩,
    .regular ⟨.polynomial 43,[28,
    674,
    27,
    683,
    680],⟨areaIndex (0,2,6),true,(1563/15625)⟩⟩,
    .regular ⟨.polynomial 30,[679,
    11,
    675,
    643,
    694],⟨areaIndex (5,6,8),true,(24561/250000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    676,
    27,
    685,
    682],⟨areaIndex (0,3,6),true,(2453/25000)⟩⟩,
    .regular ⟨.polynomial 32,[25,
    49,
    38,
    637,
    44],⟨areaIndex (4,7,9),true,(124619/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[26,
    630,
    675,
    638,
    623],⟨areaIndex (0,3,9),true,(171743/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[688,
    26,
    29,
    679,
    685],⟨areaIndex (0,6,7),true,(102661/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (0,6,7),true,(102661/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(171743/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(124619/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(2453/25000)⟩,
    ⟨areaIndex (5,6,8),true,(24561/250000)⟩,
    ⟨areaIndex (0,2,6),true,(1563/15625)⟩,
    ⟨areaIndex (0,3,7),true,(32539/250000)⟩,
    ⟨areaIndex (2,4,9),true,(124073/1000000)⟩] ++ state75
theorem checked76 : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step := [.regular ⟨.polynomial 34,[62,
    633,
    23,
    655,
    653],⟨areaIndex (1,3,7),true,(59797/500000)⟩⟩,
    .regular ⟨.polynomial 10,[27,
    10,
    26,
    668,
    662],⟨areaIndex (1,2,4),true,(201069/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[28,
    632,
    669,
    19,
    663],⟨areaIndex (2,4,5),true,(70161/500000)⟩⟩,
    .regular ⟨.polynomial 57,[24,
    647,
    659,
    20,
    675],⟨areaIndex (5,8,9),true,(95447/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[28,
    646,
    27,
    72,
    640],⟨areaIndex (1,3,4),true,(114753/500000)⟩⟩,
    .regular ⟨.polynomial 55,[0,
    635,
    672,
    647,
    669],⟨areaIndex (3,4,5),true,(6571/50000)⟩⟩,
    .regular ⟨.polynomial 46,[26,
    638,
    662,
    641,
    625],⟨areaIndex (1,3,9),true,(123399/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[674,
    26,
    16,
    29,
    668],⟨areaIndex (1,4,7),true,(47411/250000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (1,4,7),true,(47411/250000)⟩,
    ⟨areaIndex (1,3,9),true,(123399/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(6571/50000)⟩,
    ⟨areaIndex (1,3,4),true,(114753/500000)⟩,
    ⟨areaIndex (5,8,9),true,(95447/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(70161/500000)⟩,
    ⟨areaIndex (1,2,4),true,(201069/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(59797/500000)⟩] ++ state76
theorem checked77 : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step := [.regular ⟨.polynomial 13,[675,
    21,
    0,
    638,
    672],⟨areaIndex (4,5,7),true,(34539/250000)⟩⟩,
    .regular ⟨.polynomial 35,[69,
    642,
    664,
    24,
    662],⟨areaIndex (3,5,7),true,(113251/1000000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [43,
    702] ⟨areaIndex (0,2,3),true,(31579/200000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [36,
    679] ⟨areaIndex (1,2,3),true,(164259/1000000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    653] ⟨areaIndex (2,3,4),true,(91261/500000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [30,
    649] ⟨areaIndex (2,3,5),true,(167391/1000000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [30,
    648] ⟨areaIndex (2,3,6),true,(87073/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[721,
    680,
    704,
    720,
    49,
    13],⟨areaIndex (2,4,6),true,(102847/1000000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (2,4,6),true,(102847/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(87073/500000)⟩,
    ⟨areaIndex (2,3,5),true,(167391/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(91261/500000)⟩,
    ⟨areaIndex (1,2,3),true,(164259/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(31579/200000)⟩,
    ⟨areaIndex (3,5,7),true,(113251/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(34539/250000)⟩] ++ state77
theorem checked78 : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[722,
    681,
    705,
    721,
    17,
    9,
    656],⟨areaIndex (3,6,9),true,(23119/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[718,
    665,
    701,
    22,
    49,
    4,
    11],⟨areaIndex (3,4,6),true,(168581/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[719,
    666,
    702,
    23,
    48,
    668,
    9],⟨areaIndex (4,6,7),true,(13047/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[720,
    667,
    703,
    24,
    48,
    37,
    649],⟨areaIndex (4,6,8),true,(77417/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[721,
    668,
    704,
    25,
    48,
    27,
    66],⟨areaIndex (4,6,9),true,(7659/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[718,
    665,
    698,
    63,
    27,
    676,
    654],⟨areaIndex (3,7,9),true,(96761/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[705,
    26,
    702,
    706,
    731,
    48,
    47],⟨areaIndex (1,2,6),true,(38627/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[706,
    27,
    703,
    707,
    34,
    47,
    46],⟨areaIndex (1,3,6),true,(9263/62500)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (1,3,6),true,(9263/62500)⟩,
    ⟨areaIndex (1,2,6),true,(38627/250000)⟩,
    ⟨areaIndex (3,7,9),true,(96761/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(7659/50000)⟩,
    ⟨areaIndex (4,6,8),true,(77417/500000)⟩,
    ⟨areaIndex (4,6,7),true,(13047/100000)⟩,
    ⟨areaIndex (3,4,6),true,(168581/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(23119/200000)⟩] ++ state78
theorem checked79 : replayFast facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[707,
    28,
    704,
    708,
    728,
    46,
    43],⟨areaIndex (1,6,7),true,(75031/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[708,
    29,
    705,
    709,
    68,
    45,
    681],⟨areaIndex (1,6,9),true,(3883/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[694,
    658,
    682,
    19,
    37,
    718],⟨areaIndex (0,3,9),false,(88401/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[695,
    659,
    683,
    20,
    694,
    21,
    657],⟨areaIndex (4,5,9),true,(63281/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[694,
    659,
    691,
    693,
    684,
    654,
    24],⟨areaIndex (6,8,9),true,(23359/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[687,
    645,
    685,
    64,
    734,
    29,
    709],⟨areaIndex (0,6,9),true,(47057/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[671,
    656,
    662,
    670,
    41,
    737,
    40],⟨areaIndex (0,1,9),true,(162167/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[672,
    657,
    663,
    671,
    20,
    65,
    64],⟨areaIndex (0,2,9),true,(249769/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (0,2,9),true,(249769/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(162167/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(47057/500000)⟩,
    ⟨areaIndex (6,8,9),true,(23359/250000)⟩,
    ⟨areaIndex (4,5,9),true,(63281/500000)⟩,
    ⟨areaIndex (0,3,9),false,(88401/200000)⟩,
    ⟨areaIndex (1,6,9),true,(3883/31250)⟩,
    ⟨areaIndex (1,6,7),true,(75031/500000)⟩] ++ state79
theorem checked80 : replayFast facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[673,
    658,
    664,
    672,
    38,
    62,
    59],⟨areaIndex (0,7,9),true,(238547/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[674,
    659,
    665,
    673,
    19,
    30,
    50],⟨areaIndex (2,5,9),true,(100699/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[675,
    660,
    666,
    674,
    19,
    18,
    50],⟨areaIndex (2,6,9),true,(175983/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[676,
    661,
    667,
    675,
    674,
    666,
    39],⟨areaIndex (5,6,9),true,(94159/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[677,
    662,
    668,
    676,
    26,
    27,
    48],⟨areaIndex (5,7,9),true,(86869/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[673,
    33,
    669,
    672,
    25,
    63,
    62],⟨areaIndex (1,2,9),true,(46591/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[674,
    34,
    670,
    673,
    37,
    60,
    57],⟨areaIndex (1,7,9),true,(48981/250000)⟩⟩,
    .regular ⟨.polynomial 36,[728,
    44,
    23],⟨areaIndex (0,2,4),true,(295879/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (0,2,4),true,(295879/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(48981/250000)⟩,
    ⟨areaIndex (1,2,9),true,(46591/200000)⟩,
    ⟨areaIndex (5,7,9),true,(86869/500000)⟩,
    ⟨areaIndex (5,6,9),true,(94159/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(175983/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(100699/500000)⟩,
    ⟨areaIndex (0,7,9),true,(238547/1000000)⟩] ++ state80
theorem checked81 : replayFast facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step := [.regular ⟨.polynomial 19,[717,
    8,
    684],⟨areaIndex (0,2,8),true,(435769/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[730,
    44,
    23],⟨areaIndex (0,3,4),true,(359701/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[719,
    43,
    674],⟨areaIndex (0,3,8),true,(357743/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[732,
    43,
    24],⟨areaIndex (0,4,7),true,(326131/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[733,
    724,
    24],⟨areaIndex (0,4,8),true,(170417/500000)⟩⟩,
    .regular ⟨.polynomial 37,[734,
    15,
    24],⟨areaIndex (0,4,9),true,(170147/500000)⟩⟩,
    .regular ⟨.polynomial 23,[723,
    13,
    662],⟨areaIndex (0,7,8),true,(424547/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[710,
    24,
    695],⟨areaIndex (1,2,5),true,(85127/250000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (1,2,5),true,(85127/250000)⟩,
    ⟨areaIndex (0,7,8),true,(424547/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(170147/500000)⟩,
    ⟨areaIndex (0,4,8),true,(170417/500000)⟩,
    ⟨areaIndex (0,4,7),true,(326131/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(357743/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(359701/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(435769/1000000)⟩] ++ state81
theorem checked82 : replayFast facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step := [.regular ⟨.polynomial 25,[704,
    10,
    692],⟨areaIndex (1,2,8),true,(83791/200000)⟩⟩,
    .regular ⟨.polynomial 48,[712,
    25,
    688],⟨areaIndex (1,3,5),true,(5222/15625)⟩⟩,
    .regular ⟨.polynomial 49,[706,
    43,
    682],⟨areaIndex (1,3,8),true,(309399/1000000)⟩⟩,
    .regular ⟨.polynomial 50,[714,
    26,
    675],⟨areaIndex (1,5,7),true,(168031/500000)⟩⟩,
    .regular ⟨.polynomial 56,[715,
    60,
    56],⟨areaIndex (1,5,8),true,(328023/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[716,
    27,
    17],⟨areaIndex (1,5,9),true,(62283/200000)⟩⟩,
    .regular ⟨.polynomial 39,[710,
    15,
    670],⟨areaIndex (1,7,8),true,(95481/250000)⟩⟩,
    .regular ⟨.polynomial 40,[699,
    62,
    681],⟨areaIndex (2,4,8),true,(310073/1000000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (2,4,8),true,(310073/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(95481/250000)⟩,
    ⟨areaIndex (1,5,9),true,(62283/200000)⟩,
    ⟨areaIndex (1,5,8),true,(328023/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(168031/500000)⟩,
    ⟨areaIndex (1,3,8),true,(309399/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(5222/15625)⟩,
    ⟨areaIndex (1,2,8),true,(83791/200000)⟩] ++ state82
theorem checked83 : replayFast facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step := [.regular ⟨.polynomial 26,[700,
    22,
    52],⟨areaIndex (2,5,8),true,(77969/200000)⟩⟩,
    .regular ⟨.polynomial 27,[701,
    22,
    28],⟨areaIndex (2,6,8),true,(362419/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[690,
    693,
    54],⟨areaIndex (3,5,8),true,(281447/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[691,
    42,
    30],⟨areaIndex (3,6,8),true,(302031/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[686,
    62,
    676],⟨areaIndex (4,7,8),true,(310619/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[57,
    24,
    677],⟨areaIndex (5,7,8),true,(72437/200000)⟩⟩,
    .regular ⟨.polynomial 42,[771,
    20,
    769,
    51,
    764],⟨areaIndex (0,1,3),true,(100867/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[772,
    72,
    770,
    14,
    738],⟨areaIndex (0,1,8),true,(20013/100000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (0,1,8),true,(20013/100000)⟩,
    ⟨areaIndex (0,1,3),true,(100867/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(72437/200000)⟩,
    ⟨areaIndex (4,7,8),true,(310619/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(302031/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(281447/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(362419/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(77969/200000)⟩] ++ state83
theorem checked84 : replayFast facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step := [.regular ⟨.polynomial 6,[0,
    706,
    19,
    13,
    756],⟨areaIndex (1,4,8),true,(9893/40000)⟩⟩,
    .regular ⟨.polynomial 53,[1,
    5,
    745,
    14,
    757],⟨areaIndex (1,6,8),true,(13681/100000)⟩⟩,
    .regular ⟨.polynomial 29,[34,
    706,
    20,
    718,
    39],⟨areaIndex (2,4,9),true,(15519/125000)⟩⟩,
    .regular ⟨.polynomial 8,[56,
    700,
    24,
    722,
    720],⟨areaIndex (0,3,7),true,(32553/250000)⟩⟩,
    .regular ⟨.polynomial 43,[28,
    748,
    27,
    757,
    754],⟨areaIndex (0,2,6),true,(50043/500000)⟩⟩,
    .regular ⟨.polynomial 30,[753,
    11,
    749,
    717,
    768],⟨areaIndex (5,6,8),true,(49137/500000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    750,
    27,
    759,
    756],⟨areaIndex (0,3,6),true,(49071/500000)⟩⟩,
    .regular ⟨.polynomial 32,[25,
    49,
    38,
    711,
    44],⟨areaIndex (4,7,9),true,(62343/500000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (4,7,9),true,(62343/500000)⟩,
    ⟨areaIndex (0,3,6),true,(49071/500000)⟩,
    ⟨areaIndex (5,6,8),true,(49137/500000)⟩,
    ⟨areaIndex (0,2,6),true,(50043/500000)⟩,
    ⟨areaIndex (0,3,7),true,(32553/250000)⟩,
    ⟨areaIndex (2,4,9),true,(15519/125000)⟩,
    ⟨areaIndex (1,6,8),true,(13681/100000)⟩,
    ⟨areaIndex (1,4,8),true,(9893/40000)⟩] ++ state84
theorem checked85 : replayFast facts clauses state84 steps85 = some state85 := by decide +kernel

def steps86 : List Step := [.regular ⟨.polynomial 44,[26,
    704,
    749,
    712,
    697],⟨areaIndex (0,3,9),true,(34359/200000)⟩⟩,
    .regular ⟨.polynomial 33,[762,
    26,
    29,
    753,
    759],⟨areaIndex (0,6,7),true,(102689/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[62,
    707,
    23,
    729,
    727],⟨areaIndex (1,3,7),true,(119611/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[27,
    10,
    26,
    742,
    736],⟨areaIndex (1,2,4),true,(12569/62500)⟩⟩,
    .regular ⟨.polynomial 45,[28,
    706,
    743,
    19,
    737],⟨areaIndex (2,4,5),true,(140433/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[24,
    721,
    733,
    20,
    749],⟨areaIndex (5,8,9),true,(47757/500000)⟩⟩,
    .regular ⟨.polynomial 54,[28,
    720,
    27,
    72,
    714],⟨areaIndex (1,3,4),true,(57391/250000)⟩⟩,
    .regular ⟨.polynomial 55,[0,
    709,
    746,
    721,
    743],⟨areaIndex (3,4,5),true,(131427/1000000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (3,4,5),true,(131427/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(57391/250000)⟩,
    ⟨areaIndex (5,8,9),true,(47757/500000)⟩,
    ⟨areaIndex (2,4,5),true,(140433/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(12569/62500)⟩,
    ⟨areaIndex (1,3,7),true,(119611/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(102689/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(34359/200000)⟩] ++ state85
theorem checked86 : replayFast facts clauses state85 steps86 = some state86 := by decide +kernel

def steps87 : List Step := [.regular ⟨.polynomial 46,[26,
    712,
    736,
    715,
    699],⟨areaIndex (1,3,9),true,(12341/100000)⟩⟩,
    .regular ⟨.polynomial 12,[748,
    26,
    16,
    29,
    742],⟨areaIndex (1,4,7),true,(189673/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[749,
    21,
    0,
    712,
    746],⟨areaIndex (4,5,7),true,(691/5000)⟩⟩,
    .regular ⟨.polynomial 35,[69,
    716,
    738,
    24,
    736],⟨areaIndex (3,5,7),true,(113343/1000000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [43,
    776] ⟨areaIndex (0,2,3),true,(19747/125000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [36,
    753] ⟨areaIndex (1,2,3),true,(82141/500000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    727] ⟨areaIndex (2,3,4),true,(913/5000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [30,
    723] ⟨areaIndex (2,3,5),true,(4189/25000)⟩]
def state87 : List Endpoint := [⟨areaIndex (2,3,5),true,(4189/25000)⟩,
    ⟨areaIndex (2,3,4),true,(913/5000)⟩,
    ⟨areaIndex (1,2,3),true,(82141/500000)⟩,
    ⟨areaIndex (0,2,3),true,(19747/125000)⟩,
    ⟨areaIndex (3,5,7),true,(113343/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(691/5000)⟩,
    ⟨areaIndex (1,4,7),true,(189673/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(12341/100000)⟩] ++ state86
theorem checked87 : replayFast facts clauses state86 steps87 = some state87 := by decide +kernel

def steps88 : List Step := [.support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [30,
    722] ⟨areaIndex (2,3,6),true,(43553/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[795,
    754,
    778,
    794,
    49,
    13],⟨areaIndex (2,4,6),true,(102889/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[796,
    755,
    779,
    795,
    17,
    9,
    730],⟨areaIndex (3,6,9),true,(14451/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[792,
    739,
    775,
    22,
    49,
    4,
    11],⟨areaIndex (3,4,6),true,(5269/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[793,
    740,
    776,
    23,
    48,
    742,
    9],⟨areaIndex (4,6,7),true,(13049/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[794,
    741,
    777,
    24,
    48,
    37,
    723],⟨areaIndex (4,6,8),true,(154857/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[795,
    742,
    778,
    25,
    48,
    27,
    66],⟨areaIndex (4,6,9),true,(30651/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[792,
    739,
    772,
    63,
    27,
    750,
    728],⟨areaIndex (3,7,9),true,(96767/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (3,7,9),true,(96767/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(30651/200000)⟩,
    ⟨areaIndex (4,6,8),true,(154857/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(13049/100000)⟩,
    ⟨areaIndex (3,4,6),true,(5269/31250)⟩,
    ⟨areaIndex (3,6,9),true,(14451/125000)⟩,
    ⟨areaIndex (2,4,6),true,(102889/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(43553/250000)⟩] ++ state87
theorem checked88 : replayFast facts clauses state87 steps88 = some state88 := by decide +kernel

def steps89 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[779,
    26,
    776,
    780,
    805,
    48,
    47],⟨areaIndex (1,2,6),true,(154517/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[780,
    27,
    777,
    781,
    34,
    47,
    46],⟨areaIndex (1,3,6),true,(148267/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[781,
    28,
    778,
    782,
    802,
    46,
    43],⟨areaIndex (1,6,7),true,(150067/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[782,
    29,
    779,
    783,
    68,
    45,
    755],⟨areaIndex (1,6,9),true,(12427/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[768,
    732,
    756,
    19,
    37,
    792],⟨areaIndex (0,3,9),false,(110499/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[769,
    733,
    757,
    20,
    768,
    21,
    731],⟨areaIndex (4,5,9),true,(126563/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[768,
    733,
    765,
    767,
    758,
    728,
    24],⟨areaIndex (6,8,9),true,(11681/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[761,
    719,
    759,
    64,
    808,
    29,
    783],⟨areaIndex (0,6,9),true,(94117/1000000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (0,6,9),true,(94117/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(11681/125000)⟩,
    ⟨areaIndex (4,5,9),true,(126563/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(110499/250000)⟩,
    ⟨areaIndex (1,6,9),true,(12427/100000)⟩,
    ⟨areaIndex (1,6,7),true,(150067/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(148267/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(154517/1000000)⟩] ++ state88
theorem checked89 : replayFast facts clauses state88 steps89 = some state89 := by decide +kernel

def steps90 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[745,
    730,
    736,
    744,
    41,
    811,
    40],⟨areaIndex (0,1,9),true,(5069/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[746,
    731,
    737,
    745,
    20,
    65,
    64],⟨areaIndex (0,2,9),true,(2499/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[747,
    732,
    738,
    746,
    38,
    62,
    59],⟨areaIndex (0,7,9),true,(238623/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[748,
    733,
    739,
    747,
    19,
    30,
    50],⟨areaIndex (2,5,9),true,(40317/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[749,
    734,
    740,
    748,
    19,
    18,
    50],⟨areaIndex (2,6,9),true,(176051/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[750,
    735,
    741,
    749,
    748,
    740,
    39],⟨areaIndex (5,6,9),true,(47083/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[751,
    736,
    742,
    750,
    26,
    27,
    48],⟨areaIndex (5,7,9),true,(173867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[747,
    33,
    743,
    746,
    25,
    63,
    62],⟨areaIndex (1,2,9),true,(232983/1000000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (1,2,9),true,(232983/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(173867/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(47083/500000)⟩,
    ⟨areaIndex (2,6,9),true,(176051/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(40317/200000)⟩,
    ⟨areaIndex (0,7,9),true,(238623/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(2499/10000)⟩,
    ⟨areaIndex (0,1,9),true,(5069/31250)⟩] ++ state89
theorem checked90 : replayFast facts clauses state89 steps90 = some state90 := by decide +kernel

def steps91 : List Step := [.regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[748,
    34,
    744,
    747,
    37,
    60,
    57],⟨areaIndex (1,7,9),true,(24493/125000)⟩⟩,
    .regular ⟨.polynomial 36,[802,
    44,
    23],⟨areaIndex (0,2,4),true,(11839/40000)⟩⟩,
    .regular ⟨.polynomial 19,[791,
    8,
    758],⟨areaIndex (0,2,8),true,(4359/10000)⟩⟩,
    .regular ⟨.polynomial 20,[804,
    44,
    23],⟨areaIndex (0,3,4),true,(1439/4000)⟩⟩,
    .regular ⟨.polynomial 47,[793,
    43,
    748],⟨areaIndex (0,3,8),true,(71559/200000)⟩⟩,
    .regular ⟨.polynomial 21,[806,
    43,
    24],⟨areaIndex (0,4,7),true,(326179/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[807,
    798,
    24],⟨areaIndex (0,4,8),true,(340857/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[808,
    15,
    24],⟨areaIndex (0,4,9),true,(85093/250000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (0,4,9),true,(85093/250000)⟩,
    ⟨areaIndex (0,4,8),true,(340857/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(326179/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(71559/200000)⟩,
    ⟨areaIndex (0,3,4),true,(1439/4000)⟩,
    ⟨areaIndex (0,2,8),true,(4359/10000)⟩,
    ⟨areaIndex (0,2,4),true,(11839/40000)⟩,
    ⟨areaIndex (1,7,9),true,(24493/125000)⟩] ++ state90
theorem checked91 : replayFast facts clauses state90 steps91 = some state91 := by decide +kernel

def steps92 : List Step := [.regular ⟨.polynomial 23,[797,
    13,
    736],⟨areaIndex (0,7,8),true,(424623/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[784,
    24,
    769],⟨areaIndex (1,2,5),true,(340517/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[778,
    10,
    766],⟨areaIndex (1,2,8),true,(418983/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[786,
    25,
    762],⟨areaIndex (1,3,5),true,(334267/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[780,
    43,
    756],⟨areaIndex (1,3,8),true,(30941/100000)⟩⟩,
    .regular ⟨.polynomial 50,[788,
    26,
    749],⟨areaIndex (1,5,7),true,(336067/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[789,
    60,
    56],⟨areaIndex (1,5,8),true,(82021/250000)⟩⟩,
    .regular ⟨.polynomial 38,[790,
    27,
    17],⟨areaIndex (1,5,9),true,(77859/250000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (1,5,9),true,(77859/250000)⟩,
    ⟨areaIndex (1,5,8),true,(82021/250000)⟩,
    ⟨areaIndex (1,5,7),true,(336067/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(30941/100000)⟩,
    ⟨areaIndex (1,3,5),true,(334267/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(418983/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(340517/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(424623/1000000)⟩] ++ state91
theorem checked92 : replayFast facts clauses state91 steps92 = some state92 := by decide +kernel

def steps93 : List Step := [.regular ⟨.polynomial 39,[784,
    15,
    744],⟨areaIndex (1,7,8),true,(47743/125000)⟩⟩,
    .regular ⟨.polynomial 40,[773,
    62,
    755],⟨areaIndex (2,4,8),true,(38769/125000)⟩⟩,
    .regular ⟨.polynomial 26,[774,
    22,
    52],⟨areaIndex (2,5,8),true,(390099/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[775,
    22,
    28],⟨areaIndex (2,6,8),true,(362499/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[764,
    767,
    54],⟨areaIndex (3,5,8),true,(140757/500000)⟩⟩,
    .regular ⟨.polynomial 51,[765,
    42,
    30],⟨areaIndex (3,6,8),true,(37757/125000)⟩⟩,
    .regular ⟨.polynomial 41,[760,
    62,
    750],⟨areaIndex (4,7,8),true,(155343/500000)⟩⟩,
    .regular ⟨.polynomial 28,[57,
    24,
    751],⟨areaIndex (5,7,8),true,(362381/1000000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (5,7,8),true,(362381/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(155343/500000)⟩,
    ⟨areaIndex (3,6,8),true,(37757/125000)⟩,
    ⟨areaIndex (3,5,8),true,(140757/500000)⟩,
    ⟨areaIndex (2,6,8),true,(362499/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(390099/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(38769/125000)⟩,
    ⟨areaIndex (1,7,8),true,(47743/125000)⟩] ++ state92
theorem checked93 : replayFast facts clauses state92 steps93 = some state93 := by decide +kernel

def steps94 : List Step := [.regular ⟨.polynomial 42,[845,
    20,
    843,
    51,
    838],⟨areaIndex (0,1,3),true,(50451/500000)⟩⟩,
    .regular ⟨.polynomial 52,[846,
    72,
    844,
    14,
    812],⟨areaIndex (0,1,8),true,(200147/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    780,
    19,
    13,
    830],⟨areaIndex (1,4,8),true,(61837/250000)⟩⟩,
    .regular ⟨.polynomial 53,[1,
    5,
    819,
    14,
    831],⟨areaIndex (1,6,8),true,(34207/250000)⟩⟩,
    .regular ⟨.polynomial 29,[34,
    780,
    20,
    792,
    39],⟨areaIndex (2,4,9),true,(62099/500000)⟩⟩,
    .regular ⟨.polynomial 8,[56,
    774,
    24,
    796,
    794],⟨areaIndex (0,3,7),true,(65123/500000)⟩⟩,
    .regular ⟨.polynomial 43,[28,
    822,
    27,
    831,
    828],⟨areaIndex (0,2,6),true,(100117/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[827,
    11,
    823,
    791,
    842],⟨areaIndex (5,6,8),true,(98291/1000000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (5,6,8),true,(98291/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(100117/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(65123/500000)⟩,
    ⟨areaIndex (2,4,9),true,(62099/500000)⟩,
    ⟨areaIndex (1,6,8),true,(34207/250000)⟩,
    ⟨areaIndex (1,4,8),true,(61837/250000)⟩,
    ⟨areaIndex (0,1,8),true,(200147/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(50451/500000)⟩] ++ state93
theorem checked94 : replayFast facts clauses state93 steps94 = some state94 := by decide +kernel

def steps95 : List Step := [.regular ⟨.polynomial 31,[28,
    824,
    27,
    833,
    830],⟨areaIndex (0,3,6),true,(24539/250000)⟩⟩,
    .regular ⟨.polynomial 32,[25,
    49,
    38,
    785,
    44],⟨areaIndex (4,7,9),true,(62363/500000)⟩⟩,
    .regular ⟨.polynomial 44,[26,
    778,
    823,
    786,
    771],⟨areaIndex (0,3,9),true,(85913/500000)⟩⟩,
    .regular ⟨.polynomial 33,[836,
    26,
    29,
    827,
    833],⟨areaIndex (0,6,7),true,(51353/500000)⟩⟩,
    .regular ⟨.polynomial 34,[62,
    781,
    23,
    803,
    801],⟨areaIndex (1,3,7),true,(5981/50000)⟩⟩,
    .regular ⟨.polynomial 10,[27,
    10,
    26,
    816,
    810],⟨areaIndex (1,2,4),true,(100561/500000)⟩⟩,
    .regular ⟨.polynomial 45,[28,
    780,
    817,
    19,
    811],⟨areaIndex (2,4,5),true,(28101/200000)⟩⟩,
    .regular ⟨.polynomial 57,[24,
    795,
    807,
    20,
    823],⟨areaIndex (5,8,9),true,(19111/200000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (5,8,9),true,(19111/200000)⟩,
    ⟨areaIndex (2,4,5),true,(28101/200000)⟩,
    ⟨areaIndex (1,2,4),true,(100561/500000)⟩,
    ⟨areaIndex (1,3,7),true,(5981/50000)⟩,
    ⟨areaIndex (0,6,7),true,(51353/500000)⟩,
    ⟨areaIndex (0,3,9),true,(85913/500000)⟩,
    ⟨areaIndex (4,7,9),true,(62363/500000)⟩,
    ⟨areaIndex (0,3,6),true,(24539/250000)⟩] ++ state94
theorem checked95 : replayFast facts clauses state94 steps95 = some state95 := by decide +kernel

def steps96 : List Step := [.regular ⟨.polynomial 54,[28,
    794,
    27,
    72,
    788],⟨areaIndex (1,3,4),true,(229599/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[0,
    783,
    820,
    795,
    817],⟨areaIndex (3,4,5),true,(131431/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[26,
    786,
    810,
    789,
    773],⟨areaIndex (1,3,9),true,(15427/125000)⟩⟩,
    .regular ⟨.polynomial 12,[822,
    26,
    16,
    29,
    816],⟨areaIndex (1,4,7),true,(189687/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[823,
    21,
    0,
    786,
    820],⟨areaIndex (4,5,7),true,(138227/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[69,
    790,
    812,
    24,
    810],⟨areaIndex (3,5,7),true,(113403/1000000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [43,
    850] ⟨areaIndex (0,2,3),true,(19753/125000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [36,
    827] ⟨areaIndex (1,2,3),true,(164293/1000000)⟩]
def state96 : List Endpoint := [⟨areaIndex (1,2,3),true,(164293/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(19753/125000)⟩,
    ⟨areaIndex (3,5,7),true,(113403/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(138227/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(189687/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(15427/125000)⟩,
    ⟨areaIndex (3,4,5),true,(131431/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(229599/1000000)⟩] ++ state95
theorem checked96 : replayFast facts clauses state95 steps96 = some state96 := by decide +kernel

def steps97 : List Step := [.support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    801] ⟨areaIndex (2,3,4),true,(182647/1000000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [30,
    797] ⟨areaIndex (2,3,5),true,(16767/100000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [30,
    796] ⟨areaIndex (2,3,6),true,(174251/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[869,
    828,
    852,
    868,
    49,
    13],⟨areaIndex (2,4,6),true,(1608/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[870,
    829,
    853,
    869,
    17,
    9,
    804],⟨areaIndex (3,6,9),true,(3613/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[866,
    813,
    849,
    22,
    49,
    4,
    11],⟨areaIndex (3,4,6),true,(168623/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[867,
    814,
    850,
    23,
    48,
    816,
    9],⟨areaIndex (4,6,7),true,(130503/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[868,
    815,
    851,
    24,
    48,
    37,
    797],⟨areaIndex (4,6,8),true,(15487/100000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (4,6,8),true,(15487/100000)⟩,
    ⟨areaIndex (4,6,7),true,(130503/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(168623/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(3613/31250)⟩,
    ⟨areaIndex (2,4,6),true,(1608/15625)⟩,
    ⟨areaIndex (2,3,6),true,(174251/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(16767/100000)⟩,
    ⟨areaIndex (2,3,4),true,(182647/1000000)⟩] ++ state96
theorem checked97 : replayFast facts clauses state96 steps97 = some state97 := by decide +kernel

def steps98 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[869,
    816,
    852,
    25,
    48,
    27,
    66],⟨areaIndex (4,6,9),true,(153299/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[866,
    813,
    846,
    63,
    27,
    824,
    802],⟨areaIndex (3,7,9),true,(9677/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[853,
    26,
    850,
    854,
    879,
    48,
    47],⟨areaIndex (1,2,6),true,(3863/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[854,
    27,
    851,
    855,
    34,
    47,
    46],⟨areaIndex (1,3,6),true,(74151/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[855,
    28,
    852,
    856,
    876,
    46,
    43],⟨areaIndex (1,6,7),true,(15007/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[856,
    29,
    853,
    857,
    68,
    45,
    829],⟨areaIndex (1,6,9),true,(62139/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[842,
    806,
    830,
    19,
    37,
    866],⟨areaIndex (0,3,9),false,(441991/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[843,
    807,
    831,
    20,
    842,
    21,
    805],⟨areaIndex (4,5,9),true,(31641/250000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (4,5,9),true,(31641/250000)⟩,
    ⟨areaIndex (0,3,9),false,(441991/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(62139/500000)⟩,
    ⟨areaIndex (1,6,7),true,(15007/100000)⟩,
    ⟨areaIndex (1,3,6),true,(74151/500000)⟩,
    ⟨areaIndex (1,2,6),true,(3863/25000)⟩,
    ⟨areaIndex (3,7,9),true,(9677/100000)⟩,
    ⟨areaIndex (4,6,9),true,(153299/1000000)⟩] ++ state97
theorem checked98 : replayFast facts clauses state97 steps98 = some state98 := by decide +kernel

def steps99 : List Step := [.regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[842,
    807,
    839,
    841,
    832,
    802,
    24],⟨areaIndex (6,8,9),true,(18691/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[835,
    793,
    833,
    64,
    882,
    29,
    857],⟨areaIndex (0,6,9),true,(94119/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[819,
    804,
    810,
    818,
    41,
    885,
    40],⟨areaIndex (0,1,9),true,(162231/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[820,
    805,
    811,
    819,
    20,
    65,
    64],⟨areaIndex (0,2,9),true,(249977/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[821,
    806,
    812,
    820,
    38,
    62,
    59],⟨areaIndex (0,7,9),true,(23867/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[822,
    807,
    813,
    821,
    19,
    30,
    50],⟨areaIndex (2,5,9),true,(40341/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[823,
    808,
    814,
    822,
    19,
    18,
    50],⟨areaIndex (2,6,9),true,(176091/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[824,
    809,
    815,
    823,
    822,
    814,
    39],⟨areaIndex (5,6,9),true,(9417/100000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (5,6,9),true,(9417/100000)⟩,
    ⟨areaIndex (2,6,9),true,(176091/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(40341/200000)⟩,
    ⟨areaIndex (0,7,9),true,(23867/100000)⟩,
    ⟨areaIndex (0,2,9),true,(249977/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(162231/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(94119/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(18691/200000)⟩] ++ state98
theorem checked99 : replayFast facts clauses state98 steps99 = some state99 := by decide +kernel

def steps100 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[825,
    810,
    816,
    824,
    26,
    27,
    48],⟨areaIndex (5,7,9),true,(173949/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[821,
    33,
    817,
    820,
    25,
    63,
    62],⟨areaIndex (1,2,9),true,(58249/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[822,
    34,
    818,
    821,
    37,
    60,
    57],⟨areaIndex (1,7,9),true,(97977/500000)⟩⟩,
    .regular ⟨.polynomial 36,[876,
    44,
    23],⟨areaIndex (0,2,4),true,(296029/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[865,
    8,
    832],⟨areaIndex (0,2,8),true,(435977/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[878,
    44,
    23],⟨areaIndex (0,3,4),true,(359779/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[867,
    43,
    822],⟨areaIndex (0,3,8),true,(178913/500000)⟩⟩,
    .regular ⟨.polynomial 21,[880,
    43,
    24],⟨areaIndex (0,4,7),true,(326209/1000000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (0,4,7),true,(326209/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(178913/500000)⟩,
    ⟨areaIndex (0,3,4),true,(359779/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(435977/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(296029/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(97977/500000)⟩,
    ⟨areaIndex (1,2,9),true,(58249/250000)⟩,
    ⟨areaIndex (5,7,9),true,(173949/1000000)⟩] ++ state99
theorem checked100 : replayFast facts clauses state99 steps100 = some state100 := by decide +kernel

def steps101 : List Step := [.regular ⟨.polynomial 22,[881,
    872,
    24],⟨areaIndex (0,4,8),true,(34087/100000)⟩⟩,
    .regular ⟨.polynomial 37,[882,
    15,
    24],⟨areaIndex (0,4,9),true,(170209/500000)⟩⟩,
    .regular ⟨.polynomial 23,[871,
    13,
    810],⟨areaIndex (0,7,8),true,(42467/100000)⟩⟩,
    .regular ⟨.polynomial 24,[858,
    24,
    843],⟨areaIndex (1,2,5),true,(8513/25000)⟩⟩,
    .regular ⟨.polynomial 25,[852,
    10,
    840],⟨areaIndex (1,2,8),true,(104749/250000)⟩⟩,
    .regular ⟨.polynomial 48,[860,
    25,
    836],⟨areaIndex (1,3,5),true,(167151/500000)⟩⟩,
    .regular ⟨.polynomial 49,[854,
    43,
    830],⟨areaIndex (1,3,8),true,(38677/125000)⟩⟩,
    .regular ⟨.polynomial 50,[862,
    26,
    823],⟨areaIndex (1,5,7),true,(33607/100000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (1,5,7),true,(33607/100000)⟩,
    ⟨areaIndex (1,3,8),true,(38677/125000)⟩,
    ⟨areaIndex (1,3,5),true,(167151/500000)⟩,
    ⟨areaIndex (1,2,8),true,(104749/250000)⟩,
    ⟨areaIndex (1,2,5),true,(8513/25000)⟩,
    ⟨areaIndex (0,7,8),true,(42467/100000)⟩,
    ⟨areaIndex (0,4,9),true,(170209/500000)⟩,
    ⟨areaIndex (0,4,8),true,(34087/100000)⟩] ++ state100
theorem checked101 : replayFast facts clauses state100 steps101 = some state101 := by decide +kernel

def steps102 : List Step := [.regular ⟨.polynomial 56,[863,
    60,
    56],⟨areaIndex (1,5,8),true,(328119/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[864,
    27,
    17],⟨areaIndex (1,5,9),true,(38931/125000)⟩⟩,
    .regular ⟨.polynomial 39,[858,
    15,
    818],⟨areaIndex (1,7,8),true,(190977/500000)⟩⟩,
    .regular ⟨.polynomial 40,[847,
    62,
    829],⟨areaIndex (2,4,8),true,(155099/500000)⟩⟩,
    .regular ⟨.polynomial 26,[848,
    22,
    52],⟨areaIndex (2,5,8),true,(19513/50000)⟩⟩,
    .regular ⟨.polynomial 27,[849,
    22,
    28],⟨areaIndex (2,6,8),true,(181273/500000)⟩⟩,
    .regular ⟨.polynomial 58,[838,
    841,
    54],⟨areaIndex (3,5,8),true,(56311/200000)⟩⟩,
    .regular ⟨.polynomial 51,[839,
    42,
    30],⟨areaIndex (3,6,8),true,(302071/1000000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (3,6,8),true,(302071/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(56311/200000)⟩,
    ⟨areaIndex (2,6,8),true,(181273/500000)⟩,
    ⟨areaIndex (2,5,8),true,(19513/50000)⟩,
    ⟨areaIndex (2,4,8),true,(155099/500000)⟩,
    ⟨areaIndex (1,7,8),true,(190977/500000)⟩,
    ⟨areaIndex (1,5,9),true,(38931/125000)⟩,
    ⟨areaIndex (1,5,8),true,(328119/1000000)⟩] ++ state101
theorem checked102 : replayFast facts clauses state101 steps102 = some state102 := by decide +kernel

def steps103 : List Step := [.regular ⟨.polynomial 41,[834,
    62,
    824],⟨areaIndex (4,7,8),true,(155363/500000)⟩⟩,
    .regular ⟨.polynomial 28,[57,
    24,
    825],⟨areaIndex (5,7,8),true,(45313/125000)⟩⟩,
    .regular ⟨.polynomial 42,[919,
    20,
    917,
    51,
    912],⟨areaIndex (0,1,3),true,(100923/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[920,
    72,
    918,
    14,
    886],⟨areaIndex (0,1,8),true,(40031/200000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    854,
    19,
    13,
    904],⟨areaIndex (1,4,8),true,(247361/1000000)⟩⟩,
    .regular ⟨.polynomial 53,[1,
    5,
    893,
    14,
    905],⟨areaIndex (1,6,8),true,(136837/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[34,
    854,
    20,
    866,
    39],⟨areaIndex (2,4,9),true,(4969/40000)⟩⟩,
    .regular ⟨.polynomial 8,[56,
    848,
    24,
    870,
    868],⟨areaIndex (0,3,7),true,(65133/500000)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (0,3,7),true,(65133/500000)⟩,
    ⟨areaIndex (2,4,9),true,(4969/40000)⟩,
    ⟨areaIndex (1,6,8),true,(136837/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(247361/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(40031/200000)⟩,
    ⟨areaIndex (0,1,3),true,(100923/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(45313/125000)⟩,
    ⟨areaIndex (4,7,8),true,(155363/500000)⟩] ++ state102
theorem checked103 : replayFast facts clauses state102 steps103 = some state103 := by decide +kernel

def steps104 : List Step := [.regular ⟨.polynomial 43,[28,
    896,
    27,
    905,
    902],⟨areaIndex (0,2,6),true,(50067/500000)⟩⟩,
    .regular ⟨.polynomial 30,[901,
    11,
    897,
    865,
    916],⟨areaIndex (5,6,8),true,(98301/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    898,
    27,
    907,
    904],⟨areaIndex (0,3,6),true,(19633/200000)⟩⟩,
    .regular ⟨.polynomial 32,[25,
    49,
    38,
    859,
    44],⟨areaIndex (4,7,9),true,(499/4000)⟩⟩,
    .regular ⟨.polynomial 44,[26,
    852,
    897,
    860,
    845],⟨areaIndex (0,3,9),true,(42961/250000)⟩⟩,
    .regular ⟨.polynomial 33,[910,
    26,
    29,
    901,
    907],⟨areaIndex (0,6,7),true,(25679/250000)⟩⟩,
    .regular ⟨.polynomial 34,[62,
    855,
    23,
    877,
    875],⟨areaIndex (1,3,7),true,(14953/125000)⟩⟩,
    .regular ⟨.polynomial 10,[27,
    10,
    26,
    890,
    884],⟨areaIndex (1,2,4),true,(201131/1000000)⟩⟩]
def state104 : List Endpoint := [⟨areaIndex (1,2,4),true,(201131/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(14953/125000)⟩,
    ⟨areaIndex (0,6,7),true,(25679/250000)⟩,
    ⟨areaIndex (0,3,9),true,(42961/250000)⟩,
    ⟨areaIndex (4,7,9),true,(499/4000)⟩,
    ⟨areaIndex (0,3,6),true,(19633/200000)⟩,
    ⟨areaIndex (5,6,8),true,(98301/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(50067/500000)⟩] ++ state103
theorem checked104 : replayFast facts clauses state103 steps104 = some state104 := by decide +kernel

def steps105 : List Step := [.regular ⟨.polynomial 45,[28,
    854,
    891,
    19,
    885],⟨areaIndex (2,4,5),true,(2811/20000)⟩⟩,
    .regular ⟨.polynomial 57,[24,
    869,
    881,
    20,
    897],⟨areaIndex (5,8,9),true,(47791/500000)⟩⟩,
    .regular ⟨.polynomial 54,[28,
    868,
    27,
    72,
    862],⟨areaIndex (1,3,4),true,(229619/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[0,
    857,
    894,
    869,
    891],⟨areaIndex (3,4,5),true,(65717/500000)⟩⟩,
    .regular ⟨.polynomial 46,[26,
    860,
    884,
    863,
    847],⟨areaIndex (1,3,9),true,(6171/50000)⟩⟩,
    .regular ⟨.polynomial 12,[896,
    26,
    16,
    29,
    890],⟨areaIndex (1,4,7),true,(37939/200000)⟩⟩,
    .regular ⟨.polynomial 13,[897,
    21,
    0,
    860,
    894],⟨areaIndex (4,5,7),true,(69121/500000)⟩⟩,
    .regular ⟨.polynomial 35,[69,
    864,
    886,
    24,
    884],⟨areaIndex (3,5,7),true,(113441/1000000)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (3,5,7),true,(113441/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(69121/500000)⟩,
    ⟨areaIndex (1,4,7),true,(37939/200000)⟩,
    ⟨areaIndex (1,3,9),true,(6171/50000)⟩,
    ⟨areaIndex (3,4,5),true,(65717/500000)⟩,
    ⟨areaIndex (1,3,4),true,(229619/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(47791/500000)⟩,
    ⟨areaIndex (2,4,5),true,(2811/20000)⟩] ++ state104
theorem checked105 : replayFast facts clauses state104 steps105 = some state105 := by decide +kernel

def steps106 : List Step := [.support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [43,
    924] ⟨areaIndex (0,2,3),true,(39513/250000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [36,
    901] ⟨areaIndex (1,2,3),true,(82149/500000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    875] ⟨areaIndex (2,3,4),true,(91337/500000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [30,
    871] ⟨areaIndex (2,3,5),true,(167739/1000000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [30,
    870] ⟨areaIndex (2,3,6),true,(174273/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[943,
    902,
    926,
    942,
    49,
    13],⟨areaIndex (2,4,6),true,(4117/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[944,
    903,
    927,
    943,
    17,
    9,
    878],⟨areaIndex (3,6,9),true,(5781/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[940,
    887,
    923,
    22,
    49,
    4,
    11],⟨areaIndex (3,4,6),true,(168633/1000000)⟩⟩]
def state106 : List Endpoint := [⟨areaIndex (3,4,6),true,(168633/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(5781/50000)⟩,
    ⟨areaIndex (2,4,6),true,(4117/40000)⟩,
    ⟨areaIndex (2,3,6),true,(174273/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(167739/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(91337/500000)⟩,
    ⟨areaIndex (1,2,3),true,(82149/500000)⟩,
    ⟨areaIndex (0,2,3),true,(39513/250000)⟩] ++ state105
theorem checked106 : replayFast facts clauses state105 steps106 = some state106 := by decide +kernel

def steps107 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[941,
    888,
    924,
    23,
    48,
    890,
    9],⟨areaIndex (4,6,7),true,(13051/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[942,
    889,
    925,
    24,
    48,
    37,
    871],⟨areaIndex (4,6,8),true,(77439/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[943,
    890,
    926,
    25,
    48,
    27,
    66],⟨areaIndex (4,6,9),true,(6133/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[940,
    887,
    920,
    63,
    27,
    898,
    876],⟨areaIndex (3,7,9),true,(24193/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[927,
    26,
    924,
    928,
    953,
    48,
    47],⟨areaIndex (1,2,6),true,(77261/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[928,
    27,
    925,
    929,
    34,
    47,
    46],⟨areaIndex (1,3,6),true,(148323/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[929,
    28,
    926,
    930,
    950,
    46,
    43],⟨areaIndex (1,6,7),true,(150071/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[930,
    29,
    927,
    931,
    68,
    45,
    903],⟨areaIndex (1,6,9),true,(124283/1000000)⟩⟩]
def state107 : List Endpoint := [⟨areaIndex (1,6,9),true,(124283/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(150071/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(148323/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(77261/500000)⟩,
    ⟨areaIndex (3,7,9),true,(24193/250000)⟩,
    ⟨areaIndex (4,6,9),true,(6133/40000)⟩,
    ⟨areaIndex (4,6,8),true,(77439/500000)⟩,
    ⟨areaIndex (4,6,7),true,(13051/100000)⟩] ++ state106
theorem checked107 : replayFast facts clauses state106 steps107 = some state107 := by decide +kernel

def steps108 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),9,1,3,true⟩,[920,
    892,
    904,
    62,
    14,
    916],⟨areaIndex (1,3,9),false,(434517/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[917,
    881,
    905,
    20,
    38,
    941],⟨areaIndex (0,3,9),false,(441987/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[916,
    881,
    913,
    915,
    906,
    876,
    24],⟨areaIndex (6,8,9),true,(4673/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[909,
    867,
    907,
    64,
    956,
    29,
    931],⟨areaIndex (0,6,9),true,(2353/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[893,
    878,
    884,
    892,
    41,
    959,
    40],⟨areaIndex (0,1,9),true,(32449/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[894,
    879,
    885,
    893,
    20,
    65,
    64],⟨areaIndex (0,2,9),true,(125011/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[895,
    880,
    886,
    894,
    38,
    62,
    59],⟨areaIndex (0,7,9),true,(119349/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[896,
    881,
    887,
    895,
    19,
    30,
    50],⟨areaIndex (2,5,9),true,(201781/1000000)⟩⟩]
def state108 : List Endpoint := [⟨areaIndex (2,5,9),true,(201781/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(119349/500000)⟩,
    ⟨areaIndex (0,2,9),true,(125011/500000)⟩,
    ⟨areaIndex (0,1,9),true,(32449/200000)⟩,
    ⟨areaIndex (0,6,9),true,(2353/25000)⟩,
    ⟨areaIndex (6,8,9),true,(4673/50000)⟩,
    ⟨areaIndex (0,3,9),false,(441987/1000000)⟩,
    ⟨areaIndex (1,3,9),false,(434517/1000000)⟩] ++ state107
theorem checked108 : replayFast facts clauses state107 steps108 = some state108 := by decide +kernel

def steps109 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[897,
    882,
    888,
    896,
    19,
    18,
    50],⟨areaIndex (2,6,9),true,(176113/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[898,
    883,
    889,
    897,
    896,
    888,
    39],⟨areaIndex (5,6,9),true,(23543/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[899,
    884,
    890,
    898,
    26,
    27,
    48],⟨areaIndex (5,7,9),true,(174001/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[895,
    33,
    891,
    894,
    25,
    63,
    62],⟨areaIndex (1,2,9),true,(116501/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[896,
    34,
    892,
    895,
    37,
    60,
    57],⟨areaIndex (1,7,9),true,(97979/500000)⟩⟩,
    .regular ⟨.polynomial 36,[950,
    44,
    23],⟨areaIndex (0,2,4),true,(296059/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[939,
    8,
    906],⟨areaIndex (0,2,8),true,(218011/500000)⟩⟩,
    .regular ⟨.polynomial 20,[952,
    44,
    23],⟨areaIndex (0,3,4),true,(179899/500000)⟩⟩]
def state109 : List Endpoint := [⟨areaIndex (0,3,4),true,(179899/500000)⟩,
    ⟨areaIndex (0,2,8),true,(218011/500000)⟩,
    ⟨areaIndex (0,2,4),true,(296059/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(97979/500000)⟩,
    ⟨areaIndex (1,2,9),true,(116501/500000)⟩,
    ⟨areaIndex (5,7,9),true,(174001/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(23543/250000)⟩,
    ⟨areaIndex (2,6,9),true,(176113/1000000)⟩] ++ state108
theorem checked109 : replayFast facts clauses state108 steps109 = some state109 := by decide +kernel

def steps110 : List Step := [.regular ⟨.polynomial 47,[941,
    43,
    896],⟨areaIndex (0,3,8),true,(89461/250000)⟩⟩,
    .regular ⟨.polynomial 21,[954,
    43,
    24],⟨areaIndex (0,4,7),true,(163113/500000)⟩⟩,
    .regular ⟨.polynomial 22,[955,
    946,
    24],⟨areaIndex (0,4,8),true,(170439/500000)⟩⟩,
    .regular ⟨.polynomial 37,[956,
    15,
    24],⟨areaIndex (0,4,9),true,(68089/200000)⟩⟩,
    .regular ⟨.polynomial 23,[945,
    13,
    884],⟨areaIndex (0,7,8),true,(212349/500000)⟩⟩,
    .regular ⟨.polynomial 24,[932,
    24,
    917],⟨areaIndex (1,2,5),true,(170261/500000)⟩⟩,
    .regular ⟨.polynomial 25,[926,
    10,
    914],⟨areaIndex (1,2,8),true,(209501/500000)⟩⟩,
    .regular ⟨.polynomial 48,[934,
    25,
    910],⟨areaIndex (1,3,5),true,(334323/1000000)⟩⟩]
def state110 : List Endpoint := [⟨areaIndex (1,3,5),true,(334323/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(209501/500000)⟩,
    ⟨areaIndex (1,2,5),true,(170261/500000)⟩,
    ⟨areaIndex (0,7,8),true,(212349/500000)⟩,
    ⟨areaIndex (0,4,9),true,(68089/200000)⟩,
    ⟨areaIndex (0,4,8),true,(170439/500000)⟩,
    ⟨areaIndex (0,4,7),true,(163113/500000)⟩,
    ⟨areaIndex (0,3,8),true,(89461/250000)⟩] ++ state109
theorem checked110 : replayFast facts clauses state109 steps110 = some state110 := by decide +kernel

def steps111 : List Step := [.regular ⟨.polynomial 49,[928,
    43,
    904],⟨areaIndex (1,3,8),true,(15471/50000)⟩⟩,
    .regular ⟨.polynomial 50,[936,
    26,
    897],⟨areaIndex (1,5,7),true,(336071/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[937,
    60,
    56],⟨areaIndex (1,5,8),true,(164069/500000)⟩⟩,
    .regular ⟨.polynomial 38,[938,
    27,
    17],⟨areaIndex (1,5,9),true,(62291/200000)⟩⟩,
    .regular ⟨.polynomial 39,[932,
    15,
    892],⟨areaIndex (1,7,8),true,(190979/500000)⟩⟩,
    .regular ⟨.polynomial 40,[921,
    62,
    903],⟨areaIndex (2,4,8),true,(12409/40000)⟩⟩,
    .regular ⟨.polynomial 26,[922,
    22,
    52],⟨areaIndex (2,5,8),true,(390363/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[923,
    22,
    28],⟨areaIndex (2,6,8),true,(362573/1000000)⟩⟩]
def state111 : List Endpoint := [⟨areaIndex (2,6,8),true,(362573/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(390363/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(12409/40000)⟩,
    ⟨areaIndex (1,7,8),true,(190979/500000)⟩,
    ⟨areaIndex (1,5,9),true,(62291/200000)⟩,
    ⟨areaIndex (1,5,8),true,(164069/500000)⟩,
    ⟨areaIndex (1,5,7),true,(336071/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(15471/50000)⟩] ++ state110
theorem checked111 : replayFast facts clauses state110 steps111 = some state111 := by decide +kernel

def steps112 : List Step := [.regular ⟨.polynomial 58,[912,
    915,
    54],⟨areaIndex (3,5,8),true,(140791/500000)⟩⟩,
    .regular ⟨.polynomial 51,[913,
    42,
    30],⟨areaIndex (3,6,8),true,(944/3125)⟩⟩,
    .regular ⟨.polynomial 41,[908,
    62,
    898],⟨areaIndex (4,7,8),true,(1243/4000)⟩⟩,
    .regular ⟨.polynomial 28,[57,
    24,
    899],⟨areaIndex (5,7,8),true,(362583/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[993,
    20,
    991,
    51,
    986],⟨areaIndex (0,1,3),true,(12617/125000)⟩⟩,
    .regular ⟨.polynomial 52,[994,
    72,
    992,
    14,
    960],⟨areaIndex (0,1,8),true,(200159/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    928,
    19,
    13,
    978],⟨areaIndex (1,4,8),true,(247369/1000000)⟩⟩,
    .regular ⟨.polynomial 53,[1,
    5,
    967,
    14,
    979],⟨areaIndex (1,6,8),true,(68421/500000)⟩⟩]
def state112 : List Endpoint := [⟨areaIndex (1,6,8),true,(68421/500000)⟩,
    ⟨areaIndex (1,4,8),true,(247369/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(200159/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(12617/125000)⟩,
    ⟨areaIndex (5,7,8),true,(362583/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(1243/4000)⟩,
    ⟨areaIndex (3,6,8),true,(944/3125)⟩,
    ⟨areaIndex (3,5,8),true,(140791/500000)⟩] ++ state111
theorem checked112 : replayFast facts clauses state111 steps112 = some state112 := by decide +kernel

def steps113 : List Step := [.regular ⟨.polynomial 29,[34,
    928,
    20,
    940,
    38],⟨areaIndex (2,4,9),true,(62121/500000)⟩⟩,
    .regular ⟨.polynomial 8,[56,
    922,
    24,
    944,
    942],⟨areaIndex (0,3,7),true,(130277/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[28,
    970,
    27,
    979,
    976],⟨areaIndex (0,2,6),true,(20029/200000)⟩⟩,
    .regular ⟨.polynomial 30,[975,
    11,
    971,
    939,
    990],⟨areaIndex (5,6,8),true,(98307/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    972,
    27,
    981,
    978],⟨areaIndex (0,3,6),true,(9817/100000)⟩⟩,
    .regular ⟨.polynomial 32,[25,
    49,
    38,
    933,
    43],⟨areaIndex (4,7,9),true,(31191/250000)⟩⟩,
    .regular ⟨.polynomial 44,[26,
    926,
    971,
    934,
    919],⟨areaIndex (0,3,9),true,(34371/200000)⟩⟩,
    .regular ⟨.polynomial 33,[984,
    26,
    29,
    975,
    981],⟨areaIndex (0,6,7),true,(51361/500000)⟩⟩]
def state113 : List Endpoint := [⟨areaIndex (0,6,7),true,(51361/500000)⟩,
    ⟨areaIndex (0,3,9),true,(34371/200000)⟩,
    ⟨areaIndex (4,7,9),true,(31191/250000)⟩,
    ⟨areaIndex (0,3,6),true,(9817/100000)⟩,
    ⟨areaIndex (5,6,8),true,(98307/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(20029/200000)⟩,
    ⟨areaIndex (0,3,7),true,(130277/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(62121/500000)⟩] ++ state112
theorem checked113 : replayFast facts clauses state112 steps113 = some state113 := by decide +kernel

def steps114 : List Step := [.regular ⟨.polynomial 34,[62,
    929,
    23,
    951,
    949],⟨areaIndex (1,3,7),true,(59813/500000)⟩⟩,
    .regular ⟨.polynomial 10,[27,
    10,
    26,
    964,
    958],⟨areaIndex (1,2,4),true,(12571/62500)⟩⟩,
    .regular ⟨.polynomial 45,[28,
    928,
    965,
    19,
    959],⟨areaIndex (2,4,5),true,(140579/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[24,
    943,
    955,
    20,
    971],⟨areaIndex (5,8,9),true,(47799/500000)⟩⟩,
    .regular ⟨.polynomial 54,[28,
    942,
    27,
    72,
    936],⟨areaIndex (1,3,4),true,(3588/15625)⟩⟩,
    .regular ⟨.polynomial 55,[0,
    931,
    968,
    943,
    965],⟨areaIndex (3,4,5),true,(26287/200000)⟩⟩,
    .regular ⟨.polynomial 46,[26,
    934,
    958,
    937,
    921],⟨areaIndex (1,3,9),true,(61711/500000)⟩⟩,
    .regular ⟨.polynomial 12,[970,
    26,
    16,
    29,
    964],⟨areaIndex (1,4,7),true,(189699/1000000)⟩⟩]
def state114 : List Endpoint := [⟨areaIndex (1,4,7),true,(189699/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(61711/500000)⟩,
    ⟨areaIndex (3,4,5),true,(26287/200000)⟩,
    ⟨areaIndex (1,3,4),true,(3588/15625)⟩,
    ⟨areaIndex (5,8,9),true,(47799/500000)⟩,
    ⟨areaIndex (2,4,5),true,(140579/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(12571/62500)⟩,
    ⟨areaIndex (1,3,7),true,(59813/500000)⟩] ++ state113
theorem checked114 : replayFast facts clauses state113 steps114 = some state114 := by decide +kernel

def steps115 : List Step := [.regular ⟨.polynomial 13,[971,
    21,
    0,
    934,
    968],⟨areaIndex (4,5,7),true,(34563/250000)⟩⟩,
    .regular ⟨.polynomial 35,[69,
    938,
    960,
    24,
    958],⟨areaIndex (3,5,7),true,(22693/200000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [43,
    998] ⟨areaIndex (0,2,3),true,(39517/250000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [36,
    975] ⟨areaIndex (1,2,3),true,(164301/1000000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    949] ⟨areaIndex (2,3,4),true,(18269/100000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [30,
    945] ⟨areaIndex (2,3,5),true,(167783/1000000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [30,
    944] ⟨areaIndex (2,3,6),true,(87143/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[1017,
    976,
    1000,
    1016,
    49,
    13],⟨areaIndex (2,4,6),true,(102933/1000000)⟩⟩]
def state115 : List Endpoint := [⟨areaIndex (2,4,6),true,(102933/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(87143/500000)⟩,
    ⟨areaIndex (2,3,5),true,(167783/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(18269/100000)⟩,
    ⟨areaIndex (1,2,3),true,(164301/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(39517/250000)⟩,
    ⟨areaIndex (3,5,7),true,(22693/200000)⟩,
    ⟨areaIndex (4,5,7),true,(34563/250000)⟩] ++ state114
theorem checked115 : replayFast facts clauses state114 steps115 = some state115 := by decide +kernel

def steps116 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[1018,
    977,
    1001,
    1017,
    17,
    9,
    952],⟨areaIndex (3,6,9),true,(115623/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[1014,
    961,
    997,
    22,
    49,
    4,
    11],⟨areaIndex (3,4,6),true,(84319/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1015,
    962,
    998,
    23,
    48,
    964,
    9],⟨areaIndex (4,6,7),true,(65257/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[1016,
    963,
    999,
    24,
    48,
    37,
    945],⟨areaIndex (4,6,8),true,(154883/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[1017,
    964,
    1000,
    25,
    48,
    27,
    140],⟨areaIndex (4,6,9),true,(153341/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[1014,
    961,
    994,
    63,
    27,
    972,
    950],⟨areaIndex (3,7,9),true,(96773/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[1001,
    26,
    998,
    1002,
    1027,
    48,
    47],⟨areaIndex (1,2,6),true,(154523/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[1002,
    27,
    999,
    1003,
    34,
    47,
    46],⟨areaIndex (1,3,6),true,(9271/62500)⟩⟩]
def state116 : List Endpoint := [⟨areaIndex (1,3,6),true,(9271/62500)⟩,
    ⟨areaIndex (1,2,6),true,(154523/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(96773/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(153341/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(154883/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(65257/500000)⟩,
    ⟨areaIndex (3,4,6),true,(84319/500000)⟩,
    ⟨areaIndex (3,6,9),true,(115623/1000000)⟩] ++ state115
theorem checked116 : replayFast facts clauses state115 steps116 = some state116 := by decide +kernel

def steps117 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[1003,
    28,
    1000,
    1004,
    1024,
    46,
    43],⟨areaIndex (1,6,7),true,(18759/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[1004,
    29,
    1001,
    1005,
    68,
    45,
    977],⟨areaIndex (1,6,9),true,(62143/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[990,
    954,
    978,
    19,
    37,
    1014],⟨areaIndex (0,3,9),false,(220993/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[989,
    954,
    986,
    988,
    979,
    949,
    23],⟨areaIndex (6,8,9),true,(93463/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[982,
    940,
    980,
    63,
    1029,
    28,
    1004],⟨areaIndex (0,6,9),true,(94121/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[966,
    951,
    957,
    965,
    40,
    1032,
    39],⟨areaIndex (0,1,9),true,(162253/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[967,
    952,
    958,
    966,
    19,
    64,
    63],⟨areaIndex (0,2,9),true,(250047/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[968,
    953,
    959,
    967,
    37,
    61,
    58],⟨areaIndex (0,7,9),true,(119357/500000)⟩⟩]
def state117 : List Endpoint := [⟨areaIndex (0,7,9),true,(119357/500000)⟩,
    ⟨areaIndex (0,2,9),true,(250047/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(162253/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(94121/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(93463/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(220993/500000)⟩,
    ⟨areaIndex (1,6,9),true,(62143/500000)⟩,
    ⟨areaIndex (1,6,7),true,(18759/125000)⟩] ++ state116
theorem checked117 : replayFast facts clauses state116 steps117 = some state117 := by decide +kernel

def steps118 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[969,
    954,
    960,
    968,
    18,
    29,
    49],⟨areaIndex (2,5,9),true,(20183/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[970,
    955,
    961,
    969,
    18,
    17,
    49],⟨areaIndex (2,6,9),true,(88063/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[971,
    956,
    962,
    970,
    969,
    961,
    38],⟨areaIndex (5,6,9),true,(94173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[972,
    957,
    963,
    971,
    25,
    26,
    47],⟨areaIndex (5,7,9),true,(87017/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[968,
    32,
    964,
    967,
    24,
    62,
    61],⟨areaIndex (1,2,9),true,(116503/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[969,
    33,
    965,
    968,
    36,
    59,
    56],⟨areaIndex (1,7,9),true,(195961/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[1023,
    43,
    22],⟨areaIndex (0,2,4),true,(148039/500000)⟩⟩,
    .regular ⟨.polynomial 19,[1012,
    8,
    979],⟨areaIndex (0,2,8),true,(436047/1000000)⟩⟩]
def state118 : List Endpoint := [⟨areaIndex (0,2,8),true,(436047/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(148039/500000)⟩,
    ⟨areaIndex (1,7,9),true,(195961/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(116503/500000)⟩,
    ⟨areaIndex (5,7,9),true,(87017/500000)⟩,
    ⟨areaIndex (5,6,9),true,(94173/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(88063/500000)⟩,
    ⟨areaIndex (2,5,9),true,(20183/100000)⟩] ++ state117
theorem checked118 : replayFast facts clauses state117 steps118 = some state118 := by decide +kernel

def steps119 : List Step := [.regular ⟨.polynomial 20,[1025,
    43,
    22],⟨areaIndex (0,3,4),true,(5622/15625)⟩⟩,
    .regular ⟨.polynomial 47,[1014,
    42,
    969],⟨areaIndex (0,3,8),true,(71571/200000)⟩⟩,
    .regular ⟨.polynomial 21,[1027,
    42,
    23],⟨areaIndex (0,4,7),true,(81559/250000)⟩⟩,
    .regular ⟨.polynomial 22,[1028,
    1019,
    23],⟨areaIndex (0,4,8),true,(340883/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[1029,
    15,
    23],⟨areaIndex (0,4,9),true,(170231/500000)⟩⟩,
    .regular ⟨.polynomial 23,[1018,
    13,
    957],⟨areaIndex (0,7,8),true,(212357/500000)⟩⟩,
    .regular ⟨.polynomial 24,[1005,
    23,
    990],⟨areaIndex (1,2,5),true,(340523/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[999,
    10,
    987],⟨areaIndex (1,2,8),true,(209503/500000)⟩⟩]
def state119 : List Endpoint := [⟨areaIndex (1,2,8),true,(209503/500000)⟩,
    ⟨areaIndex (1,2,5),true,(340523/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(212357/500000)⟩,
    ⟨areaIndex (0,4,9),true,(170231/500000)⟩,
    ⟨areaIndex (0,4,8),true,(340883/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(81559/250000)⟩,
    ⟨areaIndex (0,3,8),true,(71571/200000)⟩,
    ⟨areaIndex (0,3,4),true,(5622/15625)⟩] ++ state118
theorem checked119 : replayFast facts clauses state118 steps119 = some state119 := by decide +kernel

def steps120 : List Step := [.regular ⟨.polynomial 48,[1007,
    24,
    983],⟨areaIndex (1,3,5),true,(5224/15625)⟩⟩,
    .regular ⟨.polynomial 49,[1001,
    42,
    977],⟨areaIndex (1,3,8),true,(154711/500000)⟩⟩,
    .regular ⟨.polynomial 50,[1009,
    25,
    970],⟨areaIndex (1,5,7),true,(42009/125000)⟩⟩,
    .regular ⟨.polynomial 56,[1010,
    59,
    55],⟨areaIndex (1,5,8),true,(328149/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[1011,
    26,
    17],⟨areaIndex (1,5,9),true,(311459/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[1005,
    15,
    965],⟨areaIndex (1,7,8),true,(381961/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[994,
    61,
    976],⟨areaIndex (2,4,8),true,(155121/500000)⟩⟩,
    .regular ⟨.polynomial 26,[995,
    22,
    51],⟨areaIndex (2,5,8),true,(97607/250000)⟩⟩]
def state120 : List Endpoint := [⟨areaIndex (2,5,8),true,(97607/250000)⟩,
    ⟨areaIndex (2,4,8),true,(155121/500000)⟩,
    ⟨areaIndex (1,7,8),true,(381961/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(311459/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(328149/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(42009/125000)⟩,
    ⟨areaIndex (1,3,8),true,(154711/500000)⟩,
    ⟨areaIndex (1,3,5),true,(5224/15625)⟩] ++ state119
theorem checked120 : replayFast facts clauses state119 steps120 = some state120 := by decide +kernel

def steps121 : List Step := [.regular ⟨.polynomial 27,[996,
    22,
    28],⟨areaIndex (2,6,8),true,(362589/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[985,
    988,
    53],⟨areaIndex (3,5,8),true,(140799/500000)⟩⟩,
    .regular ⟨.polynomial 51,[986,
    41,
    30],⟨areaIndex (3,6,8),true,(151043/500000)⟩⟩,
    .regular ⟨.polynomial 41,[981,
    61,
    971],⟨areaIndex (4,7,8),true,(77691/250000)⟩⟩,
    .regular ⟨.polynomial 28,[56,
    24,
    972],⟨areaIndex (5,7,8),true,(45329/125000)⟩⟩,
    .regular ⟨.polynomial 42,[1066,
    20,
    1064,
    50,
    1059],⟨areaIndex (0,1,3),true,(100943/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[1067,
    71,
    1065,
    14,
    1033],⟨areaIndex (0,1,8),true,(100081/500000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    1001,
    19,
    13,
    1051],⟨areaIndex (1,4,8),true,(247373/1000000)⟩⟩]
def state121 : List Endpoint := [⟨areaIndex (1,4,8),true,(247373/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(100081/500000)⟩,
    ⟨areaIndex (0,1,3),true,(100943/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(45329/125000)⟩,
    ⟨areaIndex (4,7,8),true,(77691/250000)⟩,
    ⟨areaIndex (3,6,8),true,(151043/500000)⟩,
    ⟨areaIndex (3,5,8),true,(140799/500000)⟩,
    ⟨areaIndex (2,6,8),true,(362589/1000000)⟩] ++ state120
theorem checked121 : replayFast facts clauses state120 steps121 = some state121 := by decide +kernel

def steps122 : List Step := [.regular ⟨.polynomial 53,[1,
    5,
    1040,
    14,
    1052],⟨areaIndex (1,6,8),true,(27369/200000)⟩⟩,
    .regular ⟨.polynomial 29,[34,
    1001,
    20,
    1013,
    38],⟨areaIndex (2,4,9),true,(124251/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[55,
    995,
    24,
    1017,
    1015],⟨areaIndex (0,3,7),true,(32571/250000)⟩⟩,
    .regular ⟨.polynomial 43,[28,
    1043,
    27,
    1052,
    1049],⟨areaIndex (0,2,6),true,(100151/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[1048,
    11,
    1044,
    1012,
    1063],⟨areaIndex (5,6,8),true,(9831/100000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    1045,
    27,
    1054,
    1051],⟨areaIndex (0,3,6),true,(24543/250000)⟩⟩,
    .regular ⟨.polynomial 32,[25,
    48,
    38,
    1006,
    43],⟨areaIndex (4,7,9),true,(124773/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[26,
    999,
    1044,
    1007,
    992],⟨areaIndex (0,3,9),true,(85931/500000)⟩⟩]
def state122 : List Endpoint := [⟨areaIndex (0,3,9),true,(85931/500000)⟩,
    ⟨areaIndex (4,7,9),true,(124773/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(24543/250000)⟩,
    ⟨areaIndex (5,6,8),true,(9831/100000)⟩,
    ⟨areaIndex (0,2,6),true,(100151/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(32571/250000)⟩,
    ⟨areaIndex (2,4,9),true,(124251/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(27369/200000)⟩] ++ state121
theorem checked122 : replayFast facts clauses state121 steps122 = some state122 := by decide +kernel

def steps123 : List Step := [.regular ⟨.polynomial 33,[1057,
    26,
    29,
    1048,
    1054],⟨areaIndex (0,6,7),true,(51363/500000)⟩⟩,
    .regular ⟨.polynomial 34,[61,
    1002,
    23,
    1024,
    1022],⟨areaIndex (1,3,7),true,(29907/250000)⟩⟩,
    .regular ⟨.polynomial 10,[27,
    10,
    26,
    1037,
    1031],⟨areaIndex (1,2,4),true,(100569/500000)⟩⟩,
    .regular ⟨.polynomial 45,[28,
    1001,
    1038,
    19,
    1032],⟨areaIndex (2,4,5),true,(70299/500000)⟩⟩,
    .regular ⟨.polynomial 57,[24,
    1016,
    1028,
    20,
    1044],⟨areaIndex (5,8,9),true,(11951/125000)⟩⟩,
    .regular ⟨.polynomial 54,[28,
    1015,
    27,
    71,
    1009],⟨areaIndex (1,3,4),true,(229639/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[0,
    1004,
    1041,
    1016,
    1038],⟨areaIndex (3,4,5),true,(32859/250000)⟩⟩,
    .regular ⟨.polynomial 46,[26,
    1007,
    1031,
    1010,
    994],⟨areaIndex (1,3,9),true,(123423/1000000)⟩⟩]
def state123 : List Endpoint := [⟨areaIndex (1,3,9),true,(123423/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(32859/250000)⟩,
    ⟨areaIndex (1,3,4),true,(229639/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(11951/125000)⟩,
    ⟨areaIndex (2,4,5),true,(70299/500000)⟩,
    ⟨areaIndex (1,2,4),true,(100569/500000)⟩,
    ⟨areaIndex (1,3,7),true,(29907/250000)⟩,
    ⟨areaIndex (0,6,7),true,(51363/500000)⟩] ++ state122
theorem checked123 : replayFast facts clauses state122 steps123 = some state123 := by decide +kernel

def steps124 : List Step := [.regular ⟨.polynomial 12,[1043,
    26,
    16,
    29,
    1037],⟨areaIndex (1,4,7),true,(94851/500000)⟩⟩,
    .regular ⟨.polynomial 13,[1044,
    21,
    0,
    1007,
    1041],⟨areaIndex (4,5,7),true,(138257/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[68,
    1011,
    1033,
    24,
    1031],⟨areaIndex (3,5,7),true,(113481/1000000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [43,
    1071] ⟨areaIndex (0,2,3),true,(158077/1000000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [36,
    1048] ⟨areaIndex (1,2,3),true,(82151/500000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    1022] ⟨areaIndex (2,3,4),true,(1827/10000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [30,
    1018] ⟨areaIndex (2,3,5),true,(167811/1000000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [30,
    1017] ⟨areaIndex (2,3,6),true,(87147/500000)⟩]
def state124 : List Endpoint := [⟨areaIndex (2,3,6),true,(87147/500000)⟩,
    ⟨areaIndex (2,3,5),true,(167811/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(1827/10000)⟩,
    ⟨areaIndex (1,2,3),true,(82151/500000)⟩,
    ⟨areaIndex (0,2,3),true,(158077/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(113481/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(138257/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(94851/500000)⟩] ++ state123
theorem checked124 : replayFast facts clauses state123 steps124 = some state124 := by decide +kernel

def steps125 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[1090,
    1049,
    1073,
    1089,
    49,
    13],⟨areaIndex (2,4,6),true,(102937/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[1091,
    1050,
    1074,
    1090,
    17,
    9,
    1025],⟨areaIndex (3,6,9),true,(37/320)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[1087,
    1034,
    1070,
    22,
    49,
    4,
    11],⟨areaIndex (3,4,6),true,(84321/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1088,
    1035,
    1071,
    23,
    48,
    1037,
    9],⟨areaIndex (4,6,7),true,(130517/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[1089,
    1036,
    1072,
    24,
    48,
    37,
    1018],⟨areaIndex (4,6,8),true,(77443/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[1090,
    1037,
    1073,
    25,
    48,
    27,
    213],⟨areaIndex (4,6,9),true,(153349/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[1087,
    1034,
    1067,
    63,
    27,
    1045,
    1023],⟨areaIndex (3,7,9),true,(48387/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,2,false⟩,[1074,
    26,
    1071,
    1075,
    1100,
    48,
    47],⟨areaIndex (1,2,6),true,(38631/250000)⟩⟩]
def state125 : List Endpoint := [⟨areaIndex (1,2,6),true,(38631/250000)⟩,
    ⟨areaIndex (3,7,9),true,(48387/500000)⟩,
    ⟨areaIndex (4,6,9),true,(153349/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(77443/500000)⟩,
    ⟨areaIndex (4,6,7),true,(130517/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(84321/500000)⟩,
    ⟨areaIndex (3,6,9),true,(37/320)⟩,
    ⟨areaIndex (2,4,6),true,(102937/1000000)⟩] ++ state124
theorem checked125 : replayFast facts clauses state124 steps125 = some state125 := by decide +kernel

def steps126 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[1075,
    27,
    1072,
    1076,
    34,
    47,
    46],⟨areaIndex (1,3,6),true,(148343/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[1076,
    28,
    1073,
    1077,
    67,
    44,
    1049],⟨areaIndex (1,6,9),true,(124287/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,2,3,true⟩,[1066,
    1038,
    1050,
    61,
    1070,
    1047],⟨areaIndex (2,3,9),false,(35141/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[1063,
    1027,
    1051,
    19,
    37,
    1087],⟨areaIndex (0,3,9),false,(88397/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[1062,
    1027,
    1059,
    1061,
    1052,
    1022,
    23],⟨areaIndex (6,8,9),true,(11683/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[1038,
    1023,
    1029,
    1037,
    39,
    1104,
    38],⟨areaIndex (0,1,9),true,(81129/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[1039,
    1024,
    1030,
    1038,
    18,
    63,
    62],⟨areaIndex (0,2,9),true,(125031/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1040,
    1025,
    1031,
    1039,
    36,
    60,
    57],⟨areaIndex (0,7,9),true,(59681/250000)⟩⟩]
def state126 : List Endpoint := [⟨areaIndex (0,7,9),true,(59681/250000)⟩,
    ⟨areaIndex (0,2,9),true,(125031/500000)⟩,
    ⟨areaIndex (0,1,9),true,(81129/500000)⟩,
    ⟨areaIndex (6,8,9),true,(11683/125000)⟩,
    ⟨areaIndex (0,3,9),false,(88397/200000)⟩,
    ⟨areaIndex (2,3,9),false,(35141/100000)⟩,
    ⟨areaIndex (1,6,9),true,(124287/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(148343/1000000)⟩] ++ state125
theorem checked126 : replayFast facts clauses state125 steps126 = some state126 := by decide +kernel

def steps127 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1041,
    1026,
    1032,
    1040,
    17,
    28,
    48],⟨areaIndex (2,5,9),true,(201861/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1042,
    1027,
    1033,
    1041,
    17,
    16,
    48],⟨areaIndex (2,6,9),true,(88067/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1043,
    1028,
    1034,
    1042,
    1041,
    1033,
    37],⟨areaIndex (5,6,9),true,(47087/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1044,
    1029,
    1035,
    1043,
    24,
    25,
    46],⟨areaIndex (5,7,9),true,(34811/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[1040,
    31,
    1036,
    1039,
    23,
    61,
    60],⟨areaIndex (1,2,9),true,(233007/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[1041,
    32,
    1037,
    1040,
    35,
    58,
    55],⟨areaIndex (1,7,9),true,(195963/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[1095,
    42,
    21],⟨areaIndex (0,2,4),true,(37011/125000)⟩⟩,
    .regular ⟨.polynomial 19,[1084,
    8,
    1051],⟨areaIndex (0,2,8),true,(218031/500000)⟩⟩]
def state127 : List Endpoint := [⟨areaIndex (0,2,8),true,(218031/500000)⟩,
    ⟨areaIndex (0,2,4),true,(37011/125000)⟩,
    ⟨areaIndex (1,7,9),true,(195963/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(233007/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(34811/200000)⟩,
    ⟨areaIndex (5,6,9),true,(47087/500000)⟩,
    ⟨areaIndex (2,6,9),true,(88067/500000)⟩,
    ⟨areaIndex (2,5,9),true,(201861/1000000)⟩] ++ state126
theorem checked127 : replayFast facts clauses state126 steps127 = some state127 := by decide +kernel

def steps128 : List Step := [.regular ⟨.polynomial 20,[1097,
    42,
    21],⟨areaIndex (0,3,4),true,(179907/500000)⟩⟩,
    .regular ⟨.polynomial 47,[1086,
    41,
    1041],⟨areaIndex (0,3,8),true,(178931/500000)⟩⟩,
    .regular ⟨.polynomial 21,[1099,
    41,
    22],⟨areaIndex (0,4,7),true,(326243/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[1100,
    1091,
    22],⟨areaIndex (0,4,8),true,(170443/500000)⟩⟩,
    .regular ⟨.polynomial 37,[1101,
    87,
    22],⟨areaIndex (0,4,9),true,(34047/100000)⟩⟩,
    .regular ⟨.polynomial 23,[1090,
    13,
    1029],⟨areaIndex (0,7,8),true,(106181/250000)⟩⟩,
    .regular ⟨.polynomial 24,[1077,
    22,
    1062],⟨areaIndex (1,2,5),true,(85131/250000)⟩⟩,
    .regular ⟨.polynomial 25,[1071,
    10,
    1059],⟨areaIndex (1,2,8),true,(419007/1000000)⟩⟩]
def state128 : List Endpoint := [⟨areaIndex (1,2,8),true,(419007/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(85131/250000)⟩,
    ⟨areaIndex (0,7,8),true,(106181/250000)⟩,
    ⟨areaIndex (0,4,9),true,(34047/100000)⟩,
    ⟨areaIndex (0,4,8),true,(170443/500000)⟩,
    ⟨areaIndex (0,4,7),true,(326243/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(178931/500000)⟩,
    ⟨areaIndex (0,3,4),true,(179907/500000)⟩] ++ state127
theorem checked128 : replayFast facts clauses state127 steps128 = some state128 := by decide +kernel

def steps129 : List Step := [.regular ⟨.polynomial 48,[1079,
    23,
    1055],⟨areaIndex (1,3,5),true,(334343/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[1073,
    41,
    1049],⟨areaIndex (1,3,8),true,(309423/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[1081,
    57,
    53],⟨areaIndex (1,5,8),true,(65631/200000)⟩⟩,
    .regular ⟨.polynomial 38,[1082,
    25,
    16],⟨areaIndex (1,5,9),true,(311461/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[1076,
    14,
    1036],⟨areaIndex (1,7,8),true,(381963/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[1065,
    59,
    1047],⟨areaIndex (2,4,8),true,(310251/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[1066,
    21,
    49],⟨areaIndex (2,5,8),true,(390469/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[1067,
    21,
    26],⟨areaIndex (2,6,8),true,(181299/500000)⟩⟩]
def state129 : List Endpoint := [⟨areaIndex (2,6,8),true,(181299/500000)⟩,
    ⟨areaIndex (2,5,8),true,(390469/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(310251/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(381963/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(311461/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(65631/200000)⟩,
    ⟨areaIndex (1,3,8),true,(309423/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(334343/1000000)⟩] ++ state128
theorem checked129 : replayFast facts clauses state128 steps129 = some state129 := by decide +kernel

def steps130 : List Step := [.regular ⟨.polynomial 58,[1056,
    1059,
    51],⟨areaIndex (3,5,8),true,(35201/125000)⟩⟩,
    .regular ⟨.polynomial 51,[1057,
    39,
    28],⟨areaIndex (3,6,8),true,(302089/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[1052,
    59,
    1042],⟨areaIndex (4,7,8),true,(310773/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[54,
    23,
    1043],⟨areaIndex (5,7,8),true,(362663/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[1137,
    19,
    1135,
    48,
    1130],⟨areaIndex (0,1,3),true,(100947/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[22,
    1094,
    1118,
    58,
    1135],⟨areaIndex (2,4,6),true,(102939/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[1139,
    70,
    1137,
    14,
    1105],⟨areaIndex (0,1,8),true,(200163/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    1073,
    19,
    13,
    1123],⟨areaIndex (1,4,8),true,(15461/62500)⟩⟩]
def state130 : List Endpoint := [⟨areaIndex (1,4,8),true,(15461/62500)⟩,
    ⟨areaIndex (0,1,8),true,(200163/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(102939/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(100947/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(362663/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(310773/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(302089/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(35201/125000)⟩] ++ state129
theorem checked130 : replayFast facts clauses state129 steps130 = some state130 := by decide +kernel

def steps131 : List Step := [.regular ⟨.polynomial 53,[1,
    6,
    1112,
    14,
    1124],⟨areaIndex (1,6,8),true,(136847/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[34,
    1073,
    20,
    1085,
    37],⟨areaIndex (2,4,9),true,(3883/31250)⟩⟩,
    .regular ⟨.polynomial 8,[54,
    1067,
    24,
    1089,
    1087],⟨areaIndex (0,3,7),true,(8143/62500)⟩⟩,
    .regular ⟨.polynomial 43,[28,
    1115,
    27,
    1124,
    1121],⟨areaIndex (0,2,6),true,(50077/500000)⟩⟩,
    .regular ⟨.polynomial 30,[1120,
    12,
    1116,
    1084,
    1135],⟨areaIndex (5,6,8),true,(12289/125000)⟩⟩,
    .regular ⟨.polynomial 31,[28,
    1117,
    27,
    1126,
    1123],⟨areaIndex (0,3,6),true,(49087/500000)⟩⟩,
    .regular ⟨.polynomial 32,[25,
    47,
    38,
    1078,
    42],⟨areaIndex (4,7,9),true,(124777/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[26,
    1071,
    1116,
    1079,
    1064],⟨areaIndex (0,3,9),true,(34373/200000)⟩⟩]
def state131 : List Endpoint := [⟨areaIndex (0,3,9),true,(34373/200000)⟩,
    ⟨areaIndex (4,7,9),true,(124777/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(49087/500000)⟩,
    ⟨areaIndex (5,6,8),true,(12289/125000)⟩,
    ⟨areaIndex (0,2,6),true,(50077/500000)⟩,
    ⟨areaIndex (0,3,7),true,(8143/62500)⟩,
    ⟨areaIndex (2,4,9),true,(3883/31250)⟩,
    ⟨areaIndex (1,6,8),true,(136847/1000000)⟩] ++ state130
theorem checked131 : replayFast facts clauses state130 steps131 = some state131 := by decide +kernel

def steps132 : List Step := [.regular ⟨.polynomial 33,[1129,
    26,
    29,
    1120,
    1126],⟨areaIndex (0,6,7),true,(12841/125000)⟩⟩,
    .regular ⟨.polynomial 45,[26,
    1071,
    1108,
    18,
    1102],⟨areaIndex (2,4,5),true,(140609/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[23,
    1086,
    1098,
    19,
    1114],⟨areaIndex (5,8,9),true,(47807/500000)⟩⟩,
    .regular ⟨.polynomial 54,[26,
    1085,
    25,
    68,
    1079],⟨areaIndex (1,3,4),true,(229643/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[0,
    1074,
    1111,
    1086,
    1108],⟨areaIndex (3,4,5),true,(131437/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[25,
    1077,
    1101,
    1080,
    1064],⟨areaIndex (1,3,9),true,(3857/31250)⟩⟩,
    .regular ⟨.polynomial 12,[1113,
    25,
    14,
    99,
    1107],⟨areaIndex (1,4,7),true,(189703/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[1114,
    20,
    0,
    1077,
    1111],⟨areaIndex (4,5,7),true,(138261/1000000)⟩⟩]
def state132 : List Endpoint := [⟨areaIndex (4,5,7),true,(138261/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(189703/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(3857/31250)⟩,
    ⟨areaIndex (3,4,5),true,(131437/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(229643/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(47807/500000)⟩,
    ⟨areaIndex (2,4,5),true,(140609/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(12841/125000)⟩] ++ state131
theorem checked132 : replayFast facts clauses state131 steps132 = some state132 := by decide +kernel

def steps133 : List Step := [.regular ⟨.polynomial 35,[65,
    1081,
    1103,
    23,
    1101],⟨areaIndex (3,5,7),true,(11349/100000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [41,
    1141] ⟨areaIndex (0,2,3),true,(158083/1000000)⟩,
    .support 15 ⟨areaIndex (1,2,8),areaIndex (1,3,8),areaIndex (1,2,3),(1023/1000)⟩ [34,
    1118] ⟨areaIndex (1,2,3),true,(164303/1000000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [29,
    1092] ⟨areaIndex (2,3,4),true,(36541/200000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    1088] ⟨areaIndex (2,3,5),true,(167829/1000000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [29,
    1087] ⟨areaIndex (2,3,6),true,(87149/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[1155,
    1102,
    1138,
    18,
    45,
    2,
    9],⟨areaIndex (3,4,6),true,(42161/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1156,
    1103,
    1139,
    19,
    44,
    1105,
    7],⟨areaIndex (4,6,7),true,(65259/500000)⟩⟩]
def state133 : List Endpoint := [⟨areaIndex (4,6,7),true,(65259/500000)⟩,
    ⟨areaIndex (3,4,6),true,(42161/250000)⟩,
    ⟨areaIndex (2,3,6),true,(87149/500000)⟩,
    ⟨areaIndex (2,3,5),true,(167829/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(36541/200000)⟩,
    ⟨areaIndex (1,2,3),true,(164303/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(158083/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(11349/100000)⟩] ++ state132
theorem checked133 : replayFast facts clauses state132 steps133 = some state133 := by decide +kernel

def steps134 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[1157,
    1104,
    1140,
    20,
    44,
    34,
    1086],⟨areaIndex (4,6,8),true,(154887/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[1158,
    1105,
    1141,
    21,
    44,
    23,
    281],⟨areaIndex (4,6,9),true,(76677/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[1141,
    21,
    1138,
    1142,
    29,
    41,
    40],⟨areaIndex (1,3,6),true,(148347/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[1142,
    22,
    1139,
    1143,
    61,
    39,
    1115],⟨areaIndex (1,6,9),true,(1942/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[1128,
    1092,
    1116,
    14,
    31,
    1152],⟨areaIndex (0,3,9),false,(6906/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[1129,
    1093,
    1117,
    15,
    1128,
    16,
    1091],⟨areaIndex (4,5,9),true,(25313/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[1128,
    1093,
    1125,
    1127,
    1118,
    1088,
    19],⟨areaIndex (6,8,9),true,(18693/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[1121,
    1079,
    1119,
    57,
    1168,
    22,
    1143],⟨areaIndex (0,6,9),true,(47061/500000)⟩⟩]
def state134 : List Endpoint := [⟨areaIndex (0,6,9),true,(47061/500000)⟩,
    ⟨areaIndex (6,8,9),true,(18693/200000)⟩,
    ⟨areaIndex (4,5,9),true,(25313/200000)⟩,
    ⟨areaIndex (0,3,9),false,(6906/15625)⟩,
    ⟨areaIndex (1,6,9),true,(1942/15625)⟩,
    ⟨areaIndex (1,3,6),true,(148347/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(76677/500000)⟩,
    ⟨areaIndex (4,6,8),true,(154887/1000000)⟩] ++ state133
theorem checked134 : replayFast facts clauses state133 steps134 = some state134 := by decide +kernel

def steps135 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[1105,
    1090,
    1096,
    1104,
    35,
    1171,
    33],⟨areaIndex (0,1,9),true,(8113/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[1106,
    1091,
    1097,
    1105,
    15,
    58,
    57],⟨areaIndex (0,2,9),true,(250071/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1107,
    1092,
    1098,
    1106,
    31,
    55,
    52],⟨areaIndex (0,7,9),true,(23873/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1108,
    1093,
    1099,
    1107,
    14,
    25,
    44],⟨areaIndex (2,5,9),true,(5047/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1109,
    1094,
    1100,
    1108,
    14,
    38,
    44],⟨areaIndex (2,6,9),true,(88069/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1110,
    1095,
    1101,
    1109,
    20,
    21,
    41],⟨areaIndex (5,7,9),true,(43517/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,2,false⟩,[1106,
    27,
    1102,
    1105,
    19,
    55,
    54],⟨areaIndex (1,2,9),true,(14563/62500)⟩⟩,
    .regular ⟨.polynomial 36,[1160,
    35,
    41],⟨areaIndex (0,2,4),true,(296093/1000000)⟩⟩]
def state135 : List Endpoint := [⟨areaIndex (0,2,4),true,(296093/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(14563/62500)⟩,
    ⟨areaIndex (5,7,9),true,(43517/250000)⟩,
    ⟨areaIndex (2,6,9),true,(88069/500000)⟩,
    ⟨areaIndex (2,5,9),true,(5047/25000)⟩,
    ⟨areaIndex (0,7,9),true,(23873/100000)⟩,
    ⟨areaIndex (0,2,9),true,(250071/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(8113/50000)⟩] ++ state134
theorem checked135 : replayFast facts clauses state134 steps135 = some state135 := by decide +kernel

def steps136 : List Step := [.regular ⟨.polynomial 19,[1149,
    6,
    1116],⟨areaIndex (0,2,8),true,(436071/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[1162,
    35,
    18],⟨areaIndex (0,3,4),true,(179909/500000)⟩⟩,
    .regular ⟨.polynomial 47,[1151,
    34,
    1106],⟨areaIndex (0,3,8),true,(71573/200000)⟩⟩,
    .regular ⟨.polynomial 21,[1164,
    34,
    19],⟨areaIndex (0,4,7),true,(163123/500000)⟩⟩,
    .regular ⟨.polynomial 22,[1165,
    1156,
    19],⟨areaIndex (0,4,8),true,(340887/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[1166,
    13,
    19],⟨areaIndex (0,4,9),true,(85119/250000)⟩⟩,
    .regular ⟨.polynomial 23,[1155,
    11,
    1094],⟨areaIndex (0,7,8),true,(42473/100000)⟩⟩,
    .regular ⟨.polynomial 25,[1135,
    8,
    1123],⟨areaIndex (1,2,8),true,(6547/15625)⟩⟩]
def state136 : List Endpoint := [⟨areaIndex (1,2,8),true,(6547/15625)⟩,
    ⟨areaIndex (0,7,8),true,(42473/100000)⟩,
    ⟨areaIndex (0,4,9),true,(85119/250000)⟩,
    ⟨areaIndex (0,4,8),true,(340887/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(163123/500000)⟩,
    ⟨areaIndex (0,3,8),true,(71573/200000)⟩,
    ⟨areaIndex (0,3,4),true,(179909/500000)⟩,
    ⟨areaIndex (0,2,8),true,(436071/1000000)⟩] ++ state135
theorem checked136 : replayFast facts clauses state135 steps136 = some state136 := by decide +kernel

def steps137 : List Step := [.regular ⟨.polynomial 48,[1143,
    21,
    1119],⟨areaIndex (1,3,5),true,(334347/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[1137,
    35,
    1113],⟨areaIndex (1,3,8),true,(19339/62500)⟩⟩,
    .regular ⟨.polynomial 56,[1145,
    49,
    45],⟨areaIndex (1,5,8),true,(328159/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[1146,
    23,
    80],⟨areaIndex (1,5,9),true,(155731/500000)⟩⟩,
    .regular ⟨.polynomial 40,[1128,
    50,
    1110],⟨areaIndex (2,4,8),true,(19391/62500)⟩⟩,
    .regular ⟨.polynomial 26,[1129,
    17,
    42],⟨areaIndex (2,5,8),true,(195247/500000)⟩⟩,
    .regular ⟨.polynomial 27,[1130,
    17,
    23],⟨areaIndex (2,6,8),true,(362603/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[1119,
    1122,
    44],⟨areaIndex (3,5,8),true,(140807/500000)⟩⟩]
def state137 : List Endpoint := [⟨areaIndex (3,5,8),true,(140807/500000)⟩,
    ⟨areaIndex (2,6,8),true,(362603/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(195247/500000)⟩,
    ⟨areaIndex (2,4,8),true,(19391/62500)⟩,
    ⟨areaIndex (1,5,9),true,(155731/500000)⟩,
    ⟨areaIndex (1,5,8),true,(328159/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(19339/62500)⟩,
    ⟨areaIndex (1,3,5),true,(334347/1000000)⟩] ++ state136
theorem checked137 : replayFast facts clauses state136 steps137 = some state137 := by decide +kernel

def steps138 : List Step := [.regular ⟨.polynomial 41,[1114,
    49,
    1104],⟨areaIndex (4,7,8),true,(310777/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[46,
    19,
    1105],⟨areaIndex (5,7,8),true,(181341/500000)⟩⟩,
    .regular ⟨.polynomial 42,[1199,
    16,
    1197,
    40,
    1192],⟨areaIndex (0,1,3),true,(100949/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[60,
    1133,
    14,
    9,
    1183],⟨areaIndex (1,4,8),true,(247377/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[26,
    1132,
    14,
    1144,
    31],⟨areaIndex (2,4,9),true,(124259/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[43,
    1126,
    18,
    1148,
    1146],⟨areaIndex (0,3,7),true,(130291/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[22,
    1174,
    21,
    1183,
    1180],⟨areaIndex (0,2,6),true,(25039/250000)⟩⟩,
    .regular ⟨.polynomial 30,[1179,
    8,
    1175,
    1143,
    1194],⟨areaIndex (5,6,8),true,(98313/1000000)⟩⟩]
def state138 : List Endpoint := [⟨areaIndex (5,6,8),true,(98313/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(25039/250000)⟩,
    ⟨areaIndex (0,3,7),true,(130291/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(124259/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(247377/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(100949/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(181341/500000)⟩,
    ⟨areaIndex (4,7,8),true,(310777/1000000)⟩] ++ state137
theorem checked138 : replayFast facts clauses state137 steps138 = some state138 := by decide +kernel

def steps139 : List Step := [.regular ⟨.polynomial 31,[22,
    1176,
    21,
    1185,
    1182],⟨areaIndex (0,3,6),true,(3927/40000)⟩⟩,
    .regular ⟨.polynomial 32,[19,
    106,
    30,
    1137,
    36],⟨areaIndex (4,7,9),true,(6239/50000)⟩⟩,
    .regular ⟨.polynomial 44,[20,
    1130,
    1175,
    1138,
    1123],⟨areaIndex (0,3,9),true,(171867/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[1188,
    20,
    23,
    1179,
    1185],⟨areaIndex (0,6,7),true,(10273/100000)⟩⟩,
    .regular ⟨.polynomial 34,[49,
    1133,
    18,
    1155,
    1153],⟨areaIndex (1,3,7),true,(119629/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[86,
    9,
    21,
    1168,
    1162],⟨areaIndex (1,2,4),true,(201141/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[87,
    1132,
    1169,
    16,
    1163],⟨areaIndex (2,4,5),true,(17577/125000)⟩⟩,
    .regular ⟨.polynomial 57,[20,
    1147,
    1159,
    17,
    1175],⟨areaIndex (5,8,9),true,(47809/500000)⟩⟩]
def state139 : List Endpoint := [⟨areaIndex (5,8,9),true,(47809/500000)⟩,
    ⟨areaIndex (2,4,5),true,(17577/125000)⟩,
    ⟨areaIndex (1,2,4),true,(201141/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(119629/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(10273/100000)⟩,
    ⟨areaIndex (0,3,9),true,(171867/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(6239/50000)⟩,
    ⟨areaIndex (0,3,6),true,(3927/40000)⟩] ++ state138
theorem checked139 : replayFast facts clauses state138 steps139 = some state139 := by decide +kernel

def steps140 : List Step := [.regular ⟨.polynomial 12,[1171,
    83,
    12,
    157,
    1165],⟨areaIndex (1,4,7),true,(23713/125000)⟩⟩,
    .regular ⟨.polynomial 13,[1172,
    16,
    0,
    1135,
    1169],⟨areaIndex (4,5,7),true,(69131/500000)⟩⟩,
    .regular ⟨.polynomial 35,[53,
    1139,
    1161,
    18,
    1159],⟨areaIndex (3,5,7),true,(14187/125000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [34,
    1199] ⟨areaIndex (0,2,3),true,(79043/500000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [23,
    1149] ⟨areaIndex (2,3,4),true,(45677/250000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [23,
    1145] ⟨areaIndex (2,3,5),true,(167839/1000000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [23,
    1144] ⟨areaIndex (2,3,6),true,(174301/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[1217,
    1176,
    1200,
    1216,
    39,
    9],⟨areaIndex (2,4,6),true,(102941/1000000)⟩⟩]
def state140 : List Endpoint := [⟨areaIndex (2,4,6),true,(102941/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(174301/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(167839/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(45677/250000)⟩,
    ⟨areaIndex (0,2,3),true,(79043/500000)⟩,
    ⟨areaIndex (3,5,7),true,(14187/125000)⟩,
    ⟨areaIndex (4,5,7),true,(69131/500000)⟩,
    ⟨areaIndex (1,4,7),true,(23713/125000)⟩] ++ state139
theorem checked140 : replayFast facts clauses state139 steps140 = some state140 := by decide +kernel

def steps141 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[1218,
    1177,
    1201,
    1217,
    13,
    66,
    1152],⟨areaIndex (3,6,9),true,(57813/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[1214,
    1161,
    1197,
    18,
    39,
    4,
    68],⟨areaIndex (3,4,6),true,(33729/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1215,
    1162,
    1198,
    19,
    38,
    1164,
    8],⟨areaIndex (4,6,7),true,(130519/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[1216,
    1163,
    1199,
    20,
    38,
    30,
    1145],⟨areaIndex (4,6,8),true,(19361/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[1217,
    1164,
    1200,
    21,
    38,
    23,
    54],⟨areaIndex (4,6,9),true,(153357/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[1214,
    1161,
    1194,
    51,
    23,
    1172,
    1150],⟨areaIndex (3,7,9),true,(3871/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[1201,
    22,
    1198,
    1202,
    27,
    37,
    36],⟨areaIndex (1,3,6),true,(148349/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[1202,
    23,
    1199,
    1203,
    54,
    35,
    1175],⟨areaIndex (1,6,9),true,(124289/1000000)⟩⟩]
def state141 : List Endpoint := [⟨areaIndex (1,6,9),true,(124289/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(148349/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(3871/40000)⟩,
    ⟨areaIndex (4,6,9),true,(153357/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(19361/125000)⟩,
    ⟨areaIndex (4,6,7),true,(130519/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(33729/200000)⟩,
    ⟨areaIndex (3,6,9),true,(57813/500000)⟩] ++ state140
theorem checked141 : replayFast facts clauses state140 steps141 = some state141 := by decide +kernel

def steps142 : List Step := [.regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[1186,
    1151,
    1183,
    1185,
    1176,
    1146,
    16],⟨areaIndex (6,8,9),true,(46733/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[1162,
    1147,
    1153,
    1161,
    13,
    49,
    48],⟨areaIndex (0,2,9),true,(62519/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1163,
    1148,
    1154,
    1162,
    28,
    46,
    43],⟨areaIndex (0,7,9),true,(238733/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1164,
    1149,
    1155,
    1163,
    13,
    20,
    37],⟨areaIndex (2,5,9),true,(50473/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1165,
    1150,
    1156,
    1164,
    13,
    12,
    37],⟨areaIndex (2,6,9),true,(176141/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1166,
    1151,
    1157,
    1165,
    18,
    19,
    35],⟨areaIndex (5,7,9),true,(43519/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[1162,
    22,
    1158,
    1161,
    25,
    179,
    105],⟨areaIndex (1,7,9),true,(48991/250000)⟩⟩,
    .regular ⟨.polynomial 36,[1216,
    32,
    15],⟨areaIndex (0,2,4),true,(296097/1000000)⟩⟩]
def state142 : List Endpoint := [⟨areaIndex (0,2,4),true,(296097/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(48991/250000)⟩,
    ⟨areaIndex (5,7,9),true,(43519/250000)⟩,
    ⟨areaIndex (2,6,9),true,(176141/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(50473/250000)⟩,
    ⟨areaIndex (0,7,9),true,(238733/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(62519/250000)⟩,
    ⟨areaIndex (6,8,9),true,(46733/500000)⟩] ++ state141
theorem checked142 : replayFast facts clauses state141 steps142 = some state142 := by decide +kernel

def steps143 : List Step := [.regular ⟨.polynomial 19,[1205,
    6,
    1172],⟨areaIndex (0,2,8),true,(109019/250000)⟩⟩,
    .regular ⟨.polynomial 20,[1218,
    32,
    15],⟨areaIndex (0,3,4),true,(17991/50000)⟩⟩,
    .regular ⟨.polynomial 47,[1207,
    31,
    1162],⟨areaIndex (0,3,8),true,(357867/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[1220,
    31,
    16],⟨areaIndex (0,4,7),true,(326249/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[1221,
    1212,
    16],⟨areaIndex (0,4,8),true,(42611/125000)⟩⟩,
    .regular ⟨.polynomial 37,[1222,
    69,
    16],⟨areaIndex (0,4,9),true,(340479/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[1211,
    11,
    1150],⟨areaIndex (0,7,8),true,(424733/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[1198,
    16,
    1174],⟨areaIndex (1,3,5),true,(334349/1000000)⟩⟩]
def state143 : List Endpoint := [⟨areaIndex (1,3,5),true,(334349/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(424733/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(340479/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(42611/125000)⟩,
    ⟨areaIndex (0,4,7),true,(326249/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(357867/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(17991/50000)⟩,
    ⟨areaIndex (0,2,8),true,(109019/250000)⟩] ++ state142
theorem checked143 : replayFast facts clauses state142 steps143 = some state143 := by decide +kernel

def steps144 : List Step := [.regular ⟨.polynomial 56,[1199,
    103,
    40],⟨areaIndex (1,5,8),true,(2051/6250)⟩⟩,
    .regular ⟨.polynomial 38,[1200,
    17,
    134],⟨areaIndex (1,5,9),true,(311463/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[1194,
    11,
    1154],⟨areaIndex (1,7,8),true,(95491/250000)⟩⟩,
    .regular ⟨.polynomial 26,[1183,
    15,
    35],⟨areaIndex (2,5,8),true,(39051/100000)⟩⟩,
    .regular ⟨.polynomial 27,[1184,
    15,
    19],⟨areaIndex (2,6,8),true,(362607/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[1173,
    1176,
    37],⟨areaIndex (3,5,8),true,(140809/500000)⟩⟩,
    .regular ⟨.polynomial 51,[1174,
    29,
    21],⟨areaIndex (3,6,8),true,(75523/250000)⟩⟩,
    .regular ⟨.polynomial 41,[1169,
    45,
    1159],⟨areaIndex (4,7,8),true,(15539/50000)⟩⟩]
def state144 : List Endpoint := [⟨areaIndex (4,7,8),true,(15539/50000)⟩,
    ⟨areaIndex (3,6,8),true,(75523/250000)⟩,
    ⟨areaIndex (3,5,8),true,(140809/500000)⟩,
    ⟨areaIndex (2,6,8),true,(362607/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(39051/100000)⟩,
    ⟨areaIndex (1,7,8),true,(95491/250000)⟩,
    ⟨areaIndex (1,5,9),true,(311463/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(2051/6250)⟩] ++ state143
theorem checked144 : replayFast facts clauses state143 steps144 = some state144 := by decide +kernel

def steps145 : List Step := [.regular ⟨.polynomial 28,[40,
    18,
    1160],⟨areaIndex (5,7,8),true,(181347/500000)⟩⟩,
    .regular ⟨.polynomial 42,[1254,
    15,
    1252,
    37,
    1247],⟨areaIndex (0,1,3),true,(100951/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[1255,
    54,
    1253,
    66,
    1221],⟨areaIndex (0,1,8),true,(50041/250000)⟩⟩,
    .regular ⟨.polynomial 6,[0,
    1189,
    14,
    65,
    1239],⟨areaIndex (1,4,8),true,(123689/500000)⟩⟩,
    .regular ⟨.polynomial 53,[1,
    5,
    1228,
    66,
    1240],⟨areaIndex (1,6,8),true,(8553/62500)⟩⟩,
    .regular ⟨.polynomial 29,[27,
    1189,
    15,
    1201,
    88],⟨areaIndex (2,4,9),true,(124261/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[42,
    1183,
    19,
    1205,
    1203],⟨areaIndex (0,3,7),true,(32573/250000)⟩⟩,
    .regular ⟨.polynomial 43,[23,
    1231,
    22,
    1240,
    1237],⟨areaIndex (0,2,6),true,(100157/1000000)⟩⟩]
def state145 : List Endpoint := [⟨areaIndex (0,2,6),true,(100157/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(32573/250000)⟩,
    ⟨areaIndex (2,4,9),true,(124261/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(8553/62500)⟩,
    ⟨areaIndex (1,4,8),true,(123689/500000)⟩,
    ⟨areaIndex (0,1,8),true,(50041/250000)⟩,
    ⟨areaIndex (0,1,3),true,(100951/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(181347/500000)⟩] ++ state144
theorem checked145 : replayFast facts clauses state144 steps145 = some state145 := by decide +kernel

def steps146 : List Step := [.regular ⟨.polynomial 30,[1236,
    11,
    1232,
    1200,
    1251],⟨areaIndex (5,6,8),true,(49157/500000)⟩⟩,
    .regular ⟨.polynomial 31,[23,
    1233,
    22,
    1242,
    1239],⟨areaIndex (0,3,6),true,(1534/15625)⟩⟩,
    .regular ⟨.polynomial 32,[20,
    36,
    31,
    1194,
    93],⟨areaIndex (4,7,9),true,(62391/500000)⟩⟩,
    .regular ⟨.polynomial 44,[21,
    1187,
    1232,
    1195,
    1180],⟨areaIndex (0,3,9),true,(42967/250000)⟩⟩,
    .regular ⟨.polynomial 45,[141,
    1186,
    1223,
    16,
    1217],⟨areaIndex (2,4,5),true,(140621/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[20,
    1201,
    1213,
    17,
    1229],⟨areaIndex (5,8,9),true,(4781/50000)⟩⟩,
    .regular ⟨.polynomial 46,[20,
    1190,
    1214,
    1193,
    1177],⟨areaIndex (1,3,9),true,(4937/40000)⟩⟩,
    .regular ⟨.polynomial 13,[1226,
    15,
    54,
    1189,
    1223],⟨areaIndex (4,5,7),true,(138263/1000000)⟩⟩]
def state146 : List Endpoint := [⟨areaIndex (4,5,7),true,(138263/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(4937/40000)⟩,
    ⟨areaIndex (5,8,9),true,(4781/50000)⟩,
    ⟨areaIndex (2,4,5),true,(140621/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(42967/250000)⟩,
    ⟨areaIndex (4,7,9),true,(62391/500000)⟩,
    ⟨areaIndex (0,3,6),true,(1534/15625)⟩,
    ⟨areaIndex (5,6,8),true,(49157/500000)⟩] ++ state145
theorem checked146 : replayFast facts clauses state145 steps146 = some state146 := by decide +kernel

def steps147 : List Step := [.regular ⟨.polynomial 35,[50,
    1193,
    1215,
    18,
    1213],⟨areaIndex (3,5,7),true,(227/2000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [32,
    1253] ⟨areaIndex (0,2,3),true,(19761/125000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [22,
    1198] ⟨areaIndex (2,3,5),true,(83923/500000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [22,
    1197] ⟨areaIndex (2,3,6),true,(174303/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1265,
    1212,
    1248,
    12,
    32,
    1214,
    4],⟨areaIndex (4,6,7),true,(3263/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[1266,
    1213,
    1249,
    13,
    31,
    15,
    103],⟨areaIndex (4,6,9),true,(153359/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[1249,
    13,
    1246,
    1250,
    20,
    30,
    84],⟨areaIndex (1,3,6),true,(148351/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[1250,
    14,
    1247,
    1251,
    1271,
    220,
    28],⟨areaIndex (1,6,7),true,(150073/1000000)⟩⟩]
def state147 : List Endpoint := [⟨areaIndex (1,6,7),true,(150073/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(148351/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(153359/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(3263/25000)⟩,
    ⟨areaIndex (2,3,6),true,(174303/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(83923/500000)⟩,
    ⟨areaIndex (0,2,3),true,(19761/125000)⟩,
    ⟨areaIndex (3,5,7),true,(227/2000)⟩] ++ state146
theorem checked147 : replayFast facts clauses state146 steps147 = some state147 := by decide +kernel

def steps148 : List Step := [.regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[1236,
    1200,
    1224,
    9,
    22,
    1260],⟨areaIndex (0,3,9),false,(441983/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[1235,
    1200,
    1232,
    1234,
    1225,
    1195,
    11],⟨areaIndex (6,8,9),true,(93467/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[1211,
    1196,
    1202,
    1210,
    24,
    1277,
    23],⟨areaIndex (0,1,9),true,(162263/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[1212,
    1197,
    1203,
    1211,
    9,
    43,
    42],⟨areaIndex (0,2,9),true,(250079/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1213,
    1198,
    1204,
    1212,
    21,
    40,
    37],⟨areaIndex (0,7,9),true,(47747/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1214,
    1199,
    1205,
    1213,
    10,
    16,
    33],⟨areaIndex (2,5,9),true,(2019/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1215,
    1200,
    1206,
    1214,
    10,
    62,
    33],⟨areaIndex (2,6,9),true,(88071/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1216,
    1201,
    1207,
    1215,
    1214,
    1206,
    22],⟨areaIndex (5,6,9),true,(3767/40000)⟩⟩]
def state148 : List Endpoint := [⟨areaIndex (5,6,9),true,(3767/40000)⟩,
    ⟨areaIndex (2,6,9),true,(88071/500000)⟩,
    ⟨areaIndex (2,5,9),true,(2019/10000)⟩,
    ⟨areaIndex (0,7,9),true,(47747/200000)⟩,
    ⟨areaIndex (0,2,9),true,(250079/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(162263/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(93467/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(441983/1000000)⟩] ++ state147
theorem checked148 : replayFast facts clauses state147 steps148 = some state148 := by decide +kernel

def steps149 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1217,
    1202,
    1208,
    1216,
    15,
    16,
    31],⟨areaIndex (5,7,9),true,(174081/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[1266,
    25,
    65],⟨areaIndex (0,2,4),true,(148049/500000)⟩⟩,
    .regular ⟨.polynomial 19,[1255,
    6,
    1222],⟨areaIndex (0,2,8),true,(436079/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[1268,
    25,
    65],⟨areaIndex (0,3,4),true,(359821/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[1257,
    24,
    1212],⟨areaIndex (0,3,8),true,(89467/250000)⟩⟩,
    .regular ⟨.polynomial 21,[1270,
    81,
    16],⟨areaIndex (0,4,7),true,(261/800)⟩⟩,
    .regular ⟨.polynomial 37,[1271,
    118,
    16],⟨areaIndex (0,4,9),true,(340481/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[1260,
    10,
    1199],⟨areaIndex (0,7,8),true,(84947/200000)⟩⟩]
def state149 : List Endpoint := [⟨areaIndex (0,7,8),true,(84947/200000)⟩,
    ⟨areaIndex (0,4,9),true,(340481/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(261/800)⟩,
    ⟨areaIndex (0,3,8),true,(89467/250000)⟩,
    ⟨areaIndex (0,3,4),true,(359821/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(436079/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(148049/500000)⟩,
    ⟨areaIndex (5,7,9),true,(174081/1000000)⟩] ++ state148
theorem checked149 : replayFast facts clauses state148 steps149 = some state149 := by decide +kernel

def steps150 : List Step := [.regular ⟨.polynomial 48,[1247,
    17,
    1223],⟨areaIndex (1,3,5),true,(334351/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[1241,
    26,
    1217],⟨areaIndex (1,3,8),true,(12377/40000)⟩⟩,
    .regular ⟨.polynomial 50,[1249,
    18,
    1210],⟨areaIndex (1,5,7),true,(336073/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[1250,
    38,
    34],⟨areaIndex (1,5,8),true,(164081/500000)⟩⟩,
    .regular ⟨.polynomial 38,[1251,
    68,
    12],⟨areaIndex (1,5,9),true,(38933/125000)⟩⟩,
    .regular ⟨.polynomial 40,[1233,
    39,
    1215],⟨areaIndex (2,4,8),true,(310261/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[1234,
    16,
    32],⟨areaIndex (2,5,8),true,(9763/25000)⟩⟩,
    .regular ⟨.polynomial 27,[1235,
    16,
    21],⟨areaIndex (2,6,8),true,(362609/1000000)⟩⟩]
def state150 : List Endpoint := [⟨areaIndex (2,6,8),true,(362609/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(9763/25000)⟩,
    ⟨areaIndex (2,4,8),true,(310261/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(38933/125000)⟩,
    ⟨areaIndex (1,5,8),true,(164081/500000)⟩,
    ⟨areaIndex (1,5,7),true,(336073/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(12377/40000)⟩,
    ⟨areaIndex (1,3,5),true,(334351/1000000)⟩] ++ state149
theorem checked150 : replayFast facts clauses state149 steps150 = some state150 := by decide +kernel

def steps151 : List Step := [.regular ⟨.polynomial 58,[1224,
    1227,
    34],⟨areaIndex (3,5,8),true,(14081/50000)⟩⟩,
    .regular ⟨.polynomial 51,[1225,
    80,
    23],⟨areaIndex (3,6,8),true,(302093/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[1220,
    39,
    1210],⟨areaIndex (4,7,8),true,(155391/500000)⟩⟩,
    .regular ⟨.polynomial 28,[37,
    18,
    1211],⟨areaIndex (5,7,8),true,(362701/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[1305,
    16,
    1303,
    34,
    1298],⟨areaIndex (0,1,3),true,(12619/125000)⟩⟩,
    .regular ⟨.polynomial 59,[19,
    1262,
    1286,
    95,
    1303],⟨areaIndex (2,4,6),true,(51471/500000)⟩⟩,
    .regular ⟨.polynomial 53,[51,
    4,
    1278,
    12,
    1290],⟨areaIndex (1,6,8),true,(136849/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[27,
    1239,
    16,
    1251,
    30],⟨areaIndex (2,4,9),true,(62131/500000)⟩⟩]
def state151 : List Endpoint := [⟨areaIndex (2,4,9),true,(62131/500000)⟩,
    ⟨areaIndex (1,6,8),true,(136849/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(51471/500000)⟩,
    ⟨areaIndex (0,1,3),true,(12619/125000)⟩,
    ⟨areaIndex (5,7,8),true,(362701/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(155391/500000)⟩,
    ⟨areaIndex (3,6,8),true,(302093/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(14081/50000)⟩] ++ state150
theorem checked151 : replayFast facts clauses state150 steps151 = some state151 := by decide +kernel

def steps152 : List Step := [.regular ⟨.polynomial 8,[38,
    1233,
    19,
    1255,
    1253],⟨areaIndex (0,3,7),true,(130293/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[23,
    1281,
    22,
    1290,
    1287],⟨areaIndex (0,2,6),true,(50079/500000)⟩⟩,
    .regular ⟨.polynomial 30,[1286,
    10,
    1282,
    1250,
    1301],⟨areaIndex (5,6,8),true,(19663/200000)⟩⟩,
    .regular ⟨.polynomial 32,[20,
    85,
    30,
    1243,
    34],⟨areaIndex (4,7,9),true,(124783/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[1293,
    20,
    22,
    1284,
    1290],⟨areaIndex (0,6,7),true,(102731/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[190,
    1235,
    1272,
    14,
    1266],⟨areaIndex (2,4,5),true,(140623/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[18,
    1250,
    1262,
    15,
    1278],⟨areaIndex (5,8,9),true,(47811/500000)⟩⟩,
    .regular ⟨.polynomial 12,[1274,
    68,
    59,
    20,
    1268],⟨areaIndex (1,4,7),true,(37941/200000)⟩⟩]
def state152 : List Endpoint := [⟨areaIndex (1,4,7),true,(37941/200000)⟩,
    ⟨areaIndex (5,8,9),true,(47811/500000)⟩,
    ⟨areaIndex (2,4,5),true,(140623/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(102731/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(124783/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(19663/200000)⟩,
    ⟨areaIndex (0,2,6),true,(50079/500000)⟩,
    ⟨areaIndex (0,3,7),true,(130293/1000000)⟩] ++ state151
theorem checked152 : replayFast facts clauses state151 steps152 = some state152 := by decide +kernel

def steps153 : List Step := [.regular ⟨.polynomial 13,[1275,
    13,
    0,
    1238,
    1272],⟨areaIndex (4,5,7),true,(17283/125000)⟩⟩,
    .regular ⟨.polynomial 35,[46,
    1242,
    1264,
    16,
    1262],⟨areaIndex (3,5,7),true,(56751/500000)⟩⟩,
    .support 14 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [31,
    1302] ⟨areaIndex (0,2,3),true,(158089/1000000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [21,
    1252] ⟨areaIndex (2,3,4),true,(182711/1000000)⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [21,
    1248] ⟨areaIndex (2,3,5),true,(167851/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[1314,
    1261,
    1297,
    11,
    33,
    1,
    168],⟨areaIndex (3,4,6),true,(84323/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[1315,
    1262,
    1298,
    12,
    81,
    24,
    1244],⟨areaIndex (4,6,8),true,(154889/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[1316,
    1263,
    1299,
    13,
    32,
    15,
    153],⟨areaIndex (4,6,9),true,(1917/12500)⟩⟩]
def state153 : List Endpoint := [⟨areaIndex (4,6,9),true,(1917/12500)⟩,
    ⟨areaIndex (4,6,8),true,(154889/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(84323/500000)⟩,
    ⟨areaIndex (2,3,5),true,(167851/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(182711/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(158089/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(56751/500000)⟩,
    ⟨areaIndex (4,5,7),true,(17283/125000)⟩] ++ state152
theorem checked153 : replayFast facts clauses state152 steps153 = some state153 := by decide +kernel

def steps154 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[1299,
    13,
    1296,
    1300,
    19,
    31,
    30],⟨areaIndex (1,3,6),true,(2318/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[1258,
    1243,
    1249,
    1257,
    6,
    39,
    38],⟨areaIndex (0,2,9),true,(1563/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1259,
    1244,
    1250,
    1258,
    17,
    36,
    34],⟨areaIndex (0,7,9),true,(14921/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1260,
    1245,
    1251,
    1259,
    6,
    13,
    28],⟨areaIndex (2,5,9),true,(12619/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1261,
    1246,
    1252,
    1260,
    56,
    22,
    28],⟨areaIndex (2,6,9),true,(176143/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1262,
    1247,
    1253,
    1261,
    11,
    12,
    25],⟨areaIndex (5,7,9),true,(43521/250000)⟩⟩,
    .regular ⟨.polynomial 36,[1311,
    20,
    24],⟨areaIndex (0,2,4),true,(2961/10000)⟩⟩,
    .regular ⟨.polynomial 19,[1300,
    5,
    1267],⟨areaIndex (0,2,8),true,(5451/12500)⟩⟩]
def state154 : List Endpoint := [⟨areaIndex (0,2,8),true,(5451/12500)⟩,
    ⟨areaIndex (0,2,4),true,(2961/10000)⟩,
    ⟨areaIndex (5,7,9),true,(43521/250000)⟩,
    ⟨areaIndex (2,6,9),true,(176143/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(12619/62500)⟩,
    ⟨areaIndex (0,7,9),true,(14921/62500)⟩,
    ⟨areaIndex (0,2,9),true,(1563/6250)⟩,
    ⟨areaIndex (1,3,6),true,(2318/15625)⟩] ++ state153
theorem checked154 : replayFast facts clauses state153 steps154 = some state154 := by decide +kernel

def steps155 : List Step := [.regular ⟨.polynomial 20,[1313,
    70,
    10],⟨areaIndex (0,3,4),true,(179911/500000)⟩⟩,
    .regular ⟨.polynomial 21,[1314,
    20,
    60],⟨areaIndex (0,4,7),true,(326251/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[1315,
    1306,
    11],⟨areaIndex (0,4,8),true,(340889/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[1316,
    163,
    11],⟨areaIndex (0,4,9),true,(170241/500000)⟩⟩,
    .regular ⟨.polynomial 23,[1305,
    9,
    1244],⟨areaIndex (0,7,8),true,(13273/31250)⟩⟩,
    .regular ⟨.polynomial 48,[1292,
    12,
    1268],⟨areaIndex (1,3,5),true,(20897/62500)⟩⟩,
    .regular ⟨.polynomial 56,[1293,
    31,
    27],⟨areaIndex (1,5,8),true,(82041/250000)⟩⟩,
    .regular ⟨.polynomial 26,[1275,
    11,
    24],⟨areaIndex (2,5,8),true,(195263/500000)⟩⟩]
def state155 : List Endpoint := [⟨areaIndex (2,5,8),true,(195263/500000)⟩,
    ⟨areaIndex (1,5,8),true,(82041/250000)⟩,
    ⟨areaIndex (1,3,5),true,(20897/62500)⟩,
    ⟨areaIndex (0,7,8),true,(13273/31250)⟩,
    ⟨areaIndex (0,4,9),true,(170241/500000)⟩,
    ⟨areaIndex (0,4,8),true,(340889/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(326251/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(179911/500000)⟩] ++ state154
theorem checked155 : replayFast facts clauses state154 steps155 = some state155 := by decide +kernel

def steps156 : List Step := [.regular ⟨.polynomial 27,[1276,
    11,
    62],⟨areaIndex (2,6,8),true,(36261/100000)⟩⟩,
    .regular ⟨.polynomial 58,[1265,
    1268,
    26],⟨areaIndex (3,5,8),true,(140811/500000)⟩⟩,
    .regular ⟨.polynomial 41,[1260,
    30,
    1250],⟨areaIndex (4,7,8),true,(310783/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[28,
    13,
    1251],⟨areaIndex (5,7,8),true,(181353/500000)⟩⟩,
    .regular ⟨.polynomial 29,[18,
    1276,
    8,
    1288,
    67],⟨areaIndex (2,4,9),true,(124263/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[222,
    1267,
    1304,
    5,
    1298],⟨areaIndex (2,4,5),true,(9/64)⟩⟩,
    .regular ⟨.polynomial 57,[7,
    1282,
    1294,
    6,
    1310],⟨areaIndex (5,8,9),true,(95623/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[1306,
    4,
    31,
    1269,
    1303],⟨areaIndex (4,5,7),true,(27653/200000)⟩⟩]
def state156 : List Endpoint := [⟨areaIndex (4,5,7),true,(27653/200000)⟩,
    ⟨areaIndex (5,8,9),true,(95623/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(9/64)⟩,
    ⟨areaIndex (2,4,9),true,(124263/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(181353/500000)⟩,
    ⟨areaIndex (4,7,8),true,(310783/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(140811/500000)⟩,
    ⟨areaIndex (2,6,8),true,(36261/100000)⟩] ++ state155
theorem checked156 : replayFast facts clauses state155 steps156 = some state156 := by decide +kernel

def steps157 : List Step := [.regular ⟨.polynomial 35,[27,
    1273,
    1295,
    6,
    1293],⟨areaIndex (3,5,7),true,(3547/31250)⟩⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [9,
    1277] ⟨areaIndex (2,3,5),true,(167853/1000000)⟩,
    .support 18 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [9,
    1276] ⟨areaIndex (2,3,6),true,(5447/31250)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[1344,
    1291,
    1327,
    41,
    15,
    6,
    181],⟨areaIndex (4,6,9),true,(153361/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[1285,
    1270,
    1276,
    1284,
    33,
    21,
    20],⟨areaIndex (0,2,9),true,(250081/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[1286,
    1271,
    1277,
    1285,
    44,
    19,
    16],⟨areaIndex (0,7,9),true,(238737/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1287,
    1272,
    1278,
    1286,
    4,
    8,
    14],⟨areaIndex (2,5,9),true,(201907/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[1288,
    1273,
    1279,
    1287,
    4,
    49,
    14],⟨areaIndex (2,6,9),true,(11009/62500)⟩⟩]
def state157 : List Endpoint := [⟨areaIndex (2,6,9),true,(11009/62500)⟩,
    ⟨areaIndex (2,5,9),true,(201907/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(238737/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(250081/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(153361/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(5447/31250)⟩,
    ⟨areaIndex (2,3,5),true,(167853/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(3547/31250)⟩] ++ state156
theorem checked157 : replayFast facts clauses state156 steps157 = some state157 := by decide +kernel

def steps158 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1289,
    1274,
    1280,
    1288,
    7,
    8,
    12],⟨areaIndex (5,7,9),true,(87043/500000)⟩⟩,
    .regular ⟨.polynomial 19,[1326,
    4,
    1293],⟨areaIndex (0,2,8),true,(436081/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[1339,
    186,
    6],⟨areaIndex (0,4,9),true,(340483/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[1328,
    5,
    1267],⟨areaIndex (0,7,8),true,(424737/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[1296,
    5,
    13],⟨areaIndex (2,5,8),true,(39053/100000)⟩⟩,
    .regular ⟨.polynomial 27,[1297,
    5,
    83],⟨areaIndex (2,6,8),true,(362611/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[1286,
    1289,
    15],⟨areaIndex (3,5,8),true,(281623/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[16,
    6,
    1271],⟨areaIndex (5,7,8),true,(362709/1000000)⟩⟩]
def state158 : List Endpoint := [⟨areaIndex (5,7,8),true,(362709/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(281623/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(362611/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(39053/100000)⟩,
    ⟨areaIndex (0,7,8),true,(424737/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(340483/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(436081/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(87043/500000)⟩] ++ state157
theorem checked158 : replayFast facts clauses state157 steps158 = some state158 := by decide +kernel

def steps159 : List Step := [.regular ⟨.polynomial 44,[5,
    1288,
    1333,
    1296,
    1281],⟨areaIndex (0,3,9),true,(17187/100000)⟩⟩,
    .regular ⟨.polynomial 45,[242,
    1287,
    1324,
    4,
    1318],⟨areaIndex (2,4,5),true,(70313/500000)⟩⟩,
    .regular ⟨.polynomial 35,[16,
    1291,
    1313,
    3,
    1311],⟨areaIndex (3,5,7),true,(22701/200000)⟩⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [6,
    1295] ⟨areaIndex (2,3,5),true,(33571/200000)⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1301,
    1286,
    1292,
    1300,
    0,
    2,
    7],⟨areaIndex (2,5,9),true,(201909/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1302,
    1287,
    1293,
    1301,
    2,
    21,
    5],⟨areaIndex (5,7,9),true,(174087/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[1339,
    5,
    1294],⟨areaIndex (0,3,8),true,(35787/100000)⟩⟩,
    .regular ⟨.polynomial 26,[1307,
    2,
    24],⟨areaIndex (2,5,8),true,(97633/250000)⟩⟩]
def state159 : List Endpoint := [⟨areaIndex (2,5,8),true,(97633/250000)⟩,
    ⟨areaIndex (0,3,8),true,(35787/100000)⟩,
    ⟨areaIndex (5,7,9),true,(174087/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(201909/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(33571/200000)⟩,
    ⟨areaIndex (3,5,7),true,(22701/200000)⟩,
    ⟨areaIndex (2,4,5),true,(70313/500000)⟩,
    ⟨areaIndex (0,3,9),true,(17187/100000)⟩] ++ state158
theorem checked159 : replayFast facts clauses state158 steps159 = some state159 := by decide +kernel

def steps160 : List Step := [.regular ⟨.polynomial 28,[25,
    2,
    1280],⟨areaIndex (5,7,8),true,(36271/100000)⟩⟩,
    .regular ⟨.polynomial 45,[250,
    1295,
    1332,
    1,
    1326],⟨areaIndex (2,4,5),true,(140627/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[35,
    1310,
    1322,
    2,
    1338],⟨areaIndex (5,8,9),true,(11953/125000)⟩⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [3,
    1303] ⟨areaIndex (2,3,5),true,(10491/62500)⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1309,
    1294,
    1300,
    1308,
    0,
    2,
    4],⟨areaIndex (2,5,9),true,(20191/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1310,
    1295,
    1301,
    1309,
    10,
    29,
    4],⟨areaIndex (5,7,9),true,(21761/125000)⟩⟩,
    .regular ⟨.polynomial 26,[1314,
    1,
    3],⟨areaIndex (2,5,8),true,(195267/500000)⟩⟩,
    .regular ⟨.polynomial 58,[1303,
    1306,
    4],⟨areaIndex (3,5,8),true,(35203/125000)⟩⟩]
def state160 : List Endpoint := [⟨areaIndex (3,5,8),true,(35203/125000)⟩,
    ⟨areaIndex (2,5,8),true,(195267/500000)⟩,
    ⟨areaIndex (5,7,9),true,(21761/125000)⟩,
    ⟨areaIndex (2,5,9),true,(20191/100000)⟩,
    ⟨areaIndex (2,3,5),true,(10491/62500)⟩,
    ⟨areaIndex (5,8,9),true,(11953/125000)⟩,
    ⟨areaIndex (2,4,5),true,(140627/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(36271/100000)⟩] ++ state159
theorem checked160 : replayFast facts clauses state159 steps160 = some state160 := by decide +kernel

def steps161 : List Step := [.regular ⟨.polynomial 28,[5,
    2,
    1288],⟨areaIndex (5,7,8),true,(45339/125000)⟩⟩,
    .regular ⟨.polynomial 35,[5,
    1306,
    1328,
    1,
    1326],⟨areaIndex (3,5,7),true,(56753/500000)⟩⟩,
    .support 17 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [3,
    1310] ⟨areaIndex (2,3,5),true,(167857/1000000)⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1316,
    1301,
    1307,
    1315,
    0,
    9,
    4],⟨areaIndex (2,5,9),true,(201911/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1317,
    1302,
    1308,
    1316,
    2,
    36,
    3],⟨areaIndex (5,7,9),true,(174089/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[1321,
    1,
    10],⟨areaIndex (2,5,8),true,(78107/200000)⟩⟩,
    .regular ⟨.polynomial 28,[11,
    1,
    1294],⟨areaIndex (5,7,8),true,(362713/1000000)⟩⟩]
def state161 : List Endpoint := [⟨areaIndex (5,7,8),true,(362713/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(78107/200000)⟩,
    ⟨areaIndex (5,7,9),true,(174089/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(201911/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(167857/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(56753/500000)⟩,
    ⟨areaIndex (5,7,8),true,(45339/125000)⟩] ++ state160
theorem checked161 : replayFast facts clauses state160 steps161 = some state161 := by decide +kernel

def bounds : List Endpoint := state161

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage77Coordinates.final_holds S ht hg
  have hs := Context27.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed93 S ht hg hbox hs,
      seed92 S ht hg hbox hs,
      seed91 S ht hg hbox hs,
      seed90 S ht hg hbox hs,
      seed89 S ht hg hbox hs,
      seed88 S ht hg hbox hs,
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
      clause52_holds S hs,
      clause53_holds S hs,
      clause54_holds S hs,
      clause55_holds S hs,
      clause56_holds S hs,
      clause57_holds S hs,
      clause58_holds S hs,
      clause59_holds S hs,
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
  have h159 := replayFast_sound hs S.domain.area_vars hc h158 checked158
  have h160 := replayFast_sound hs S.domain.area_vars hc h159 checked159
  have h161 := replayFast_sound hs S.domain.area_vars hc h160 checked160
  have h162 := replayFast_sound hs S.domain.area_vars hc h161 checked161
  exact h162

theorem bound59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,5,9),false,(182181/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound191 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (3,6,8),false,(17/32)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound211 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (4,6,8),false,(61731/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound219 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (4,8,9),false,(733/3125)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound223 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (5,6,8),false,(308519/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound231 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (5,8,9),false,(7619/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound233 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (6,7,8),false,(357633/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound242 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,2,9),false,(512973/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound275 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,7,9),false,(305751/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound276 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,7,9),false,(579321/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1632 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,9),false,(434517/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1849 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,3,9),false,(35141/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1883 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,2,5),true,(85131/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1918 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (3,4,5),true,(131437/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1927 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,2,3),true,(164303/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1946 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (4,5,9),true,(25313/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1949 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,6,9),true,(47061/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1959 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,2,9),true,(14563/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1975 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,2,8),true,(6547/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2003 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,2,4),true,(201141/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2064 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,7,8),true,(95491/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2074 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,1,8),true,(50041/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2082 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,3,6),true,(1534/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2089 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,9),true,(4937/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2108 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,3,9),false,(441983/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2109 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (6,8,9),true,(93467/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2110 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,1,9),true,(162263/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2132 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,8),true,(12377/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2133 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,5,7),true,(336073/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2135 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,5,9),true,(38933/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2149 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,3,7),true,(130293/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2150 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,2,6),true,(50079/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2154 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,6,7),true,(102731/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2160 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,4,7),true,(37941/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2166 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,2,3),true,(158089/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2185 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,2,4),true,(2961/10000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2188 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,3,4),true,(179911/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2190 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,4,7),true,(326251/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2191 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,4,8),true,(340889/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2196 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,5),true,(20897/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2211 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (4,5,7),true,(27653/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2215 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,3,6),true,(5447/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2218 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,2,9),true,(250081/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2219 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,7,9),true,(238737/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2224 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,2,8),true,(436081/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2225 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,4,9),true,(340483/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2226 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,7,8),true,(424737/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2229 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,6,8),true,(362611/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2233 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,3,9),true,(17187/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2241 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,3,8),true,(35787/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2255 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (3,5,7),true,(56753/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2256 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,3,5),true,(167857/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2257 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,5,9),true,(201911/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2259 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,5,8),true,(78107/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2260 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (5,7,8),true,(362713/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage77Areas
