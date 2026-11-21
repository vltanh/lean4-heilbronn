module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage16Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage17Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 17 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage17Areas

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
local notation "facts" => Context8.facts

theorem previous16 (hg : AllHold (SFact.Holds W) Context8.given) :
    AllHold (SFact.Holds W) Context8.given := by
  have hn : Context8.given.all (Context8.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(932746037/2000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (932746037/2000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(144053/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound911 S ht (previous16 hg)

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),false,(597269962847/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,9) true false [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12])] (597269962847/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (34948624513/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(186597/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1077 S ht (previous16 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(20901/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1078 S ht (previous16 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(367361/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1094 S ht (previous16 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(187419/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1080 S ht (previous16 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (2547412821/3906250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(165121/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1095 S ht (previous16 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(25711/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1084 S ht (previous16 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(162587/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1096 S ht (previous16 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(2321/6250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound988 S ht (previous16 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(82203/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1044 S ht (previous16 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(6027/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound600 S ht (previous16 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(53163/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound579 S ht (previous16 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(168867/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1057 S ht (previous16 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(6109/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1085 S ht (previous16 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(1744/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1026 S ht (previous16 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(39117/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound847 S ht (previous16 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(73837/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound627 S ht (previous16 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(23584897877/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (23584897877/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(6027/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound603 S ht (previous16 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(51053/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound908 S ht (previous16 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(46559/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound617 S ht (previous16 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(106403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound668 S ht (previous16 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(168867/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1058 S ht (previous16 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(8961/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1046 S ht (previous16 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(6297/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound1005 S ht (previous16 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),false,(733/3125)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage16Areas.bound256 S ht (previous16 hg)

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage17Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),false,(733/3125)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(6297/62500)⟩,
    ⟨areaIndex (2,4,8),true,(8961/31250)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(168867/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(106403/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(46559/500000)⟩,
    ⟨areaIndex (1,6,9),true,(51053/500000)⟩,
    ⟨areaIndex (1,5,7),true,(6027/20000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(23584897877/31250000000)⟩,
    ⟨areaIndex (1,4,7),true,(73837/500000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),true,(39117/125000)⟩,
    ⟨areaIndex (1,3,9),true,(1744/15625)⟩,
    ⟨areaIndex (1,3,8),true,(6109/62500)⟩,
    ⟨areaIndex (1,3,4),true,(168867/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(53163/500000)⟩,
    ⟨areaIndex (1,2,8),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(6027/20000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(82203/250000)⟩,
    ⟨areaIndex (0,7,8),true,(2321/6250)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(162587/500000)⟩,
    ⟨areaIndex (0,4,6),true,(25711/250000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),true,(165121/500000)⟩,
    ⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩,
    ⟨areaIndex (0,3,8),true,(187419/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),true,(367361/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(20901/62500)⟩,
    ⟨areaIndex (0,2,8),true,(186597/500000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩,
    ⟨areaIndex (0,1,9),false,(597269962847/1000000000000)⟩,
    ⟨areaIndex (0,1,9),true,(144053/500000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(932746037/2000000000)⟩]

def relation0 : Relation := .affine (0,2,6,8)
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .affine (0,2,6,9)
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .affine (0,3,6,8)
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .affine (0,3,6,9)
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .affine (0,6,7,8)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (0,6,7,9)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .affine (1,4,5,6)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .affine (0,3,4,6)
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .affine (0,4,6,7)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .affine (0,4,8,9)
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨0,3,4,6,8⟩
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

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
    clause13]

def steps0 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[50,
    20,
    36,
    49,
    44,
    26,
    10],⟨areaIndex (2,6,8),true,(18751/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[51,
    21,
    37,
    50,
    44,
    26,
    10],⟨areaIndex (2,6,9),true,(4643/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[52,
    22,
    38,
    51,
    42,
    25,
    9],⟨areaIndex (3,6,8),true,(23643/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[53,
    23,
    39,
    52,
    41,
    25,
    9],⟨areaIndex (3,6,9),true,(144413/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[54,
    24,
    40,
    53,
    34,
    18,
    6],⟨areaIndex (6,7,8),true,(185669/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[55,
    25,
    41,
    54,
    34,
    18,
    6],⟨areaIndex (6,7,9),true,(142979/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[53,
    21,
    37,
    55,
    43,
    27,
    9],⟨areaIndex (4,5,6),true,(25449/200000)⟩⟩,
    .regular ⟨.polynomial 0,[52,
    39,
    6],⟨areaIndex (0,2,8),true,(37351/100000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,2,8),true,(37351/100000)⟩,
    ⟨areaIndex (4,5,6),true,(25449/200000)⟩,
    ⟨areaIndex (6,7,9),true,(142979/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(185669/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(144413/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(23643/125000)⟩,
    ⟨areaIndex (2,6,9),true,(4643/31250)⟩,
    ⟨areaIndex (2,6,8),true,(18751/100000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 1,[53,
    39,
    6],⟨areaIndex (0,2,9),true,(20911/62500)⟩⟩,
    .regular ⟨.polynomial 2,[50,
    41,
    6],⟨areaIndex (0,3,8),true,(46893/125000)⟩⟩,
    .regular ⟨.polynomial 3,[51,
    41,
    6],⟨areaIndex (0,3,9),true,(330413/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[44,
    43,
    6],⟨areaIndex (0,7,8),true,(371669/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[45,
    43,
    6],⟨areaIndex (0,7,9),true,(328979/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[30,
    33,
    6],⟨areaIndex (1,4,5),true,(62649/200000)⟩⟩,
    .regular ⟨.polynomial 7,[3,
    14,
    42,
    20,
    19],⟨areaIndex (0,4,9),true,(167877/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[39,
    19,
    1,
    22,
    33],⟨areaIndex (3,4,5),true,(136607/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,4,5),true,(136607/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(167877/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(62649/200000)⟩,
    ⟨areaIndex (0,7,9),true,(328979/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(371669/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(330413/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(46893/125000)⟩,
    ⟨areaIndex (0,2,9),true,(20911/62500)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 9,[2,
    18,
    35,
    20,
    34],⟨areaIndex (4,5,7),true,(33499/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[67,
    37,
    53,
    66,
    9,
    43,
    27],⟨areaIndex (2,6,8),true,(187573/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[68,
    38,
    54,
    67,
    9,
    43,
    27],⟨areaIndex (2,6,9),true,(2322/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[69,
    39,
    55,
    68,
    9,
    42,
    26],⟨areaIndex (3,6,8),true,(37841/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[70,
    40,
    56,
    69,
    9,
    42,
    26],⟨areaIndex (3,6,9),true,(144447/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[71,
    41,
    57,
    70,
    9,
    35,
    23],⟨areaIndex (6,7,8),true,(185731/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[72,
    42,
    58,
    71,
    9,
    35,
    23],⟨areaIndex (6,7,9),true,(35753/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[70,
    38,
    54,
    72,
    60,
    9,
    26],⟨areaIndex (4,5,6),true,(63647/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,5,6),true,(63647/500000)⟩,
    ⟨areaIndex (6,7,9),true,(35753/250000)⟩,
    ⟨areaIndex (6,7,8),true,(185731/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(144447/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(37841/200000)⟩,
    ⟨areaIndex (2,6,9),true,(2322/15625)⟩,
    ⟨areaIndex (2,6,8),true,(187573/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(33499/250000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[70,
    32,
    58,
    69,
    66,
    36,
    8],⟨areaIndex (3,4,6),true,(171601/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[71,
    33,
    59,
    70,
    60,
    36,
    8],⟨areaIndex (4,6,7),true,(25869/200000)⟩⟩,
    .regular ⟨.polynomial 0,[71,
    58,
    8],⟨areaIndex (0,2,8),true,(373573/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[72,
    58,
    8],⟨areaIndex (0,2,9),true,(20913/62500)⟩⟩,
    .regular ⟨.polynomial 10,[64,
    69,
    3],⟨areaIndex (0,3,4),true,(73489/200000)⟩⟩,
    .regular ⟨.polynomial 2,[70,
    61,
    9],⟨areaIndex (0,3,8),true,(75041/200000)⟩⟩,
    .regular ⟨.polynomial 3,[71,
    61,
    9],⟨areaIndex (0,3,9),true,(330447/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[67,
    64,
    5],⟨areaIndex (0,4,7),true,(325189/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,4,7),true,(325189/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(330447/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(75041/200000)⟩,
    ⟨areaIndex (0,3,4),true,(73489/200000)⟩,
    ⟨areaIndex (0,2,9),true,(20913/62500)⟩,
    ⟨areaIndex (0,2,8),true,(373573/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(25869/200000)⟩,
    ⟨areaIndex (3,4,6),true,(171601/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 12,[60,
    17,
    32],⟨areaIndex (0,4,8),true,(353877/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[66,
    65,
    11],⟨areaIndex (0,7,8),true,(371731/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[67,
    65,
    11],⟨areaIndex (0,7,9),true,(82253/250000)⟩⟩,
    .regular ⟨.polynomial 6,[52,
    55,
    11],⟨areaIndex (1,4,5),true,(156647/500000)⟩⟩,
    .regular ⟨.polynomial 13,[7,
    68,
    77,
    3,
    75],⟨areaIndex (0,4,6),true,(51433/500000)⟩⟩,
    .regular ⟨.polynomial 7,[6,
    37,
    65,
    43,
    42],⟨areaIndex (0,4,9),true,(167891/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[62,
    42,
    2,
    45,
    56],⟨areaIndex (3,4,5),true,(1093/8000)⟩⟩,
    .regular ⟨.polynomial 9,[3,
    41,
    58,
    43,
    57],⟨areaIndex (4,5,7),true,(67007/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,5,7),true,(67007/500000)⟩,
    ⟨areaIndex (3,4,5),true,(1093/8000)⟩,
    ⟨areaIndex (0,4,9),true,(167891/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(51433/500000)⟩,
    ⟨areaIndex (1,4,5),true,(156647/500000)⟩,
    ⟨areaIndex (0,7,9),true,(82253/250000)⟩,
    ⟨areaIndex (0,7,8),true,(371731/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(353877/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[90,
    60,
    3,
    89,
    13,
    66,
    50],⟨areaIndex (2,6,8),true,(37517/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[91,
    61,
    4,
    90,
    13,
    66,
    50],⟨areaIndex (2,6,9),true,(74307/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[92,
    62,
    5,
    91,
    12,
    65,
    49],⟨areaIndex (3,6,8),true,(189217/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[93,
    63,
    6,
    92,
    12,
    65,
    49],⟨areaIndex (3,6,9),true,(28891/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[94,
    64,
    7,
    93,
    10,
    58,
    46],⟨areaIndex (6,7,8),true,(185743/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[95,
    65,
    8,
    94,
    10,
    58,
    46],⟨areaIndex (6,7,9),true,(143019/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[93,
    61,
    77,
    95,
    83,
    10,
    49],⟨areaIndex (4,5,6),true,(127301/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[93,
    55,
    81,
    92,
    18,
    59,
    8],⟨areaIndex (3,4,6),true,(85813/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,6),true,(85813/500000)⟩,
    ⟨areaIndex (4,5,6),true,(127301/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(143019/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(185743/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(28891/200000)⟩,
    ⟨areaIndex (3,6,8),true,(189217/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(74307/500000)⟩,
    ⟨areaIndex (2,6,8),true,(37517/200000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[94,
    56,
    82,
    93,
    16,
    59,
    8],⟨areaIndex (4,6,7),true,(2587/20000)⟩⟩,
    .regular ⟨.polynomial 0,[94,
    81,
    8],⟨areaIndex (0,2,8),true,(74717/200000)⟩⟩,
    .regular ⟨.polynomial 1,[95,
    81,
    8],⟨areaIndex (0,2,9),true,(167307/500000)⟩⟩,
    .regular ⟨.polynomial 10,[14,
    92,
    3],⟨areaIndex (0,3,4),true,(91873/250000)⟩⟩,
    .regular ⟨.polynomial 2,[93,
    84,
    9],⟨areaIndex (0,3,8),true,(375217/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[94,
    84,
    9],⟨areaIndex (0,3,9),true,(66091/200000)⟩⟩,
    .regular ⟨.polynomial 11,[17,
    87,
    5],⟨areaIndex (0,4,7),true,(10163/31250)⟩⟩,
    .regular ⟨.polynomial 12,[83,
    17,
    55],⟨areaIndex (0,4,8),true,(353891/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,4,8),true,(353891/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(10163/31250)⟩,
    ⟨areaIndex (0,3,9),true,(66091/200000)⟩,
    ⟨areaIndex (0,3,8),true,(375217/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(91873/250000)⟩,
    ⟨areaIndex (0,2,9),true,(167307/500000)⟩,
    ⟨areaIndex (0,2,8),true,(74717/200000)⟩,
    ⟨areaIndex (4,6,7),true,(2587/20000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 4,[89,
    88,
    11],⟨areaIndex (0,7,8),true,(371743/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[90,
    88,
    11],⟨areaIndex (0,7,9),true,(329019/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[75,
    78,
    11],⟨areaIndex (1,4,5),true,(313301/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[7,
    91,
    100,
    3,
    98],⟨areaIndex (0,4,6),true,(51437/500000)⟩⟩,
    .regular ⟨.polynomial 7,[6,
    60,
    88,
    66,
    65],⟨areaIndex (0,4,9),true,(83947/500000)⟩⟩,
    .regular ⟨.polynomial 8,[85,
    65,
    2,
    68,
    79],⟨areaIndex (3,4,5),true,(34157/250000)⟩⟩,
    .regular ⟨.polynomial 9,[3,
    64,
    81,
    66,
    80],⟨areaIndex (4,5,7),true,(2094/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[113,
    83,
    3,
    112,
    13,
    89,
    73],⟨areaIndex (2,6,8),true,(46897/250000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,6,8),true,(46897/250000)⟩,
    ⟨areaIndex (4,5,7),true,(2094/15625)⟩,
    ⟨areaIndex (3,4,5),true,(34157/250000)⟩,
    ⟨areaIndex (0,4,9),true,(83947/500000)⟩,
    ⟨areaIndex (0,4,6),true,(51437/500000)⟩,
    ⟨areaIndex (1,4,5),true,(313301/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(329019/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(371743/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[114,
    84,
    4,
    113,
    13,
    89,
    73],⟨areaIndex (2,6,9),true,(18577/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[115,
    85,
    5,
    114,
    12,
    88,
    72],⟨areaIndex (3,6,8),true,(189219/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[116,
    86,
    6,
    115,
    12,
    88,
    72],⟨areaIndex (3,6,9),true,(144457/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[117,
    87,
    7,
    116,
    10,
    81,
    69],⟨areaIndex (6,7,8),true,(37149/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[118,
    88,
    8,
    117,
    10,
    81,
    69],⟨areaIndex (6,7,9),true,(143021/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[116,
    84,
    100,
    118,
    106,
    10,
    72],⟨areaIndex (4,5,6),true,(63651/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[116,
    78,
    104,
    115,
    18,
    82,
    8],⟨areaIndex (3,4,6),true,(85817/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[117,
    79,
    105,
    116,
    16,
    82,
    8],⟨areaIndex (4,6,7),true,(64677/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (4,6,7),true,(64677/500000)⟩,
    ⟨areaIndex (3,4,6),true,(85817/500000)⟩,
    ⟨areaIndex (4,5,6),true,(63651/500000)⟩,
    ⟨areaIndex (6,7,9),true,(143021/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(37149/200000)⟩,
    ⟨areaIndex (3,6,9),true,(144457/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(189219/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(18577/125000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 0,[117,
    104,
    8],⟨areaIndex (0,2,8),true,(93397/250000)⟩⟩,
    .regular ⟨.polynomial 1,[118,
    104,
    8],⟨areaIndex (0,2,9),true,(41827/125000)⟩⟩,
    .regular ⟨.polynomial 10,[14,
    115,
    3],⟨areaIndex (0,3,4),true,(91877/250000)⟩⟩,
    .regular ⟨.polynomial 2,[116,
    107,
    9],⟨areaIndex (0,3,8),true,(375219/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[117,
    107,
    9],⟨areaIndex (0,3,9),true,(330457/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[17,
    110,
    5],⟨areaIndex (0,4,7),true,(81307/250000)⟩⟩,
    .regular ⟨.polynomial 12,[106,
    17,
    78],⟨areaIndex (0,4,8),true,(176947/500000)⟩⟩,
    .regular ⟨.polynomial 4,[112,
    111,
    11],⟨areaIndex (0,7,8),true,(74349/200000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,7,8),true,(74349/200000)⟩,
    ⟨areaIndex (0,4,8),true,(176947/500000)⟩,
    ⟨areaIndex (0,4,7),true,(81307/250000)⟩,
    ⟨areaIndex (0,3,9),true,(330457/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(375219/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(91877/250000)⟩,
    ⟨areaIndex (0,2,9),true,(41827/125000)⟩,
    ⟨areaIndex (0,2,8),true,(93397/250000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 5,[113,
    111,
    11],⟨areaIndex (0,7,9),true,(329021/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[98,
    101,
    11],⟨areaIndex (1,4,5),true,(156651/500000)⟩⟩,
    .regular ⟨.polynomial 13,[7,
    114,
    123,
    3,
    121],⟨areaIndex (0,4,6),true,(102877/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[6,
    83,
    111,
    89,
    88],⟨areaIndex (0,4,9),true,(33579/200000)⟩⟩,
    .regular ⟨.polynomial 9,[2,
    86,
    103,
    88,
    102],⟨areaIndex (4,5,7),true,(134017/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[135,
    105,
    2,
    134,
    9,
    108,
    92],⟨areaIndex (3,6,8),true,(9461/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[136,
    106,
    3,
    135,
    9,
    108,
    92],⟨areaIndex (3,6,9),true,(72229/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[137,
    107,
    4,
    136,
    7,
    101,
    89],⟨areaIndex (6,7,8),true,(92873/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (6,7,8),true,(92873/500000)⟩,
    ⟨areaIndex (3,6,9),true,(72229/500000)⟩,
    ⟨areaIndex (3,6,8),true,(9461/50000)⟩,
    ⟨areaIndex (4,5,7),true,(134017/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(33579/200000)⟩,
    ⟨areaIndex (0,4,6),true,(102877/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(156651/500000)⟩,
    ⟨areaIndex (0,7,9),true,(329021/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[134,
    96,
    122,
    133,
    13,
    100,
    26],⟨areaIndex (3,4,6),true,(42909/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[135,
    97,
    123,
    134,
    11,
    100,
    4],⟨areaIndex (4,6,7),true,(25871/200000)⟩⟩,
    .regular ⟨.polynomial 10,[7,
    131,
    1],⟨areaIndex (0,3,4),true,(367513/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[132,
    123,
    5],⟨areaIndex (0,3,8),true,(18761/50000)⟩⟩,
    .regular ⟨.polynomial 3,[133,
    123,
    5],⟨areaIndex (0,3,9),true,(165229/500000)⟩⟩,
    .regular ⟨.polynomial 11,[10,
    126,
    3],⟨areaIndex (0,4,7),true,(20327/62500)⟩⟩,
    .regular ⟨.polynomial 12,[122,
    10,
    94],⟨areaIndex (0,4,8),true,(70779/200000)⟩⟩,
    .regular ⟨.polynomial 4,[128,
    127,
    7],⟨areaIndex (0,7,8),true,(185873/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,7,8),true,(185873/500000)⟩,
    ⟨areaIndex (0,4,8),true,(70779/200000)⟩,
    ⟨areaIndex (0,4,7),true,(20327/62500)⟩,
    ⟨areaIndex (0,3,9),true,(165229/500000)⟩,
    ⟨areaIndex (0,3,8),true,(18761/50000)⟩,
    ⟨areaIndex (0,3,4),true,(367513/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(25871/200000)⟩,
    ⟨areaIndex (3,4,6),true,(42909/250000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 13,[5,
    128,
    137,
    1,
    135],⟨areaIndex (0,4,6),true,(51439/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[143,
    105,
    131,
    142,
    6,
    109,
    35],⟨areaIndex (3,4,6),true,(171637/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[144,
    106,
    132,
    143,
    4,
    109,
    13],⟨areaIndex (4,6,7),true,(32339/250000)⟩⟩,
    .regular ⟨.polynomial 10,[2,
    140,
    1],⟨areaIndex (0,3,4),true,(73503/200000)⟩⟩,
    .regular ⟨.polynomial 11,[3,
    133,
    1],⟨areaIndex (0,4,7),true,(162617/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,4,7),true,(162617/500000)⟩,
    ⟨areaIndex (0,3,4),true,(73503/200000)⟩,
    ⟨areaIndex (4,6,7),true,(32339/250000)⟩,
    ⟨areaIndex (3,4,6),true,(171637/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(51439/500000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def bounds : List Endpoint := state12

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage17Coordinates.final_holds S ht hg
  have hs := Context8.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed50 S ht hg hbox hs,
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
  exact h13

theorem bound14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,1,9),true,(144053/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,5),true,(6027/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,9),true,(53163/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,4),true,(168867/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound94 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,8),true,(6109/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound96 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,9),true,(1744/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound102 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,4,7),true,(73837/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound110 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,5,7),true,(6027/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound120 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,6,9),true,(51053/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound122 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,7,8),true,(46559/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound124 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,7,9),true,(106403/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound128 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,3,4),true,(168867/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound146 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,4,8),true,(8961/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound148 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,4,9),true,(6297/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound199 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (3,8,9),false,(733/3125)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound420 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,8),true,(93397/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound421 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,9),true,(41827/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound428 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,7,9),true,(329021/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound429 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,4,5),true,(156651/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound458 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,8),true,(18761/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound459 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,9),true,(165229/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound462 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,7,8),true,(185873/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound465 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,6),true,(51439/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound476 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,4),true,(73503/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound477 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,7),true,(162617/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage17Areas
