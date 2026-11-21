module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage78Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage79Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 79 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage79Areas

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

theorem previous78 (hg : AllHold (SFact.Holds W) Context27.given) :
    AllHold (SFact.Holds W) Context27.given := by
  have hn : Context27.given.all (Context27.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(22242582311/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (22242582311/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),true,(200173/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound726 S ht (previous78 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(32463/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1046 S ht (previous78 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(158321/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1014 S ht (previous78 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(297769/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound988 S ht (previous78 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(96047998623/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (96047998623/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (34948624513/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(50237/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound959 S ht (previous78 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(436721/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1051 S ht (previous78 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(9137906503/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (9137906503/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(17993/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1026 S ht (previous78 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(357927/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1027 S ht (previous78 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (2547412821/3906250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(171927/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1009 S ht (previous78 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(44197/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound844 S ht (previous78 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(326297/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound935 S ht (previous78 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(68183/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound994 S ht (previous78 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(67984781/100000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (67984781/100000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(85157/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1052 S ht (previous78 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),false,(144402968431/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,9) false false [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12])] (144402968431/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(144373/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound938 S ht (previous78 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(216737/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (216737/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),false,(182181/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound59 S ht (previous78 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(23531/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound846 S ht (previous78 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(212401/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1028 S ht (previous78 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),false,(305751/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound69 S ht (previous78 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(164303/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound72 S ht (previous78 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),false,(214248504987/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,3) true false [((1),[2,3]),
    ((-1),[1,3])] (214248504987/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(40233/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound819 S ht (previous78 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(85131/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound76 S ht (previous78 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(6547/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound82 S ht (previous78 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(698973/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (698973/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(14563/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound84 S ht (previous78 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),false,(512973/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound85 S ht (previous78 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(83611/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1053 S ht (previous78 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(14957/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound964 S ht (previous78 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(309531/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound942 S ht (previous78 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(123531/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound896 S ht (previous78 hg)

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(434517/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound97 S ht (previous78 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(81111/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1058 S ht (previous78 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(13443/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound618 S ht (previous78 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(1)⟩ : Endpoint).Holds (areaVars W) := by
  exact (S.domain.area_vars (areaIndex (1,5,8))).2

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(311811/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound944 S ht (previous78 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(190993/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound999 S ht (previous78 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),false,(579321/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound125 S ht (previous78 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(168019/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1077 S ht (previous78 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(174869/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1043 S ht (previous78 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(3682767397/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (3682767397/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),false,(35141/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound139 S ht (previous78 hg)

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(140733/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1082 S ht (previous78 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),false,(499423/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound978 S ht (previous78 hg)

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),false,(721/1000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,4,8) false false [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2])] (721/1000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(6108/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1080 S ht (previous78 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(202089/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1078 S ht (previous78 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),true,(181893/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1056 S ht (previous78 hg)

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(65723/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound823 S ht (previous78 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(168671/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1017 S ht (previous78 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(5833/10000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (5833/10000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),false,(104153/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound760 S ht (previous78 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),false,(17/32)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound191 S ht (previous78 hg)

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(48401/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound838 S ht (previous78 hg)

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(27659/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1040 S ht (previous78 hg)

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(63283/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound587 S ht (previous78 hg)

theorem seed88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(30983/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound976 S ht (previous78 hg)

theorem seed89 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),false,(61731/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound211 S ht (previous78 hg)

theorem seed90 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(4797/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1044 S ht (previous78 hg)

theorem seed91 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed92 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(733/3125)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound219 S ht (previous78 hg)

theorem seed93 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(308519/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound223 S ht (previous78 hg)

theorem seed94 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(174219/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1079 S ht (previous78 hg)

theorem seed95 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),false,(7619/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound231 S ht (previous78 hg)

theorem seed96 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(357633/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound233 S ht (previous78 hg)

theorem seed97 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93503/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage78Areas.bound1020 S ht (previous78 hg)

theorem seed98 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage79Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93503/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(357633/500000)⟩,
    ⟨areaIndex (5,8,9),false,(7619/25000)⟩,
    ⟨areaIndex (5,7,9),true,(174219/1000000)⟩,
    ⟨areaIndex (5,6,8),false,(308519/500000)⟩,
    ⟨areaIndex (4,8,9),false,(733/3125)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,9),true,(4797/31250)⟩,
    ⟨areaIndex (4,6,8),false,(61731/125000)⟩,
    ⟨areaIndex (4,6,8),true,(30983/200000)⟩,
    ⟨areaIndex (4,5,9),true,(63283/500000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(27659/200000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(48401/500000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),false,(17/32)⟩,
    ⟨areaIndex (3,6,7),false,(104153/250000)⟩,
    ⟨areaIndex (3,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(5833/10000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(4205593/10000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,6),true,(168671/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(65723/500000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,8),true,(181893/500000)⟩,
    ⟨areaIndex (2,5,9),true,(202089/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(6108/15625)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),false,(721/1000)⟩,
    ⟨areaIndex (2,4,6),false,(499423/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(140733/1000000)⟩,
    ⟨areaIndex (2,3,9),false,(35141/100000)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(3682767397/10000000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(174869/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(168019/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),false,(579321/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(190993/500000)⟩,
    ⟨areaIndex (1,5,9),true,(311811/1000000)⟩,
    ⟨areaIndex (1,5,8),false,(1)⟩,
    ⟨areaIndex (1,5,7),true,(13443/40000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,9),true,(81111/500000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),true,(279/1000)⟩,
    ⟨areaIndex (1,3,9),false,(434517/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(123531/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(309531/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(14957/125000)⟩,
    ⟨areaIndex (1,3,5),true,(83611/250000)⟩,
    ⟨areaIndex (1,2,9),false,(512973/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(14563/62500)⟩,
    ⟨areaIndex (1,2,8),false,(698973/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(6547/15625)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(85131/250000)⟩,
    ⟨areaIndex (1,2,4),true,(40233/200000)⟩,
    ⟨areaIndex (1,2,3),false,(214248504987/500000000000)⟩,
    ⟨areaIndex (1,2,3),true,(164303/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),false,(305751/500000)⟩,
    ⟨areaIndex (0,7,8),true,(212401/500000)⟩,
    ⟨areaIndex (0,6,9),true,(23531/250000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),false,(182181/250000)⟩,
    ⟨areaIndex (0,5,8),false,(216737/250000)⟩,
    ⟨areaIndex (0,5,7),true,(144373/500000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),false,(144402968431/250000000000)⟩,
    ⟨areaIndex (0,4,9),true,(85157/250000)⟩,
    ⟨areaIndex (0,4,8),false,(67984781/100000000)⟩,
    ⟨areaIndex (0,4,8),true,(68183/200000)⟩,
    ⟨areaIndex (0,4,7),true,(326297/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(44197/100000)⟩,
    ⟨areaIndex (0,3,9),true,(171927/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩,
    ⟨areaIndex (0,3,8),true,(357927/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(17993/50000)⟩,
    ⟨areaIndex (0,2,8),false,(9137906503/10000000000)⟩,
    ⟨areaIndex (0,2,8),true,(436721/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(50237/500000)⟩,
    ⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩,
    ⟨areaIndex (0,2,4),false,(96047998623/125000000000)⟩,
    ⟨areaIndex (0,2,4),true,(297769/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(158321/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(32463/200000)⟩,
    ⟨areaIndex (0,1,8),true,(200173/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(22242582311/50000000000)⟩,
    ⟨areaIndex (0,1,4),true,(279/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,1,4) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨4,0,1,2,6⟩
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .affine (0,2,4,6)
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .affine (2,6,8,9)
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .affine (3,6,8,9)
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨8,0,1,3,6⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨0,2,4,6,8⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨6,0,2,5,8⟩
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨3,2,6,7,8⟩
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def terms9 : SignedPoly := [((1),[(2,6,8),
    (3,6,8)]),
    ((1023/1000),[(2,6,8)]),
    ((1023/1000),[(2,3,6)])]
def clause9 : Clause := [(terms9.index facts).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 6) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation10 : Relation := .affine (0,2,8,9)
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .affine (1,5,6,8)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .affine (1,5,6,9)
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨2,1,3,7,8⟩
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨8,1,2,5,9⟩
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨9,1,3,5,8⟩
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def terms16 : SignedPoly := [((1),[(0,2,8),
    (0,3,8)]),
    ((-1023/1000),[(0,2,8)]),
    ((1023/1000),[(0,2,3)])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation17 : Relation := .affine (1,3,8,9)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .affine (2,5,8,9)
def clause18 : Clause := [(relation18.index facts false).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel)

def relation19 : Relation := .plucker ⟨8,0,1,3,4⟩
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .plucker ⟨3,0,2,7,8⟩
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .plucker ⟨1,2,4,5,8⟩
def clause21 : Clause := [(relation21.index facts false).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel)

def relation22 : Relation := .plucker ⟨1,4,5,7,8⟩
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,5,6,8)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (0,7,8,9)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .plucker ⟨0,1,2,3,4⟩
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def terms26 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause26 : Clause := [(terms26.index facts).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation27 : Relation := .affine (0,2,5,6)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (1,3,5,6)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .affine (3,5,8,9)
def clause29 : Clause := [(relation29.index facts false).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel)

def relation30 : Relation := .affine (5,7,8,9)
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .plucker ⟨9,0,2,3,4⟩
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .plucker ⟨2,1,3,5,7⟩
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .plucker ⟨5,1,2,4,8⟩
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .plucker ⟨3,1,4,5,8⟩
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .affine (0,4,6,9)
def clause36 : Clause := [(relation36.index facts true).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel)

def relation37 : Relation := .affine (2,4,8,9)
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def relation38 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause38 : Clause := [(relation38.index facts true).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel)

def relation39 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause39 : Clause := [(relation39.index facts false).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel)

def terms40 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause40 : Clause := [(terms40.index facts).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation41 : Relation := .affine (0,3,8,9)
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .affine (4,7,8,9)
def clause42 : Clause := [(relation42.index facts true).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel)

def relation43 : Relation := .plucker ⟨0,3,4,6,8⟩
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

def steps0 : List Step := [.regular ⟨.polynomial 0,[96,
    50,
    80],⟨areaIndex (0,1,6),false,(64713/250000)⟩⟩,
    .regular ⟨.polynomial 1,[92,
    51,
    81,
    64,
    97],⟨areaIndex (2,4,6),true,(52153/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,0,2,true⟩,[98,
    52,
    82,
    97,
    100,
    92],⟨areaIndex (0,2,6),false,(106917/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[99,
    53,
    83,
    98,
    85,
    56,
    26],⟨areaIndex (3,6,9),true,(115883/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,0,2,true⟩,[63,
    32,
    46,
    62,
    102,
    90],⟨areaIndex (0,2,9),false,(658253/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[29,
    12,
    20,
    28,
    45,
    3,
    34],⟨areaIndex (2,6,9),true,(177289/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[86,
    94,
    4],⟨areaIndex (0,2,4),true,(14889/50000)⟩⟩,
    .regular ⟨.polynomial 3,[35,
    1,
    8],⟨areaIndex (2,6,8),true,(22737/62500)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,6,8),true,(22737/62500)⟩,
    ⟨areaIndex (0,2,4),true,(14889/50000)⟩,
    ⟨areaIndex (2,6,9),true,(177289/1000000)⟩,
    ⟨areaIndex (0,2,9),false,(658253/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(115883/1000000)⟩,
    ⟨areaIndex (0,2,6),false,(106917/250000)⟩,
    ⟨areaIndex (2,4,6),true,(52153/500000)⟩,
    ⟨areaIndex (0,1,6),false,(64713/250000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 4,[23,
    4,
    9],⟨areaIndex (3,6,8),true,(151193/500000)⟩⟩,
    .regular ⟨.polynomial 1,[2,
    59,
    89,
    72,
    105],⟨areaIndex (2,4,6),true,(26077/250000)⟩⟩,
    .regular ⟨.polynomial 5,[104,
    1,
    80,
    64,
    93],⟨areaIndex (1,6,8),true,(68479/500000)⟩⟩,
    .regular ⟨.polynomial 6,[4,
    81,
    98,
    91,
    88],⟨areaIndex (0,2,6),true,(25119/250000)⟩⟩,
    .regular ⟨.polynomial 7,[86,
    4,
    82,
    44,
    9],⟨areaIndex (5,6,8),true,(99333/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[53,
    30,
    52,
    4,
    32],⟨areaIndex (2,3,8),true,(106537/1000000)⟩⟩,
    .support 9 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [6,
    32] ⟨areaIndex (2,3,6),true,(21859/125000)⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[87,
    2,
    85,
    89,
    108,
    60,
    57],⟨areaIndex (1,6,9),true,(62207/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,6,9),true,(62207/500000)⟩,
    ⟨areaIndex (2,3,6),true,(21859/125000)⟩,
    ⟨areaIndex (2,3,8),true,(106537/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(99333/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(25119/250000)⟩,
    ⟨areaIndex (1,6,8),true,(68479/500000)⟩,
    ⟨areaIndex (2,4,6),true,(26077/250000)⟩,
    ⟨areaIndex (3,6,8),true,(151193/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[40,
    23,
    31,
    39,
    108,
    9,
    103],⟨areaIndex (0,2,9),true,(250723/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[41,
    24,
    32,
    40,
    2,
    7,
    9],⟨areaIndex (2,6,9),true,(44323/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[42,
    25,
    33,
    41,
    40,
    32,
    5],⟨areaIndex (5,6,9),true,(59/625)⟩⟩,
    .regular ⟨.polynomial 2,[99,
    7,
    9],⟨areaIndex (0,2,4),true,(37223/125000)⟩⟩,
    .regular ⟨.polynomial 10,[86,
    3,
    48],⟨areaIndex (0,2,8),true,(436723/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[69,
    10,
    8],⟨areaIndex (1,5,8),true,(329291/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[70,
    6,
    3],⟨areaIndex (1,5,9),true,(155907/500000)⟩⟩,
    .regular ⟨.polynomial 3,[51,
    5,
    24],⟨areaIndex (2,6,8),true,(72759/200000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (2,6,8),true,(72759/200000)⟩,
    ⟨areaIndex (1,5,9),true,(155907/500000)⟩,
    ⟨areaIndex (1,5,8),true,(329291/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(436723/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(37223/125000)⟩,
    ⟨areaIndex (5,6,9),true,(59/625)⟩,
    ⟨areaIndex (2,6,9),true,(44323/250000)⟩,
    ⟨areaIndex (0,2,9),true,(250723/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 1,[4,
    74,
    104,
    87,
    120],⟨areaIndex (2,4,6),true,(104309/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[5,
    95,
    4,
    105,
    102],⟨areaIndex (0,2,6),true,(100477/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[87,
    12,
    86,
    65,
    90],⟨areaIndex (2,7,8),true,(114063/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[5,
    55,
    69,
    58,
    86],⟨areaIndex (5,8,9),true,(5989/62500)⟩⟩,
    .regular ⟨.polynomial 15,[5,
    43,
    70,
    48,
    31],⟨areaIndex (1,3,9),true,(30883/250000)⟩⟩,
    .support 16 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [8,
    112] ⟨areaIndex (0,2,3),true,(79161/500000)⟩,
    .support 9 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [6,
    48] ⟨areaIndex (2,3,6),true,(87437/500000)⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[55,
    38,
    46,
    54,
    1,
    11,
    10],⟨areaIndex (0,2,9),true,(10029/40000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,9),true,(10029/40000)⟩,
    ⟨areaIndex (2,3,6),true,(87437/500000)⟩,
    ⟨areaIndex (0,2,3),true,(79161/500000)⟩,
    ⟨areaIndex (1,3,9),true,(30883/250000)⟩,
    ⟨areaIndex (5,8,9),true,(5989/62500)⟩,
    ⟨areaIndex (2,7,8),true,(114063/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(100477/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(104309/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[56,
    39,
    47,
    55,
    1,
    7,
    8],⟨areaIndex (2,6,9),true,(88647/500000)⟩⟩,
    .regular ⟨.polynomial 2,[113,
    7,
    8],⟨areaIndex (0,2,4),true,(148893/500000)⟩⟩,
    .regular ⟨.polynomial 10,[100,
    2,
    62],⟨areaIndex (0,2,8),true,(17469/40000)⟩⟩,
    .regular ⟨.polynomial 17,[77,
    6,
    50],⟨areaIndex (1,3,8),true,(77383/250000)⟩⟩,
    .regular ⟨.polynomial 18,[64,
    66,
    8],⟨areaIndex (2,5,8),true,(390913/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[65,
    4,
    38],⟨areaIndex (2,6,8),true,(363797/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[132,
    63,
    116,
    2,
    121],⟨areaIndex (1,4,8),true,(247451/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[9,
    56,
    123,
    78,
    77],⟨areaIndex (0,3,7),true,(130367/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,3,7),true,(130367/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(247451/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(363797/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(390913/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(77383/250000)⟩,
    ⟨areaIndex (0,2,8),true,(17469/40000)⟩,
    ⟨areaIndex (0,2,4),true,(148893/500000)⟩,
    ⟨areaIndex (2,6,9),true,(88647/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 7,[114,
    2,
    110,
    72,
    37],⟨areaIndex (5,6,8),true,(49667/500000)⟩⟩,
    .regular ⟨.polynomial 21,[103,
    2,
    101,
    92,
    87],⟨areaIndex (1,2,4),true,(100583/500000)⟩⟩,
    .regular ⟨.polynomial 22,[93,
    86,
    3,
    89,
    88],⟨areaIndex (1,4,7),true,(23717/125000)⟩⟩,
    .regular ⟨.polynomial 8,[12,
    60,
    82,
    34,
    62],⟨areaIndex (2,3,8),true,(53269/500000)⟩⟩,
    .support 16 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [9,
    127] ⟨areaIndex (0,2,3),true,(158323/1000000)⟩,
    .support 9 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [7,
    63] ⟨areaIndex (2,3,6),true,(1399/8000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[142,
    96,
    126,
    141,
    12,
    4],⟨areaIndex (2,4,6),true,(10431/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),9,2,4,false⟩,[106,
    75,
    89,
    105,
    5,
    80],⟨areaIndex (2,4,9),false,(502373/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,4,9),false,(502373/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(10431/100000)⟩,
    ⟨areaIndex (2,3,6),true,(1399/8000)⟩,
    ⟨areaIndex (0,2,3),true,(158323/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(53269/500000)⟩,
    ⟨areaIndex (1,4,7),true,(23717/125000)⟩,
    ⟨areaIndex (1,2,4),true,(100583/500000)⟩,
    ⟨areaIndex (5,6,8),true,(49667/500000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[72,
    55,
    63,
    71,
    3,
    14,
    13],⟨areaIndex (0,2,9),true,(250727/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[73,
    56,
    64,
    72,
    9,
    128,
    117],⟨areaIndex (0,7,9),true,(238803/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[74,
    57,
    65,
    73,
    91,
    85,
    13],⟨areaIndex (2,5,9),true,(20209/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[75,
    58,
    66,
    74,
    5,
    4,
    13],⟨areaIndex (2,6,9),true,(35459/200000)⟩⟩,
    .regular ⟨.polynomial 2,[132,
    26,
    5],⟨areaIndex (0,2,4),true,(297787/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[119,
    4,
    81],⟨areaIndex (0,2,8),true,(436727/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[128,
    124,
    13],⟨areaIndex (0,5,8),true,(142667/500000)⟩⟩,
    .regular ⟨.polynomial 24,[121,
    5,
    55],⟨areaIndex (0,7,8),true,(424803/1000000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,7,8),true,(424803/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(142667/500000)⟩,
    ⟨areaIndex (0,2,8),true,(436727/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(297787/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(35459/200000)⟩,
    ⟨areaIndex (2,5,9),true,(20209/100000)⟩,
    ⟨areaIndex (0,7,9),true,(238803/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(250727/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 11,[104,
    45,
    15],⟨areaIndex (1,5,8),true,(82323/250000)⟩⟩,
    .regular ⟨.polynomial 18,[85,
    6,
    29],⟨areaIndex (2,5,8),true,(195457/500000)⟩⟩,
    .regular ⟨.polynomial 3,[86,
    6,
    59],⟨areaIndex (2,6,8),true,(181899/500000)⟩⟩,
    .regular ⟨.polynomial 25,[157,
    144,
    156,
    14,
    149],⟨areaIndex (0,1,3),true,(50521/500000)⟩⟩,
    .regular ⟨.polynomial 6,[7,
    130,
    6,
    140,
    137],⟨areaIndex (0,2,6),true,(50239/500000)⟩⟩,
    .regular ⟨.polynomial 14,[4,
    89,
    103,
    3,
    120],⟨areaIndex (5,8,9),true,(3833/40000)⟩⟩,
    .support 16 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [8,
    145] ⟨areaIndex (0,2,3),true,(39581/250000)⟩,
    .support 26 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [5,
    84] ⟨areaIndex (2,3,5),true,(8401/50000)⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,5),true,(8401/50000)⟩,
    ⟨areaIndex (0,2,3),true,(39581/250000)⟩,
    ⟨areaIndex (5,8,9),true,(3833/40000)⟩,
    ⟨areaIndex (0,2,6),true,(50239/500000)⟩,
    ⟨areaIndex (0,1,3),true,(50521/500000)⟩,
    ⟨areaIndex (2,6,8),true,(181899/500000)⟩,
    ⟨areaIndex (2,5,8),true,(195457/500000)⟩,
    ⟨areaIndex (1,5,8),true,(82323/250000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(0,9,4),6,2,9,true⟩,[139,
    72,
    133,
    144,
    59,
    16],⟨areaIndex (2,6,9),false,(131717/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[137,
    24,
    135,
    139,
    5,
    121,
    29],⟨areaIndex (1,3,6),true,(29689/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[90,
    73,
    81,
    89,
    3,
    13,
    12],⟨areaIndex (0,2,9),true,(31341/125000)⟩⟩,
    .regular ⟨.polynomial 2,[147,
    6,
    20],⟨areaIndex (0,2,4),true,(74447/250000)⟩⟩,
    .regular ⟨.polynomial 27,[142,
    7,
    100],⟨areaIndex (0,2,5),true,(143239/500000)⟩⟩,
    .regular ⟨.polynomial 28,[117,
    3,
    91],⟨areaIndex (1,3,5),true,(66889/200000)⟩⟩,
    .regular ⟨.polynomial 18,[98,
    19,
    8],⟨areaIndex (2,5,8),true,(78183/200000)⟩⟩,
    .regular ⟨.polynomial 29,[86,
    91,
    9],⟨areaIndex (3,5,8),true,(11273/40000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (3,5,8),true,(11273/40000)⟩,
    ⟨areaIndex (2,5,8),true,(78183/200000)⟩,
    ⟨areaIndex (1,3,5),true,(66889/200000)⟩,
    ⟨areaIndex (0,2,5),true,(143239/500000)⟩,
    ⟨areaIndex (0,2,4),true,(74447/250000)⟩,
    ⟨areaIndex (0,2,9),true,(31341/125000)⟩,
    ⟨areaIndex (1,3,6),true,(29689/200000)⟩,
    ⟨areaIndex (2,6,9),false,(131717/250000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 30,[10,
    76,
    72],⟨areaIndex (5,7,8),true,(90761/250000)⟩⟩,
    .regular ⟨.polynomial 31,[6,
    96,
    149,
    110,
    154],⟨areaIndex (2,4,9),true,(62217/500000)⟩⟩,
    .regular ⟨.polynomial 32,[136,
    113,
    135,
    10,
    138],⟨areaIndex (2,5,7),true,(110373/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[137,
    87,
    126,
    4,
    121],⟨areaIndex (2,4,5),true,(70367/500000)⟩⟩,
    .regular ⟨.polynomial 34,[6,
    101,
    40,
    103,
    97],⟨areaIndex (1,3,4),true,(114861/500000)⟩⟩,
    .regular ⟨.polynomial 35,[13,
    94,
    116,
    5,
    115],⟨areaIndex (3,5,7),true,(56799/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[167,
    110,
    152,
    17,
    154,
    4,
    89],⟨areaIndex (4,6,9),true,(30701/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[103,
    86,
    94,
    102,
    15,
    3,
    8],⟨areaIndex (2,5,9),true,(202091/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,5,9),true,(202091/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(30701/200000)⟩,
    ⟨areaIndex (3,5,7),true,(56799/500000)⟩,
    ⟨areaIndex (1,3,4),true,(114861/500000)⟩,
    ⟨areaIndex (2,4,5),true,(70367/500000)⟩,
    ⟨areaIndex (2,5,7),true,(110373/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(62217/500000)⟩,
    ⟨areaIndex (5,7,8),true,(90761/250000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[104,
    87,
    95,
    103,
    2,
    93,
    7],⟨areaIndex (5,7,9),true,(8711/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,2,7,false⟩,[102,
    19,
    96,
    101,
    120,
    6,
    54],⟨areaIndex (2,7,9),true,(12391/125000)⟩⟩,
    .regular ⟨.polynomial 36,[162,
    151,
    3],⟨areaIndex (0,4,9),true,(340629/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[111,
    9,
    90],⟨areaIndex (2,4,8),true,(155217/500000)⟩⟩,
    .regular ⟨.polynomial 18,[112,
    4,
    22],⟨areaIndex (2,5,8),true,(97729/250000)⟩⟩,
    .regular ⟨.polynomial 30,[23,
    4,
    85],⟨areaIndex (5,7,8),true,(72609/200000)⟩⟩,
    .regular ⟨.polynomial 38,[3,
    102,
    36,
    109,
    167],⟨areaIndex (4,7,9),true,(24971/200000)⟩⟩,
    .regular ⟨.polynomial 39,[4,
    102,
    153,
    110,
    93],⟨areaIndex (0,3,9),true,(21491/125000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,9),true,(21491/125000)⟩,
    ⟨areaIndex (4,7,9),true,(24971/200000)⟩,
    ⟨areaIndex (5,7,8),true,(72609/200000)⟩,
    ⟨areaIndex (2,5,8),true,(97729/250000)⟩,
    ⟨areaIndex (2,4,8),true,(155217/500000)⟩,
    ⟨areaIndex (0,4,9),true,(340629/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(12391/125000)⟩,
    ⟨areaIndex (5,7,9),true,(8711/50000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.support 40 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [4,
    112] ⟨areaIndex (2,3,4),true,(182813/1000000)⟩,
    .support 26 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [4,
    110] ⟨areaIndex (2,3,5),true,(168021/1000000)⟩,
    .regular ⟨.polynomial 41,[156,
    2,
    105],⟨areaIndex (0,3,8),true,(44741/125000)⟩⟩,
    .regular ⟨.polynomial 42,[98,
    4,
    91],⟨areaIndex (4,7,8),true,(62171/200000)⟩⟩,
    .regular ⟨.polynomial 43,[177,
    162,
    1,
    172,
    169],⟨areaIndex (0,3,6),true,(9819/100000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,3,6),true,(9819/100000)⟩,
    ⟨areaIndex (4,7,8),true,(62171/200000)⟩,
    ⟨areaIndex (0,3,8),true,(44741/125000)⟩,
    ⟨areaIndex (2,3,5),true,(168021/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(182813/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def bounds : List Endpoint := state11

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage79Coordinates.final_holds S ht hg
  have hs := Context27.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed98 S ht hg hbox hs,
      seed97 S ht hg hbox hs,
      seed96 S ht hg hbox hs,
      seed95 S ht hg hbox hs,
      seed94 S ht hg hbox hs,
      seed93 S ht hg hbox hs,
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
  exact h12

theorem bound12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,1,8),true,(200173/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,3,9),false,(44197/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,4,7),true,(326297/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,4,8),true,(68183/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,5,7),true,(144373/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,5,9),false,(182181/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,6,9),true,(23531/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,7,9),false,(305751/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,2,3),true,(164303/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,2,5),true,(85131/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,2,8),true,(6547/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,2,9),true,(14563/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,2,9),false,(512973/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound92 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,7),true,(14957/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound97 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,9),false,(434517/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound106 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,4,9),true,(81111/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound122 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,7,8),true,(190993/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound125 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,7,9),false,(579321/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound139 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,3,9),false,(35141/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound143 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,4,6),false,(499423/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound172 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (3,4,6),true,(168671/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound191 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (3,6,8),false,(17/32)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound210 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (4,6,8),true,(30983/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound211 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (4,6,8),false,(61731/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound223 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (5,6,8),false,(308519/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound233 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (6,7,8),false,(357633/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound236 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (6,8,9),true,(93503/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound240 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,1,6),false,(64713/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound260 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,2,9),false,(658253/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound265 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (3,6,8),true,(151193/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound267 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,6,8),true,(68479/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound275 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,6,9),true,(62207/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound287 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,5,9),true,(155907/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound292 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,7,8),true,(114063/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound302 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,8),true,(77383/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound307 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,4,8),true,(247451/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound312 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,4,7),true,(23717/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound313 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,3,8),true,(53269/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound326 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,5,8),true,(142667/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound327 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,7,8),true,(424803/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound328 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,5,8),true,(82323/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound331 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,6,8),true,(181899/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound332 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,1,3),true,(50521/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound335 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,2,3),true,(39581/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound337 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,6,9),false,(131717/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound340 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,2,4),true,(74447/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound341 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,2,5),true,(143239/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound343 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,5),true,(66889/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound345 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (3,5,8),true,(11273/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound348 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,5,7),true,(110373/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound350 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,4),true,(114861/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound352 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (4,6,9),true,(30701/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound354 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (5,7,9),true,(8711/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound355 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,7,9),true,(12391/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound356 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,4,9),true,(340629/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound357 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,4,8),true,(155217/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound358 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,5,8),true,(97729/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound359 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (5,7,8),true,(72609/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound360 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (4,7,9),true,(24971/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound361 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,3,9),true,(21491/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound362 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,3,4),true,(182813/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound363 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,3,5),true,(168021/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound366 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (4,7,8),true,(62171/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound367 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,3,6),true,(9819/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage79Areas
