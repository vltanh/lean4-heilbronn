module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage77Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage78Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 78 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage78Areas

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

theorem previous77 (hg : AllHold (SFact.Holds W) Context27.given) :
    AllHold (SFact.Holds W) Context27.given := by
  have hn : Context27.given.all (Context27.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(222448099733/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (222448099733/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),true,(50041/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2074 S ht (previous77 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(162263/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2110 S ht (previous77 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(158089/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2166 S ht (previous77 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(2961/10000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2185 S ht (previous77 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(96047998623/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (96047998623/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (34948624513/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(50079/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2150 S ht (previous77 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(436081/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2224 S ht (previous77 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(91384063909/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (91384063909/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(250081/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2218 S ht (previous77 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(179911/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2188 S ht (previous77 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),false,(24619069/31250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,4) true false [((1),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])] (24619069/31250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(1534/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2082 S ht (previous77 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(130293/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2149 S ht (previous77 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(239993/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (239993/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(35787/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2241 S ht (previous77 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (2547412821/3906250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(17187/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2233 S ht (previous77 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(441983/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2108 S ht (previous77 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(326251/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2190 S ht (previous77 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(340889/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2191 S ht (previous77 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(67984781/100000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (67984781/100000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(340483/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2225 S ht (previous77 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),false,(144402968431/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,9) false false [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12])] (144402968431/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(216737/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (216737/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),false,(182181/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound59 S ht (previous77 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(102731/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2154 S ht (previous77 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(47061/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound1949 S ht (previous77 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(424737/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2226 S ht (previous77 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(238737/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2219 S ht (previous77 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),false,(305751/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound275 S ht (previous77 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(164303/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound1927 S ht (previous77 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(201141/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2003 S ht (previous77 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(698973/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (698973/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(85131/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound1883 S ht (previous77 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(6547/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound1975 S ht (previous77 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(698973/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (698973/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(14563/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound1959 S ht (previous77 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),false,(512973/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound242 S ht (previous77 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(20897/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2196 S ht (previous77 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(12377/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2132 S ht (previous77 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(6218559153/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (6218559153/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(4937/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2089 S ht (previous77 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(434517/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound1632 S ht (previous77 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(521687/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (521687/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(37941/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2160 S ht (previous77 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(23584897877/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (23584897877/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(336073/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2133 S ht (previous77 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(1)⟩ : Endpoint).Holds (areaVars W) := by
  exact (S.domain.area_vars (areaIndex (1,5,8))).2

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(38933/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2135 S ht (previous77 hg)

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(95491/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2064 S ht (previous77 hg)

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),false,(201559686217/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,8) true false [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9])] (201559686217/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),false,(579321/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound276 S ht (previous77 hg)

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(167857/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2256 S ht (previous77 hg)

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(5447/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2215 S ht (previous77 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(3682767397/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (3682767397/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),false,(35141/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound1849 S ht (previous77 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(78107/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2259 S ht (previous77 hg)

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(201911/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2257 S ht (previous77 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),true,(362611/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2229 S ht (previous77 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(131437/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound1918 S ht (previous77 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),false,(213064430571/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,7) true false [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((1),[]),
    ((1),[3,8])] (213064430571/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(56753/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2255 S ht (previous77 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(5833/10000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (5833/10000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),false,(17/32)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound191 S ht (previous77 hg)

theorem seed88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed89 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed90 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed91 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(27653/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2211 S ht (previous77 hg)

theorem seed92 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed93 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(25313/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound1946 S ht (previous77 hg)

theorem seed94 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),false,(61731/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound211 S ht (previous77 hg)

theorem seed95 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed96 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(733/3125)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound219 S ht (previous77 hg)

theorem seed97 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed98 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(308519/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound223 S ht (previous77 hg)

theorem seed99 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(362713/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2260 S ht (previous77 hg)

theorem seed100 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),false,(7619/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound231 S ht (previous77 hg)

theorem seed101 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(357633/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound233 S ht (previous77 hg)

theorem seed102 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93467/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage77Areas.bound2109 S ht (previous77 hg)

theorem seed103 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hbox : Box.Holds Stage78Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93467/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(357633/500000)⟩,
    ⟨areaIndex (5,8,9),false,(7619/25000)⟩,
    ⟨areaIndex (5,7,8),true,(362713/1000000)⟩,
    ⟨areaIndex (5,6,8),false,(308519/500000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),false,(733/3125)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),false,(61731/125000)⟩,
    ⟨areaIndex (4,5,9),true,(25313/200000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(27653/200000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),false,(17/32)⟩,
    ⟨areaIndex (3,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(5833/10000)⟩,
    ⟨areaIndex (3,5,7),true,(56753/500000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(4205593/10000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(213064430571/500000000000)⟩,
    ⟨areaIndex (3,4,5),true,(131437/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,8),true,(362611/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(201911/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(78107/200000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),false,(35141/100000)⟩,
    ⟨areaIndex (2,3,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(3682767397/10000000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(5447/31250)⟩,
    ⟨areaIndex (2,3,5),true,(167857/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,9),false,(579321/1000000)⟩,
    ⟨areaIndex (1,7,8),false,(201559686217/250000000000)⟩,
    ⟨areaIndex (1,7,8),true,(95491/250000)⟩,
    ⟨areaIndex (1,5,9),true,(38933/125000)⟩,
    ⟨areaIndex (1,5,8),false,(1)⟩,
    ⟨areaIndex (1,5,7),true,(336073/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(23584897877/31250000000)⟩,
    ⟨areaIndex (1,4,7),true,(37941/200000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),false,(521687/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(279/1000)⟩,
    ⟨areaIndex (1,3,9),false,(434517/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(4937/40000)⟩,
    ⟨areaIndex (1,3,8),false,(6218559153/10000000000)⟩,
    ⟨areaIndex (1,3,8),true,(12377/40000)⟩,
    ⟨areaIndex (1,3,5),true,(20897/62500)⟩,
    ⟨areaIndex (1,2,9),false,(512973/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(14563/62500)⟩,
    ⟨areaIndex (1,2,8),false,(698973/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(6547/15625)⟩,
    ⟨areaIndex (1,2,5),true,(85131/250000)⟩,
    ⟨areaIndex (1,2,4),false,(698973/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(201141/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(164303/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),false,(305751/500000)⟩,
    ⟨areaIndex (0,7,9),true,(238737/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(424737/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(47061/500000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(102731/1000000)⟩,
    ⟨areaIndex (0,5,9),false,(182181/250000)⟩,
    ⟨areaIndex (0,5,8),false,(216737/250000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),false,(144402968431/250000000000)⟩,
    ⟨areaIndex (0,4,9),true,(340483/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(67984781/100000000)⟩,
    ⟨areaIndex (0,4,8),true,(340889/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(326251/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(441983/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(17187/100000)⟩,
    ⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩,
    ⟨areaIndex (0,3,8),true,(35787/100000)⟩,
    ⟨areaIndex (0,3,7),false,(239993/500000)⟩,
    ⟨areaIndex (0,3,7),true,(130293/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(1534/15625)⟩,
    ⟨areaIndex (0,3,4),false,(24619069/31250000)⟩,
    ⟨areaIndex (0,3,4),true,(179911/500000)⟩,
    ⟨areaIndex (0,2,9),true,(250081/1000000)⟩,
    ⟨areaIndex (0,2,8),false,(91384063909/100000000000)⟩,
    ⟨areaIndex (0,2,8),true,(436081/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(50079/500000)⟩,
    ⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩,
    ⟨areaIndex (0,2,4),false,(96047998623/125000000000)⟩,
    ⟨areaIndex (0,2,4),true,(2961/10000)⟩,
    ⟨areaIndex (0,2,3),true,(158089/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(162263/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(50041/250000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(222448099733/500000000000)⟩,
    ⟨areaIndex (0,1,4),true,(279/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .plucker ⟨4,0,1,2,6⟩
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .affine (0,2,4,6)
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .affine (2,6,8,9)
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .affine (3,6,8,9)
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨8,0,1,3,6⟩
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨0,2,4,6,8⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨6,0,2,5,8⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def terms8 : SignedPoly := [((1),[(2,6,8),
    (3,6,8)]),
    ((1023/1000),[(2,6,8)]),
    ((1023/1000),[(2,3,6)])]
def clause8 : Clause := [(terms8.index facts).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 6) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation9 : Relation := .affine (0,2,8,9)
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .affine (0,4,6,7)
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

def relation13 : Relation := .affine (4,7,8,9)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨9,0,2,3,4⟩
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨0,4,6,7,8⟩
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .plucker ⟨8,1,2,5,9⟩
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .plucker ⟨9,1,3,5,8⟩
def clause17 : Clause := [(relation17.index facts false).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel)

def relation18 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def terms19 : SignedPoly := [((1),[(0,2,8),
    (0,3,8)]),
    ((-1023/1000),[(0,2,8)]),
    ((1023/1000),[(0,2,3)])]
def clause19 : Clause := [(terms19.index facts).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation20 : Relation := .affine (0,4,6,9)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (0,7,8,9)
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

def relation22 : Relation := .affine (1,3,8,9)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (2,4,8,9)
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .affine (2,5,8,9)
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .affine (3,5,8,9)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (5,7,8,9)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .plucker ⟨0,1,2,3,4⟩
def clause27 : Clause := [(relation27.index facts false).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel)

def relation28 : Relation := .plucker ⟨8,0,1,3,4⟩
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .plucker ⟨3,0,2,7,8⟩
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause30 : Clause := [(relation30.index facts false).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel)

def relation31 : Relation := .plucker ⟨3,1,2,7,8⟩
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .plucker ⟨1,2,4,5,8⟩
def clause32 : Clause := [(relation32.index facts false).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel)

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

def relation35 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .plucker ⟨1,4,5,7,8⟩
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

def relation37 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def terms38 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause38 : Clause := [(terms38.index facts).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause39 : Clause := [(terms39.index facts).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation40 : Relation := .affine (0,3,4,6)
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

def relation41 : Relation := .affine (0,3,8,9)
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .affine (0,4,6,8)
def clause42 : Clause := [(relation42.index facts true).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel)

def relation43 : Relation := .affine (1,3,5,6)
def clause43 : Clause := [(relation43.index facts true).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel)

def relation44 : Relation := .affine (1,7,8,9)
def clause44 : Clause := [(relation44.index facts true).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel)

def relation45 : Relation := .plucker ⟨1,0,2,4,8⟩
def clause45 : Clause := [(relation45.index facts false).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel)

def relation46 : Relation := .plucker ⟨0,3,4,6,8⟩
def clause46 : Clause := [(relation46.index facts true).getD []]
theorem clause46_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause46 :=
  UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel)

def relation47 : Relation := .affine (1,5,6,7)
def clause47 : Clause := [(relation47.index facts true).getD []]
theorem clause47_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause47 :=
  UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel)

def relation48 : Relation := .affine (0,5,6,7)
def clause48 : Clause := [(relation48.index facts true).getD []]
theorem clause48_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause48 :=
  UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel)

def relation49 : Relation := .plucker ⟨9,0,1,4,8⟩
def clause49 : Clause := [(relation49.index facts true).getD []]
theorem clause49_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause49 :=
  UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel)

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
    clause49]

def steps0 : List Step := [.regular ⟨.polynomial 0,[95,
    48,
    79,
    62,
    101],⟨areaIndex (2,4,6),true,(51971/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,0,2,true⟩,[102,
    49,
    80,
    101,
    104,
    95],⟨areaIndex (0,2,6),false,(213851/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[103,
    50,
    81,
    102,
    83,
    54,
    23],⟨areaIndex (3,6,9),true,(57923/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[93,
    29,
    67,
    92,
    88,
    38,
    18],⟨areaIndex (3,7,9),true,(19359/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[26,
    12,
    18,
    25,
    40,
    3,
    31],⟨areaIndex (2,6,9),true,(176701/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[84,
    97,
    4],⟨areaIndex (0,2,4),true,(2971/10000)⟩⟩,
    .regular ⟨.polynomial 2,[32,
    1,
    7],⟨areaIndex (2,6,8),true,(11349/31250)⟩⟩,
    .regular ⟨.polynomial 3,[21,
    4,
    8],⟨areaIndex (3,6,8),true,(302313/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,6,8),true,(302313/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(11349/31250)⟩,
    ⟨areaIndex (0,2,4),true,(2971/10000)⟩,
    ⟨areaIndex (2,6,9),true,(176701/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(19359/200000)⟩,
    ⟨areaIndex (3,6,9),true,(57923/500000)⟩,
    ⟨areaIndex (0,2,6),false,(213851/500000)⟩,
    ⟨areaIndex (2,4,6),true,(51971/500000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 0,[2,
    56,
    87,
    70,
    109],⟨areaIndex (2,4,6),true,(104151/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[107,
    1,
    78,
    63,
    91],⟨areaIndex (1,6,8),true,(34229/250000)⟩⟩,
    .regular ⟨.polynomial 5,[4,
    79,
    101,
    89,
    86],⟨areaIndex (0,2,6),true,(20059/200000)⟩⟩,
    .regular ⟨.polynomial 6,[84,
    4,
    80,
    41,
    9],⟨areaIndex (5,6,8),true,(99189/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[87,
    8,
    78,
    33,
    92],⟨areaIndex (4,7,9),true,(78/625)⟩⟩,
    .support 8 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [6,
    29] ⟨areaIndex (2,3,6),true,(43643/250000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[107,
    44,
    87,
    3,
    92,
    45,
    26],⟨areaIndex (4,6,7),true,(130529/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[87,
    3,
    84,
    88,
    112,
    57,
    53],⟨areaIndex (1,6,9),true,(124359/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,6,9),true,(124359/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(130529/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(43643/250000)⟩,
    ⟨areaIndex (4,7,9),true,(78/625)⟩,
    ⟨areaIndex (5,6,8),true,(99189/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(20059/200000)⟩,
    ⟨areaIndex (1,6,8),true,(34229/250000)⟩,
    ⟨areaIndex (2,4,6),true,(104151/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[38,
    24,
    30,
    37,
    112,
    10,
    107],⟨areaIndex (0,2,9),true,(125151/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[39,
    25,
    31,
    38,
    3,
    8,
    10],⟨areaIndex (2,6,9),true,(177/1000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[40,
    26,
    32,
    39,
    38,
    31,
    6],⟨areaIndex (5,6,9),true,(2949/31250)⟩⟩,
    .regular ⟨.polynomial 1,[98,
    8,
    10],⟨areaIndex (0,2,4),true,(148723/500000)⟩⟩,
    .regular ⟨.polynomial 9,[84,
    3,
    46],⟨areaIndex (0,2,8),true,(218151/500000)⟩⟩,
    .regular ⟨.polynomial 10,[100,
    91,
    6],⟨areaIndex (0,4,7),true,(16313/50000)⟩⟩,
    .regular ⟨.polynomial 11,[67,
    12,
    10],⟨areaIndex (1,5,8),true,(65821/200000)⟩⟩,
    .regular ⟨.polynomial 12,[68,
    7,
    4],⟨areaIndex (1,5,9),true,(311727/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,5,9),true,(311727/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(65821/200000)⟩,
    ⟨areaIndex (0,4,7),true,(16313/50000)⟩,
    ⟨areaIndex (0,2,8),true,(218151/500000)⟩,
    ⟨areaIndex (0,2,4),true,(148723/500000)⟩,
    ⟨areaIndex (5,6,9),true,(2949/31250)⟩,
    ⟨areaIndex (2,6,9),true,(177/1000)⟩,
    ⟨areaIndex (0,2,9),true,(125151/500000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 2,[50,
    6,
    25],⟨areaIndex (2,6,8),true,(363467/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[33,
    12,
    25],⟨areaIndex (4,7,8),true,(777/2500)⟩⟩,
    .regular ⟨.polynomial 0,[6,
    74,
    105,
    88,
    127],⟨areaIndex (2,4,6),true,(104223/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[10,
    48,
    102,
    60,
    107],⟨areaIndex (2,4,9),true,(12431/100000)⟩⟩,
    .regular ⟨.polynomial 5,[8,
    97,
    7,
    107,
    104],⟨areaIndex (0,2,6),true,(100373/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[102,
    4,
    98,
    59,
    27],⟨areaIndex (5,6,8),true,(49627/500000)⟩⟩,
    .regular ⟨.polynomial 15,[109,
    97,
    8,
    99,
    106],⟨areaIndex (0,6,7),true,(25683/250000)⟩⟩,
    .regular ⟨.polynomial 16,[8,
    57,
    69,
    60,
    89],⟨areaIndex (5,8,9),true,(95749/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (5,8,9),true,(95749/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(25683/250000)⟩,
    ⟨areaIndex (5,6,8),true,(49627/500000)⟩,
    ⟨areaIndex (0,2,6),true,(100373/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(12431/100000)⟩,
    ⟨areaIndex (2,4,6),true,(104223/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(777/2500)⟩,
    ⟨areaIndex (2,6,8),true,(363467/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 17,[8,
    46,
    70,
    49,
    35],⟨areaIndex (1,3,9),true,(24701/200000)⟩⟩,
    .regular ⟨.polynomial 18,[83,
    7,
    80,
    44,
    79],⟨areaIndex (4,5,7),true,(138271/1000000)⟩⟩,
    .support 19 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [13,
    116] ⟨areaIndex (0,2,3),true,(15817/100000)⟩,
    .support 8 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [10,
    51] ⟨areaIndex (2,3,6),true,(43679/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[137,
    84,
    115,
    136,
    117,
    3,
    57],⟨areaIndex (3,6,9),true,(115863/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[130,
    67,
    110,
    8,
    15,
    68,
    3],⟨areaIndex (4,6,7),true,(16317/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[131,
    68,
    111,
    9,
    113,
    10,
    48],⟨areaIndex (4,6,9),true,(38349/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[111,
    9,
    108,
    112,
    136,
    15,
    77],⟨areaIndex (1,6,9),true,(124393/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,6,9),true,(124393/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(38349/250000)⟩,
    ⟨areaIndex (4,6,7),true,(16317/125000)⟩,
    ⟨areaIndex (3,6,9),true,(115863/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(43679/250000)⟩,
    ⟨areaIndex (0,2,3),true,(15817/100000)⟩,
    ⟨areaIndex (4,5,7),true,(138271/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(24701/200000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[89,
    53,
    85,
    88,
    78,
    48,
    8],⟨areaIndex (6,8,9),true,(9349/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[63,
    49,
    55,
    62,
    6,
    21,
    20],⟨areaIndex (0,2,9),true,(250473/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[64,
    50,
    56,
    63,
    127,
    20,
    109],⟨areaIndex (0,7,9),true,(238739/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[65,
    51,
    57,
    64,
    7,
    16,
    18],⟨areaIndex (2,6,9),true,(177139/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[66,
    52,
    58,
    65,
    64,
    57,
    14],⟨areaIndex (5,6,9),true,(47191/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[67,
    53,
    59,
    66,
    64,
    11,
    49],⟨areaIndex (5,7,9),true,(17409/100000)⟩⟩,
    .regular ⟨.polynomial 1,[125,
    17,
    19],⟨areaIndex (0,2,4),true,(74399/250000)⟩⟩,
    .regular ⟨.polynomial 9,[111,
    5,
    73],⟨areaIndex (0,2,8),true,(436473/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,2,8),true,(436473/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(74399/250000)⟩,
    ⟨areaIndex (5,7,9),true,(17409/100000)⟩,
    ⟨areaIndex (5,6,9),true,(47191/500000)⟩,
    ⟨areaIndex (2,6,9),true,(177139/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(238739/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(250473/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(9349/100000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 10,[127,
    17,
    10],⟨areaIndex (0,4,7),true,(81567/250000)⟩⟩,
    .regular ⟨.polynomial 20,[128,
    117,
    10],⟨areaIndex (0,4,9),true,(170259/500000)⟩⟩,
    .regular ⟨.polynomial 21,[114,
    7,
    50],⟨areaIndex (0,7,8),true,(424739/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[89,
    18,
    65],⟨areaIndex (1,3,8),true,(61901/200000)⟩⟩,
    .regular ⟨.polynomial 11,[97,
    42,
    22],⟨areaIndex (1,5,8),true,(32917/100000)⟩⟩,
    .regular ⟨.polynomial 12,[98,
    13,
    8],⟨areaIndex (1,5,9),true,(12471/40000)⟩⟩,
    .regular ⟨.polynomial 23,[80,
    26,
    62],⟨areaIndex (2,4,8),true,(31031/100000)⟩⟩,
    .regular ⟨.polynomial 24,[81,
    83,
    23],⟨areaIndex (2,5,8),true,(19533/50000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,5,8),true,(19533/50000)⟩,
    ⟨areaIndex (2,4,8),true,(31031/100000)⟩,
    ⟨areaIndex (1,5,9),true,(12471/40000)⟩,
    ⟨areaIndex (1,5,8),true,(32917/100000)⟩,
    ⟨areaIndex (1,3,8),true,(61901/200000)⟩,
    ⟨areaIndex (0,7,8),true,(424739/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(170259/500000)⟩,
    ⟨areaIndex (0,4,7),true,(81567/250000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 2,[82,
    12,
    15],⟨areaIndex (2,6,8),true,(363629/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[71,
    74,
    25],⟨areaIndex (3,5,8),true,(281749/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[72,
    21,
    17],⟨areaIndex (3,6,8),true,(302353/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[27,
    13,
    59],⟨areaIndex (5,7,8),true,(362839/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[163,
    148,
    162,
    25,
    154],⟨areaIndex (0,1,3),true,(100981/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[159,
    84,
    138,
    9,
    143],⟨areaIndex (1,4,8),true,(247421/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[160,
    3,
    131,
    10,
    144],⟨areaIndex (1,6,8),true,(6847/50000)⟩⟩,
    .regular ⟨.polynomial 14,[21,
    84,
    13,
    96,
    143],⟨areaIndex (2,4,9),true,(124353/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,4,9),true,(124353/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(6847/50000)⟩,
    ⟨areaIndex (1,4,8),true,(247421/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(100981/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(362839/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(302353/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(281749/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(363629/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 29,[29,
    79,
    147,
    99,
    98],⟨areaIndex (0,3,7),true,(65157/500000)⟩⟩,
    .regular ⟨.polynomial 5,[18,
    134,
    17,
    144,
    141],⟨areaIndex (0,2,6),true,(100417/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[139,
    9,
    135,
    96,
    64],⟨areaIndex (5,6,8),true,(99289/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[17,
    63,
    24,
    88,
    147],⟨areaIndex (4,7,9),true,(15601/125000)⟩⟩,
    .regular ⟨.polynomial 30,[18,
    82,
    132,
    89,
    75],⟨areaIndex (0,3,9),true,(42971/250000)⟩⟩,
    .regular ⟨.polynomial 15,[148,
    18,
    20,
    138,
    145],⟨areaIndex (0,6,7),true,(51367/500000)⟩⟩,
    .regular ⟨.polynomial 31,[133,
    85,
    18,
    105,
    104],⟨areaIndex (1,3,7),true,(119649/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[131,
    9,
    130,
    121,
    114],⟨areaIndex (1,2,4),true,(50289/250000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,2,4),true,(50289/250000)⟩,
    ⟨areaIndex (1,3,7),true,(119649/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(51367/500000)⟩,
    ⟨areaIndex (0,3,9),true,(42971/250000)⟩,
    ⟨areaIndex (4,7,9),true,(15601/125000)⟩,
    ⟨areaIndex (5,6,8),true,(99289/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(100417/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(65157/500000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 33,[132,
    83,
    122,
    16,
    115],⟨areaIndex (2,4,5),true,(70331/500000)⟩⟩,
    .regular ⟨.polynomial 16,[20,
    99,
    111,
    17,
    131],⟨areaIndex (5,8,9),true,(3831/40000)⟩⟩,
    .regular ⟨.polynomial 34,[129,
    97,
    22,
    99,
    92],⟨areaIndex (1,3,4),true,(114833/500000)⟩⟩,
    .regular ⟨.polynomial 35,[0,
    86,
    125,
    98,
    121],⟨areaIndex (3,4,5),true,(131439/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[22,
    90,
    114,
    93,
    79],⟨areaIndex (1,3,9),true,(386/3125)⟩⟩,
    .regular ⟨.polynomial 36,[127,
    118,
    15,
    121,
    120],⟨areaIndex (1,4,7),true,(189719/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[128,
    52,
    0,
    89,
    124],⟨areaIndex (4,5,7),true,(138273/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[116,
    94,
    114,
    21,
    113],⟨areaIndex (3,5,7),true,(113537/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,5,7),true,(113537/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(138273/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(189719/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(386/3125)⟩,
    ⟨areaIndex (3,4,5),true,(131439/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(114833/500000)⟩,
    ⟨areaIndex (5,8,9),true,(3831/40000)⟩,
    ⟨areaIndex (2,4,5),true,(70331/500000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.support 19 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [32,
    162] ⟨areaIndex (0,2,3),true,(19779/125000)⟩,
    .support 38 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [26,
    103] ⟨areaIndex (2,3,4),true,(9137/50000)⟩,
    .support 39 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [26,
    100] ⟨areaIndex (2,3,5),true,(167911/1000000)⟩,
    .support 8 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [26,
    99] ⟨areaIndex (2,3,6),true,(87397/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[185,
    132,
    163,
    184,
    37,
    12],⟨areaIndex (2,4,6),true,(104257/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[186,
    133,
    164,
    185,
    16,
    8,
    106],⟨areaIndex (3,6,9),true,(115869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[179,
    116,
    159,
    20,
    174,
    4,
    10],⟨areaIndex (3,4,6),true,(168651/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[180,
    117,
    160,
    21,
    38,
    118,
    8],⟨areaIndex (4,6,7),true,(6527/50000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (4,6,7),true,(6527/50000)⟩,
    ⟨areaIndex (3,4,6),true,(168651/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(115869/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(104257/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(87397/500000)⟩,
    ⟨areaIndex (2,3,5),true,(167911/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(9137/50000)⟩,
    ⟨areaIndex (0,2,3),true,(19779/125000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[181,
    118,
    161,
    22,
    165,
    33,
    99],⟨areaIndex (4,6,8),true,(30979/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[182,
    119,
    162,
    23,
    39,
    25,
    99],⟨areaIndex (4,6,9),true,(19179/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[180,
    116,
    154,
    48,
    25,
    125,
    105],⟨areaIndex (3,7,9),true,(96797/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[163,
    24,
    160,
    164,
    30,
    146,
    39],⟨areaIndex (1,3,6),true,(4637/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[164,
    25,
    161,
    165,
    189,
    38,
    130],⟨areaIndex (1,6,9),true,(124401/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[146,
    107,
    131,
    16,
    32,
    175],⟨areaIndex (0,3,9),false,(441979/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[143,
    107,
    139,
    142,
    132,
    102,
    20],⟨areaIndex (6,8,9),true,(46747/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[117,
    103,
    109,
    116,
    34,
    197,
    193],⟨areaIndex (0,1,9),true,(162279/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,1,9),true,(162279/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(46747/500000)⟩,
    ⟨areaIndex (0,3,9),false,(441979/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(124401/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(4637/31250)⟩,
    ⟨areaIndex (3,7,9),true,(96797/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(19179/125000)⟩,
    ⟨areaIndex (4,6,8),true,(30979/200000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[118,
    104,
    110,
    117,
    15,
    49,
    48],⟨areaIndex (0,2,9),true,(125289/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[119,
    105,
    111,
    118,
    32,
    48,
    46],⟨areaIndex (0,7,9),true,(238753/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[120,
    106,
    112,
    119,
    15,
    25,
    42],⟨areaIndex (2,5,9),true,(20197/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[121,
    107,
    113,
    120,
    15,
    14,
    42],⟨areaIndex (2,6,9),true,(177211/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[122,
    108,
    114,
    121,
    120,
    113,
    33],⟨areaIndex (5,6,9),true,(9439/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[123,
    109,
    115,
    122,
    21,
    22,
    41],⟨areaIndex (5,7,9),true,(21767/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[120,
    28,
    116,
    119,
    31,
    146,
    143],⟨areaIndex (1,7,9),true,(97989/500000)⟩⟩,
    .regular ⟨.polynomial 1,[182,
    37,
    18],⟨areaIndex (0,2,4),true,(148837/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,2,4),true,(148837/500000)⟩,
    ⟨areaIndex (1,7,9),true,(97989/500000)⟩,
    ⟨areaIndex (5,7,9),true,(21767/125000)⟩,
    ⟨areaIndex (5,6,9),true,(9439/100000)⟩,
    ⟨areaIndex (2,6,9),true,(177211/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(20197/100000)⟩,
    ⟨areaIndex (0,7,9),true,(238753/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(125289/500000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 9,[168,
    7,
    130],⟨areaIndex (0,2,8),true,(218289/500000)⟩⟩,
    .regular ⟨.polynomial 40,[184,
    191,
    18],⟨areaIndex (0,3,4),true,(359827/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[170,
    37,
    120],⟨areaIndex (0,3,8),true,(89471/250000)⟩⟩,
    .regular ⟨.polynomial 10,[186,
    37,
    19],⟨areaIndex (0,4,7),true,(163137/500000)⟩⟩,
    .regular ⟨.polynomial 42,[187,
    177,
    19],⟨areaIndex (0,4,8),true,(68179/200000)⟩⟩,
    .regular ⟨.polynomial 20,[188,
    177,
    19],⟨areaIndex (0,4,9),true,(170277/500000)⟩⟩,
    .regular ⟨.polynomial 21,[174,
    12,
    110],⟨areaIndex (0,7,8),true,(424753/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[156,
    19,
    131],⟨areaIndex (1,3,5),true,(20899/62500)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,3,5),true,(20899/62500)⟩,
    ⟨areaIndex (0,7,8),true,(424753/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(170277/500000)⟩,
    ⟨areaIndex (0,4,8),true,(68179/200000)⟩,
    ⟨areaIndex (0,4,7),true,(163137/500000)⟩,
    ⟨areaIndex (0,3,8),true,(89471/250000)⟩,
    ⟨areaIndex (0,3,4),true,(359827/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(218289/500000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 22,[150,
    35,
    126],⟨areaIndex (1,3,8),true,(3869/12500)⟩⟩,
    .regular ⟨.polynomial 11,[158,
    50,
    46],⟨areaIndex (1,5,8),true,(329229/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[159,
    21,
    13],⟨areaIndex (1,5,9),true,(311791/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[153,
    12,
    115],⟨areaIndex (1,7,8),true,(190989/500000)⟩⟩,
    .regular ⟨.polynomial 23,[142,
    52,
    124],⟨areaIndex (2,4,8),true,(310353/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[143,
    18,
    43],⟨areaIndex (2,5,8),true,(78149/200000)⟩⟩,
    .regular ⟨.polynomial 2,[144,
    18,
    23],⟨areaIndex (2,6,8),true,(72741/200000)⟩⟩,
    .regular ⟨.polynomial 25,[133,
    136,
    45],⟨areaIndex (3,5,8),true,(11271/40000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (3,5,8),true,(11271/40000)⟩,
    ⟨areaIndex (2,6,8),true,(72741/200000)⟩,
    ⟨areaIndex (2,5,8),true,(78149/200000)⟩,
    ⟨areaIndex (2,4,8),true,(310353/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(190989/500000)⟩,
    ⟨areaIndex (1,5,9),true,(311791/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(329229/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(3869/12500)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 3,[134,
    34,
    25],⟨areaIndex (3,6,8),true,(302363/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[129,
    53,
    121],⟨areaIndex (4,7,8),true,(38851/125000)⟩⟩,
    .regular ⟨.polynomial 26,[48,
    20,
    122],⟨areaIndex (5,7,8),true,(362911/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[226,
    17,
    225,
    42,
    217],⟨areaIndex (0,1,3),true,(20201/200000)⟩⟩,
    .regular ⟨.polynomial 45,[227,
    62,
    226,
    183,
    185],⟨areaIndex (0,1,8),true,(200169/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[0,
    148,
    16,
    12,
    207],⟨areaIndex (1,4,8),true,(247433/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    5,
    195,
    13,
    208],⟨areaIndex (1,6,8),true,(34237/250000)⟩⟩,
    .regular ⟨.polynomial 14,[30,
    148,
    17,
    160,
    33],⟨areaIndex (2,4,9),true,(3887/31250)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,4,9),true,(3887/31250)⟩,
    ⟨areaIndex (1,6,8),true,(34237/250000)⟩,
    ⟨areaIndex (1,4,8),true,(247433/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(200169/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(20201/200000)⟩,
    ⟨areaIndex (5,7,8),true,(362911/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(38851/125000)⟩,
    ⟨areaIndex (3,6,8),true,(302363/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 29,[47,
    143,
    21,
    163,
    162],⟨areaIndex (0,3,7),true,(130333/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[25,
    198,
    24,
    208,
    205],⟨areaIndex (0,2,6),true,(50221/500000)⟩⟩,
    .regular ⟨.polynomial 6,[203,
    11,
    199,
    160,
    128],⟨areaIndex (5,6,8),true,(49653/500000)⟩⟩,
    .regular ⟨.polynomial 46,[25,
    200,
    24,
    210,
    207],⟨areaIndex (0,3,6),true,(98179/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[22,
    41,
    34,
    153,
    38],⟨areaIndex (4,7,9),true,(124821/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[23,
    147,
    197,
    154,
    140],⟨areaIndex (0,3,9),true,(85949/500000)⟩⟩,
    .regular ⟨.polynomial 15,[213,
    23,
    26,
    203,
    210],⟨areaIndex (0,6,7),true,(6421/62500)⟩⟩,
    .regular ⟨.polynomial 31,[198,
    150,
    22,
    170,
    169],⟨areaIndex (1,3,7),true,(119653/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,3,7),true,(119653/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(6421/62500)⟩,
    ⟨areaIndex (0,3,9),true,(85949/500000)⟩,
    ⟨areaIndex (4,7,9),true,(124821/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(98179/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(49653/500000)⟩,
    ⟨areaIndex (0,2,6),true,(50221/500000)⟩,
    ⟨areaIndex (0,3,7),true,(130333/1000000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 32,[196,
    10,
    195,
    186,
    179],⟨areaIndex (1,2,4),true,(5029/25000)⟩⟩,
    .regular ⟨.polynomial 33,[197,
    148,
    187,
    19,
    180],⟨areaIndex (2,4,5),true,(70343/500000)⟩⟩,
    .regular ⟨.polynomial 16,[24,
    164,
    176,
    20,
    196],⟨areaIndex (5,8,9),true,(47897/500000)⟩⟩,
    .regular ⟨.polynomial 34,[27,
    162,
    26,
    63,
    157],⟨areaIndex (1,3,4),true,(114843/500000)⟩⟩,
    .regular ⟨.polynomial 35,[0,
    151,
    190,
    163,
    186],⟨areaIndex (3,4,5),true,(65721/500000)⟩⟩,
    .regular ⟨.polynomial 17,[26,
    155,
    179,
    158,
    144],⟨areaIndex (1,3,9),true,(4941/40000)⟩⟩,
    .regular ⟨.polynomial 36,[192,
    26,
    16,
    186,
    185],⟨areaIndex (1,4,7),true,(189727/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[193,
    21,
    0,
    154,
    189],⟨areaIndex (4,5,7),true,(138277/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,5,7),true,(138277/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(189727/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(4941/40000)⟩,
    ⟨areaIndex (3,4,5),true,(65721/500000)⟩,
    ⟨areaIndex (1,3,4),true,(114843/500000)⟩,
    ⟨areaIndex (5,8,9),true,(47897/500000)⟩,
    ⟨areaIndex (2,4,5),true,(70343/500000)⟩,
    ⟨areaIndex (1,2,4),true,(5029/25000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 37,[61,
    159,
    179,
    24,
    178],⟨areaIndex (3,5,7),true,(56779/500000)⟩⟩,
    .support 19 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [40,
    227] ⟨areaIndex (0,2,3),true,(15827/100000)⟩,
    .support 38 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [29,
    168] ⟨areaIndex (2,3,4),true,(36553/200000)⟩,
    .support 39 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    165] ⟨areaIndex (2,3,5),true,(167947/1000000)⟩,
    .support 8 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [29,
    164] ⟨areaIndex (2,3,6),true,(17483/100000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,4,false⟩,[250,
    197,
    228,
    249,
    45,
    12],⟨areaIndex (2,4,6),true,(4171/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[251,
    198,
    229,
    250,
    16,
    8,
    171],⟨areaIndex (3,6,9),true,(115873/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[244,
    181,
    224,
    21,
    45,
    4,
    10],⟨areaIndex (3,4,6),true,(168657/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (3,4,6),true,(168657/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(115873/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(4171/40000)⟩,
    ⟨areaIndex (2,3,6),true,(17483/100000)⟩,
    ⟨areaIndex (2,3,5),true,(167947/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(36553/200000)⟩,
    ⟨areaIndex (0,2,3),true,(15827/100000)⟩,
    ⟨areaIndex (3,5,7),true,(56779/500000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[245,
    182,
    225,
    22,
    44,
    183,
    8],⟨areaIndex (4,6,7),true,(130543/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[246,
    183,
    226,
    23,
    44,
    36,
    164],⟨areaIndex (4,6,8),true,(77451/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[247,
    184,
    227,
    24,
    44,
    26,
    164],⟨areaIndex (4,6,9),true,(153459/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[245,
    181,
    219,
    58,
    26,
    190,
    170],⟨areaIndex (3,7,9),true,(96799/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[228,
    25,
    225,
    229,
    32,
    44,
    43],⟨areaIndex (1,3,6),true,(18551/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[229,
    26,
    226,
    230,
    256,
    201,
    41],⟨areaIndex (1,6,7),true,(75037/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[230,
    27,
    227,
    231,
    62,
    43,
    196],⟨areaIndex (1,6,9),true,(62203/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[212,
    173,
    197,
    17,
    35,
    241],⟨areaIndex (0,3,9),false,(17679/40000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (0,3,9),false,(17679/40000)⟩,
    ⟨areaIndex (1,6,9),true,(62203/500000)⟩,
    ⟨areaIndex (1,6,7),true,(75037/500000)⟩,
    ⟨areaIndex (1,3,6),true,(18551/125000)⟩,
    ⟨areaIndex (3,7,9),true,(96799/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(153459/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(77451/500000)⟩,
    ⟨areaIndex (4,6,7),true,(130543/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[209,
    173,
    205,
    208,
    198,
    168,
    21],⟨areaIndex (6,8,9),true,(46749/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[201,
    161,
    199,
    58,
    261,
    26,
    230],⟨areaIndex (0,6,9),true,(94123/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[184,
    170,
    176,
    183,
    38,
    264,
    37],⟨areaIndex (0,1,9),true,(81147/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[185,
    171,
    177,
    184,
    17,
    59,
    58],⟨areaIndex (0,2,9),true,(3133/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[186,
    172,
    178,
    185,
    35,
    56,
    53],⟨areaIndex (0,7,9),true,(14923/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[187,
    173,
    179,
    186,
    17,
    27,
    47],⟨areaIndex (2,5,9),true,(20201/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[188,
    174,
    180,
    187,
    17,
    16,
    47],⟨areaIndex (2,6,9),true,(35449/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[189,
    175,
    181,
    188,
    187,
    180,
    36],⟨areaIndex (5,6,9),true,(47197/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (5,6,9),true,(47197/500000)⟩,
    ⟨areaIndex (2,6,9),true,(35449/200000)⟩,
    ⟨areaIndex (2,5,9),true,(20201/100000)⟩,
    ⟨areaIndex (0,7,9),true,(14923/62500)⟩,
    ⟨areaIndex (0,2,9),true,(3133/12500)⟩,
    ⟨areaIndex (0,1,9),true,(81147/500000)⟩,
    ⟨areaIndex (0,6,9),true,(94123/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(46749/500000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[190,
    176,
    182,
    189,
    23,
    24,
    45],⟨areaIndex (5,7,9),true,(43541/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[187,
    30,
    183,
    186,
    33,
    213,
    53],⟨areaIndex (1,7,9),true,(97991/500000)⟩⟩,
    .regular ⟨.polynomial 1,[249,
    40,
    20],⟨areaIndex (0,2,4),true,(297717/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[235,
    7,
    197],⟨areaIndex (0,2,8),true,(2729/6250)⟩⟩,
    .regular ⟨.polynomial 40,[251,
    40,
    20],⟨areaIndex (0,3,4),true,(89959/250000)⟩⟩,
    .regular ⟨.polynomial 41,[237,
    39,
    187],⟨areaIndex (0,3,8),true,(178949/500000)⟩⟩,
    .regular ⟨.polynomial 10,[253,
    39,
    21],⟨areaIndex (0,4,7),true,(326279/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[254,
    244,
    21],⟨areaIndex (0,4,8),true,(170451/500000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,4,8),true,(170451/500000)⟩,
    ⟨areaIndex (0,4,7),true,(326279/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(178949/500000)⟩,
    ⟨areaIndex (0,3,4),true,(89959/250000)⟩,
    ⟨areaIndex (0,2,8),true,(2729/6250)⟩,
    ⟨areaIndex (0,2,4),true,(297717/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(97991/500000)⟩,
    ⟨areaIndex (5,7,9),true,(43541/250000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 20,[255,
    14,
    21],⟨areaIndex (0,4,9),true,(170291/500000)⟩⟩,
    .regular ⟨.polynomial 21,[241,
    12,
    177],⟨areaIndex (0,7,8),true,(6637/15625)⟩⟩,
    .regular ⟨.polynomial 43,[223,
    21,
    198],⟨areaIndex (1,3,5),true,(41801/125000)⟩⟩,
    .regular ⟨.polynomial 22,[217,
    37,
    193],⟨areaIndex (1,3,8),true,(12381/40000)⟩⟩,
    .regular ⟨.polynomial 47,[225,
    22,
    186],⟨areaIndex (1,5,7),true,(168037/500000)⟩⟩,
    .regular ⟨.polynomial 11,[226,
    54,
    50],⟨areaIndex (1,5,8),true,(164627/500000)⟩⟩,
    .regular ⟨.polynomial 12,[227,
    23,
    14],⟨areaIndex (1,5,9),true,(1559/5000)⟩⟩,
    .regular ⟨.polynomial 44,[221,
    13,
    183],⟨areaIndex (1,7,8),true,(190991/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (1,7,8),true,(190991/500000)⟩,
    ⟨areaIndex (1,5,9),true,(1559/5000)⟩,
    ⟨areaIndex (1,5,8),true,(164627/500000)⟩,
    ⟨areaIndex (1,5,7),true,(168037/500000)⟩,
    ⟨areaIndex (1,3,8),true,(12381/40000)⟩,
    ⟨areaIndex (1,3,5),true,(41801/125000)⟩,
    ⟨areaIndex (0,7,8),true,(6637/15625)⟩,
    ⟨areaIndex (0,4,9),true,(170291/500000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 23,[210,
    56,
    192],⟨areaIndex (2,4,8),true,(19399/62500)⟩⟩,
    .regular ⟨.polynomial 24,[211,
    19,
    46],⟨areaIndex (2,5,8),true,(97701/250000)⟩⟩,
    .regular ⟨.polynomial 2,[212,
    19,
    25],⟨areaIndex (2,6,8),true,(363743/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[201,
    204,
    48],⟨areaIndex (3,5,8),true,(140897/500000)⟩⟩,
    .regular ⟨.polynomial 3,[202,
    37,
    27],⟨areaIndex (3,6,8),true,(302371/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[197,
    56,
    189],⟨areaIndex (4,7,8),true,(310821/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[51,
    21,
    190],⟨areaIndex (5,7,8),true,(181479/500000)⟩⟩,
    .regular ⟨.polynomial 27,[294,
    18,
    293,
    45,
    285],⟨areaIndex (0,1,3),true,(101019/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (0,1,3),true,(101019/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(181479/500000)⟩,
    ⟨areaIndex (4,7,8),true,(310821/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(302371/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(140897/500000)⟩,
    ⟨areaIndex (2,6,8),true,(363743/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(97701/250000)⟩,
    ⟨areaIndex (2,4,8),true,(19399/62500)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 0,[21,
    240,
    271,
    55,
    293],⟨areaIndex (2,4,6),true,(26071/250000)⟩⟩,
    .regular ⟨.polynomial 45,[296,
    67,
    295,
    252,
    254],⟨areaIndex (0,1,8),true,(200171/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[0,
    217,
    18,
    14,
    276],⟨areaIndex (1,4,8),true,(3093/12500)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    6,
    264,
    15,
    277],⟨areaIndex (1,6,8),true,(17119/125000)⟩⟩,
    .regular ⟨.polynomial 14,[32,
    217,
    19,
    229,
    36],⟨areaIndex (2,4,9),true,(31101/250000)⟩⟩,
    .regular ⟨.polynomial 29,[51,
    212,
    23,
    232,
    231],⟨areaIndex (0,3,7),true,(65173/500000)⟩⟩,
    .regular ⟨.polynomial 5,[27,
    267,
    26,
    277,
    274],⟨areaIndex (0,2,6),true,(12557/125000)⟩⟩,
    .regular ⟨.polynomial 6,[272,
    12,
    268,
    229,
    197],⟨areaIndex (5,6,8),true,(49657/500000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,6,8),true,(49657/500000)⟩,
    ⟨areaIndex (0,2,6),true,(12557/125000)⟩,
    ⟨areaIndex (0,3,7),true,(65173/500000)⟩,
    ⟨areaIndex (2,4,9),true,(31101/250000)⟩,
    ⟨areaIndex (1,6,8),true,(17119/125000)⟩,
    ⟨areaIndex (1,4,8),true,(3093/12500)⟩,
    ⟨areaIndex (0,1,8),true,(200171/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(26071/250000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 46,[27,
    269,
    26,
    279,
    276],⟨areaIndex (0,3,6),true,(49091/500000)⟩⟩,
    .regular ⟨.polynomial 7,[24,
    45,
    36,
    222,
    41],⟨areaIndex (4,7,9),true,(124833/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[25,
    216,
    266,
    223,
    209],⟨areaIndex (0,3,9),true,(171909/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[282,
    25,
    28,
    272,
    279],⟨areaIndex (0,6,7),true,(102739/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[267,
    219,
    24,
    239,
    238],⟨areaIndex (1,3,7),true,(59827/500000)⟩⟩,
    .regular ⟨.polynomial 32,[265,
    10,
    264,
    255,
    248],⟨areaIndex (1,2,4),true,(100581/500000)⟩⟩,
    .regular ⟨.polynomial 33,[266,
    217,
    256,
    20,
    249],⟨areaIndex (2,4,5),true,(140703/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[25,
    233,
    245,
    21,
    265],⟨areaIndex (5,8,9),true,(19161/200000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (5,8,9),true,(19161/200000)⟩,
    ⟨areaIndex (2,4,5),true,(140703/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(100581/500000)⟩,
    ⟨areaIndex (1,3,7),true,(59827/500000)⟩,
    ⟨areaIndex (0,6,7),true,(102739/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(171909/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(124833/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(49091/500000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 34,[29,
    231,
    28,
    67,
    226],⟨areaIndex (1,3,4),true,(2297/10000)⟩⟩,
    .regular ⟨.polynomial 35,[0,
    220,
    259,
    232,
    255],⟨areaIndex (3,4,5),true,(32861/250000)⟩⟩,
    .regular ⟨.polynomial 17,[27,
    224,
    248,
    227,
    213],⟨areaIndex (1,3,9),true,(15441/125000)⟩⟩,
    .regular ⟨.polynomial 36,[261,
    27,
    16,
    30,
    254],⟨areaIndex (1,4,7),true,(189731/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[262,
    22,
    0,
    223,
    258],⟨areaIndex (4,5,7),true,(69141/500000)⟩⟩,
    .regular ⟨.polynomial 37,[65,
    228,
    248,
    25,
    247],⟨areaIndex (3,5,7),true,(113571/1000000)⟩⟩,
    .support 19 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [42,
    296] ⟨areaIndex (0,2,3),true,(39573/250000)⟩,
    .support 38 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    237] ⟨areaIndex (2,3,4),true,(182783/1000000)⟩]
def state26 : List Endpoint := [⟨areaIndex (2,3,4),true,(182783/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(39573/250000)⟩,
    ⟨areaIndex (3,5,7),true,(113571/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(69141/500000)⟩,
    ⟨areaIndex (1,4,7),true,(189731/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(15441/125000)⟩,
    ⟨areaIndex (3,4,5),true,(32861/250000)⟩,
    ⟨areaIndex (1,3,4),true,(2297/10000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.support 39 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [30,
    234] ⟨areaIndex (2,3,5),true,(167973/1000000)⟩,
    .support 8 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [30,
    233] ⟨areaIndex (2,3,6),true,(174849/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[319,
    266,
    297,
    318,
    15,
    7,
    239],⟨areaIndex (3,6,9),true,(28969/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[312,
    249,
    292,
    20,
    46,
    3,
    9],⟨areaIndex (3,4,6),true,(84331/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[313,
    250,
    293,
    21,
    45,
    251,
    7],⟨areaIndex (4,6,7),true,(65273/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[314,
    251,
    294,
    22,
    45,
    36,
    232],⟨areaIndex (4,6,8),true,(154907/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[315,
    252,
    295,
    23,
    45,
    25,
    232],⟨areaIndex (4,6,9),true,(153477/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[313,
    249,
    287,
    59,
    25,
    258,
    238],⟨areaIndex (3,7,9),true,(121/1250)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (3,7,9),true,(121/1250)⟩,
    ⟨areaIndex (4,6,9),true,(153477/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(154907/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(65273/500000)⟩,
    ⟨areaIndex (3,4,6),true,(84331/500000)⟩,
    ⟨areaIndex (3,6,9),true,(28969/250000)⟩,
    ⟨areaIndex (2,3,6),true,(174849/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(167973/1000000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[296,
    24,
    293,
    297,
    32,
    45,
    44],⟨areaIndex (1,3,6),true,(74211/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,7,false⟩,[297,
    25,
    294,
    298,
    324,
    44,
    41],⟨areaIndex (1,6,7),true,(6003/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[298,
    26,
    295,
    299,
    63,
    43,
    264],⟨areaIndex (1,6,9),true,(124409/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[280,
    241,
    265,
    16,
    35,
    309],⟨areaIndex (0,3,9),false,(441973/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,4,5,false⟩,[281,
    242,
    266,
    17,
    278,
    18,
    239],⟨areaIndex (4,5,9),true,(63283/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[278,
    242,
    274,
    277,
    267,
    237,
    21],⟨areaIndex (6,8,9),true,(187/2000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[252,
    238,
    244,
    251,
    38,
    332,
    36],⟨areaIndex (0,1,9),true,(81151/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[253,
    239,
    245,
    252,
    16,
    60,
    59],⟨areaIndex (0,2,9),true,(10027/40000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (0,2,9),true,(10027/40000)⟩,
    ⟨areaIndex (0,1,9),true,(81151/500000)⟩,
    ⟨areaIndex (6,8,9),true,(187/2000)⟩,
    ⟨areaIndex (4,5,9),true,(63283/500000)⟩,
    ⟨areaIndex (0,3,9),false,(441973/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(124409/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(6003/40000)⟩,
    ⟨areaIndex (1,3,6),true,(74211/500000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[254,
    240,
    246,
    253,
    34,
    57,
    54],⟨areaIndex (0,7,9),true,(11939/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[255,
    241,
    247,
    254,
    16,
    26,
    47],⟨areaIndex (2,5,9),true,(202039/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[256,
    242,
    248,
    255,
    16,
    41,
    47],⟨areaIndex (2,6,9),true,(177263/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[257,
    243,
    249,
    256,
    255,
    248,
    35],⟨areaIndex (5,6,9),true,(23599/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[258,
    244,
    250,
    257,
    22,
    23,
    45],⟨areaIndex (5,7,9),true,(174183/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[255,
    29,
    251,
    254,
    32,
    56,
    53],⟨areaIndex (1,7,9),true,(12249/62500)⟩⟩,
    .regular ⟨.polynomial 1,[317,
    39,
    45],⟨areaIndex (0,2,4),true,(14887/50000)⟩⟩,
    .regular ⟨.polynomial 9,[303,
    7,
    265],⟨areaIndex (0,2,8),true,(17467/40000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,2,8),true,(17467/40000)⟩,
    ⟨areaIndex (0,2,4),true,(14887/50000)⟩,
    ⟨areaIndex (1,7,9),true,(12249/62500)⟩,
    ⟨areaIndex (5,7,9),true,(174183/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(23599/250000)⟩,
    ⟨areaIndex (2,6,9),true,(177263/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(202039/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(11939/50000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 40,[319,
    39,
    20],⟨areaIndex (0,3,4),true,(89961/250000)⟩⟩,
    .regular ⟨.polynomial 41,[305,
    38,
    255],⟨areaIndex (0,3,8),true,(357909/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[321,
    38,
    21],⟨areaIndex (0,4,7),true,(65257/200000)⟩⟩,
    .regular ⟨.polynomial 42,[322,
    312,
    21],⟨areaIndex (0,4,8),true,(340907/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[323,
    82,
    21],⟨areaIndex (0,4,9),true,(1703/5000)⟩⟩,
    .regular ⟨.polynomial 21,[309,
    12,
    245],⟨areaIndex (0,7,8),true,(21239/50000)⟩⟩,
    .regular ⟨.polynomial 43,[291,
    21,
    266],⟨areaIndex (1,3,5),true,(167211/500000)⟩⟩,
    .regular ⟨.polynomial 22,[285,
    36,
    261],⟨areaIndex (1,3,8),true,(38691/125000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (1,3,8),true,(38691/125000)⟩,
    ⟨areaIndex (1,3,5),true,(167211/500000)⟩,
    ⟨areaIndex (0,7,8),true,(21239/50000)⟩,
    ⟨areaIndex (0,4,9),true,(1703/5000)⟩,
    ⟨areaIndex (0,4,8),true,(340907/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(65257/200000)⟩,
    ⟨areaIndex (0,3,8),true,(357909/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(89961/250000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 47,[293,
    22,
    254],⟨areaIndex (1,5,7),true,(13443/40000)⟩⟩,
    .regular ⟨.polynomial 11,[294,
    53,
    49],⟨areaIndex (1,5,8),true,(164633/500000)⟩⟩,
    .regular ⟨.polynomial 12,[295,
    23,
    14],⟨areaIndex (1,5,9),true,(62361/200000)⟩⟩,
    .regular ⟨.polynomial 44,[289,
    13,
    251],⟨areaIndex (1,7,8),true,(11937/31250)⟩⟩,
    .regular ⟨.polynomial 23,[278,
    55,
    260],⟨areaIndex (2,4,8),true,(77601/250000)⟩⟩,
    .regular ⟨.polynomial 24,[279,
    19,
    45],⟨areaIndex (2,5,8),true,(97711/250000)⟩⟩,
    .regular ⟨.polynomial 2,[280,
    19,
    24],⟨areaIndex (2,6,8),true,(363763/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[269,
    272,
    47],⟨areaIndex (3,5,8),true,(56361/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,5,8),true,(56361/200000)⟩,
    ⟨areaIndex (2,6,8),true,(363763/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(97711/250000)⟩,
    ⟨areaIndex (2,4,8),true,(77601/250000)⟩,
    ⟨areaIndex (1,7,8),true,(11937/31250)⟩,
    ⟨areaIndex (1,5,9),true,(62361/200000)⟩,
    ⟨areaIndex (1,5,8),true,(164633/500000)⟩,
    ⟨areaIndex (1,5,7),true,(13443/40000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 3,[270,
    37,
    26],⟨areaIndex (3,6,8),true,(37797/125000)⟩⟩,
    .regular ⟨.polynomial 13,[265,
    55,
    257],⟨areaIndex (4,7,8),true,(310833/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[50,
    21,
    258],⟨areaIndex (5,7,8),true,(90747/250000)⟩⟩,
    .regular ⟨.polynomial 27,[362,
    18,
    361,
    44,
    353],⟨areaIndex (0,1,3),true,(25257/250000)⟩⟩,
    .regular ⟨.polynomial 0,[21,
    308,
    339,
    54,
    361],⟨areaIndex (2,4,6),true,(104289/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[364,
    66,
    363,
    320,
    322],⟨areaIndex (0,1,8),true,(50043/250000)⟩⟩,
    .regular ⟨.polynomial 28,[0,
    285,
    18,
    14,
    344],⟨areaIndex (1,4,8),true,(49489/200000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    6,
    332,
    15,
    345],⟨areaIndex (1,6,8),true,(68477/500000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (1,6,8),true,(68477/500000)⟩,
    ⟨areaIndex (1,4,8),true,(49489/200000)⟩,
    ⟨areaIndex (0,1,8),true,(50043/250000)⟩,
    ⟨areaIndex (2,4,6),true,(104289/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(25257/250000)⟩,
    ⟨areaIndex (5,7,8),true,(90747/250000)⟩,
    ⟨areaIndex (4,7,8),true,(310833/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(37797/125000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 14,[32,
    285,
    19,
    297,
    36],⟨areaIndex (2,4,9),true,(1944/15625)⟩⟩,
    .regular ⟨.polynomial 29,[50,
    280,
    23,
    300,
    299],⟨areaIndex (0,3,7),true,(65177/500000)⟩⟩,
    .regular ⟨.polynomial 5,[27,
    335,
    26,
    345,
    342],⟨areaIndex (0,2,6),true,(6279/62500)⟩⟩,
    .regular ⟨.polynomial 6,[340,
    12,
    336,
    297,
    265],⟨areaIndex (5,6,8),true,(99319/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[27,
    337,
    26,
    347,
    344],⟨areaIndex (0,3,6),true,(19637/200000)⟩⟩,
    .regular ⟨.polynomial 7,[24,
    45,
    36,
    290,
    41],⟨areaIndex (4,7,9),true,(124841/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[25,
    284,
    334,
    291,
    277],⟨areaIndex (0,3,9),true,(42979/250000)⟩⟩,
    .regular ⟨.polynomial 15,[350,
    25,
    28,
    340,
    347],⟨areaIndex (0,6,7),true,(51371/500000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (0,6,7),true,(51371/500000)⟩,
    ⟨areaIndex (0,3,9),true,(42979/250000)⟩,
    ⟨areaIndex (4,7,9),true,(124841/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(19637/200000)⟩,
    ⟨areaIndex (5,6,8),true,(99319/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(6279/62500)⟩,
    ⟨areaIndex (0,3,7),true,(65177/500000)⟩,
    ⟨areaIndex (2,4,9),true,(1944/15625)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 31,[335,
    287,
    24,
    307,
    306],⟨areaIndex (1,3,7),true,(23931/200000)⟩⟩,
    .regular ⟨.polynomial 32,[333,
    10,
    332,
    323,
    316],⟨areaIndex (1,2,4),true,(50291/250000)⟩⟩,
    .regular ⟨.polynomial 33,[334,
    285,
    324,
    20,
    317],⟨areaIndex (2,4,5),true,(70357/500000)⟩⟩,
    .regular ⟨.polynomial 16,[25,
    301,
    313,
    21,
    333],⟨areaIndex (5,8,9),true,(23953/250000)⟩⟩,
    .regular ⟨.polynomial 34,[29,
    299,
    28,
    66,
    294],⟨areaIndex (1,3,4),true,(229709/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[0,
    288,
    327,
    300,
    323],⟨areaIndex (3,4,5),true,(26289/200000)⟩⟩,
    .regular ⟨.polynomial 17,[27,
    292,
    316,
    295,
    281],⟨areaIndex (1,3,9),true,(123529/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[329,
    27,
    16,
    30,
    322],⟨areaIndex (1,4,7),true,(189733/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (1,4,7),true,(189733/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(123529/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(26289/200000)⟩,
    ⟨areaIndex (1,3,4),true,(229709/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(23953/250000)⟩,
    ⟨areaIndex (2,4,5),true,(70357/500000)⟩,
    ⟨areaIndex (1,2,4),true,(50291/250000)⟩,
    ⟨areaIndex (1,3,7),true,(23931/200000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 18,[330,
    22,
    0,
    291,
    326],⟨areaIndex (4,5,7),true,(138287/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[64,
    296,
    316,
    25,
    315],⟨areaIndex (3,5,7),true,(113581/1000000)⟩⟩,
    .support 19 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [42,
    364] ⟨areaIndex (0,2,3),true,(31661/200000)⟩,
    .support 38 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    305] ⟨areaIndex (2,3,4),true,(36559/200000)⟩,
    .support 39 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [30,
    302] ⟨areaIndex (2,3,5),true,(16799/100000)⟩,
    .support 8 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [30,
    301] ⟨areaIndex (2,3,6),true,(87429/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[387,
    334,
    365,
    386,
    15,
    7,
    307],⟨areaIndex (3,6,9),true,(57939/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[380,
    317,
    360,
    20,
    46,
    3,
    9],⟨areaIndex (3,4,6),true,(84333/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,4,6),true,(84333/500000)⟩,
    ⟨areaIndex (3,6,9),true,(57939/500000)⟩,
    ⟨areaIndex (2,3,6),true,(87429/500000)⟩,
    ⟨areaIndex (2,3,5),true,(16799/100000)⟩,
    ⟨areaIndex (2,3,4),true,(36559/200000)⟩,
    ⟨areaIndex (0,2,3),true,(31661/200000)⟩,
    ⟨areaIndex (3,5,7),true,(113581/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(138287/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[381,
    318,
    361,
    21,
    45,
    319,
    7],⟨areaIndex (4,6,7),true,(32637/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[382,
    319,
    362,
    22,
    45,
    36,
    300],⟨areaIndex (4,6,8),true,(15491/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[383,
    320,
    363,
    23,
    45,
    25,
    61],⟨areaIndex (4,6,9),true,(9593/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[381,
    317,
    355,
    59,
    25,
    326,
    306],⟨areaIndex (3,7,9),true,(96801/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[364,
    24,
    361,
    365,
    32,
    45,
    44],⟨areaIndex (1,3,6),true,(148431/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[365,
    25,
    362,
    366,
    62,
    42,
    331],⟨areaIndex (1,6,9),true,(124411/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[347,
    308,
    332,
    15,
    34,
    376],⟨areaIndex (0,3,9),false,(110493/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[344,
    308,
    340,
    343,
    333,
    303,
    19],⟨areaIndex (6,8,9),true,(93501/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (6,8,9),true,(93501/1000000)⟩,
    ⟨areaIndex (0,3,9),false,(110493/250000)⟩,
    ⟨areaIndex (1,6,9),true,(124411/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(148431/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(96801/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(9593/62500)⟩,
    ⟨areaIndex (4,6,8),true,(15491/100000)⟩,
    ⟨areaIndex (4,6,7),true,(32637/250000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[318,
    304,
    310,
    317,
    36,
    398,
    34],⟨areaIndex (0,1,9),true,(162307/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[319,
    305,
    311,
    318,
    14,
    58,
    57],⟨areaIndex (0,2,9),true,(50139/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[320,
    306,
    312,
    319,
    32,
    55,
    52],⟨areaIndex (0,7,9),true,(59697/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[321,
    307,
    313,
    320,
    14,
    24,
    45],⟨areaIndex (2,5,9),true,(202057/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[322,
    308,
    314,
    321,
    14,
    39,
    45],⟨areaIndex (2,6,9),true,(22159/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[323,
    309,
    315,
    322,
    321,
    314,
    33],⟨areaIndex (5,6,9),true,(94397/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[324,
    310,
    316,
    323,
    20,
    21,
    43],⟨areaIndex (5,7,9),true,(43549/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[321,
    27,
    317,
    320,
    30,
    54,
    51],⟨areaIndex (1,7,9),true,(39197/200000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (1,7,9),true,(39197/200000)⟩,
    ⟨areaIndex (5,7,9),true,(43549/250000)⟩,
    ⟨areaIndex (5,6,9),true,(94397/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(22159/125000)⟩,
    ⟨areaIndex (2,5,9),true,(202057/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(59697/250000)⟩,
    ⟨areaIndex (0,2,9),true,(50139/200000)⟩,
    ⟨areaIndex (0,1,9),true,(162307/1000000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 1,[383,
    37,
    43],⟨areaIndex (0,2,4),true,(297753/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[369,
    7,
    331],⟨areaIndex (0,2,8),true,(87339/200000)⟩⟩,
    .regular ⟨.polynomial 40,[385,
    37,
    18],⟨areaIndex (0,3,4),true,(359851/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[371,
    36,
    321],⟨areaIndex (0,3,8),true,(89479/250000)⟩⟩,
    .regular ⟨.polynomial 10,[387,
    36,
    19],⟨areaIndex (0,4,7),true,(32629/100000)⟩⟩,
    .regular ⟨.polynomial 42,[388,
    378,
    19],⟨areaIndex (0,4,8),true,(34091/100000)⟩⟩,
    .regular ⟨.polynomial 20,[389,
    148,
    19],⟨areaIndex (0,4,9),true,(340611/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[375,
    12,
    311],⟨areaIndex (0,7,8),true,(106197/250000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,7,8),true,(106197/250000)⟩,
    ⟨areaIndex (0,4,9),true,(340611/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(34091/100000)⟩,
    ⟨areaIndex (0,4,7),true,(32629/100000)⟩,
    ⟨areaIndex (0,3,8),true,(89479/250000)⟩,
    ⟨areaIndex (0,3,4),true,(359851/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(87339/200000)⟩,
    ⟨areaIndex (0,2,4),true,(297753/1000000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 43,[357,
    19,
    332],⟨areaIndex (1,3,5),true,(334431/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[351,
    34,
    327],⟨areaIndex (1,3,8),true,(309529/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[359,
    50,
    46],⟨areaIndex (1,5,8),true,(329273/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[360,
    21,
    13],⟨areaIndex (1,5,9),true,(4872/15625)⟩⟩,
    .regular ⟨.polynomial 44,[354,
    12,
    316],⟨areaIndex (1,7,8),true,(76397/200000)⟩⟩,
    .regular ⟨.polynomial 23,[343,
    52,
    325],⟨areaIndex (2,4,8),true,(19401/62500)⟩⟩,
    .regular ⟨.polynomial 24,[344,
    18,
    42],⟨areaIndex (2,5,8),true,(390869/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[345,
    18,
    23],⟨areaIndex (2,6,8),true,(363773/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (2,6,8),true,(363773/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(390869/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(19401/62500)⟩,
    ⟨areaIndex (1,7,8),true,(76397/200000)⟩,
    ⟨areaIndex (1,5,9),true,(4872/15625)⟩,
    ⟨areaIndex (1,5,8),true,(329273/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(309529/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(334431/1000000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 25,[334,
    337,
    44],⟨areaIndex (3,5,8),true,(70453/250000)⟩⟩,
    .regular ⟨.polynomial 3,[335,
    34,
    25],⟨areaIndex (3,6,8),true,(302379/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[330,
    52,
    322],⟨areaIndex (4,7,8),true,(310841/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[47,
    20,
    323],⟨areaIndex (5,7,8),true,(5672/15625)⟩⟩,
    .regular ⟨.polynomial 27,[427,
    17,
    426,
    41,
    418],⟨areaIndex (0,1,3),true,(50517/500000)⟩⟩,
    .regular ⟨.polynomial 0,[20,
    373,
    404,
    51,
    426],⟨areaIndex (2,4,6),true,(26073/250000)⟩⟩,
    .regular ⟨.polynomial 45,[429,
    63,
    428,
    385,
    387],⟨areaIndex (0,1,8),true,(200173/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[0,
    350,
    17,
    13,
    409],⟨areaIndex (1,4,8),true,(247447/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,4,8),true,(247447/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(200173/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(26073/250000)⟩,
    ⟨areaIndex (0,1,3),true,(50517/500000)⟩,
    ⟨areaIndex (5,7,8),true,(5672/15625)⟩,
    ⟨areaIndex (4,7,8),true,(310841/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(302379/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(70453/250000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 4,[1,
    6,
    397,
    14,
    410],⟨areaIndex (1,6,8),true,(34239/250000)⟩⟩,
    .regular ⟨.polynomial 14,[31,
    350,
    18,
    362,
    34],⟨areaIndex (2,4,9),true,(62211/500000)⟩⟩,
    .regular ⟨.polynomial 29,[47,
    345,
    22,
    365,
    364],⟨areaIndex (0,3,7),true,(130359/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[26,
    400,
    25,
    410,
    407],⟨areaIndex (0,2,6),true,(100469/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[405,
    12,
    401,
    362,
    330],⟨areaIndex (5,6,8),true,(99321/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[26,
    402,
    25,
    412,
    409],⟨areaIndex (0,3,6),true,(98187/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[23,
    42,
    35,
    355,
    39],⟨areaIndex (4,7,9),true,(62423/500000)⟩⟩,
    .regular ⟨.polynomial 30,[24,
    349,
    399,
    356,
    342],⟨areaIndex (0,3,9),true,(171921/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,3,9),true,(171921/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(62423/500000)⟩,
    ⟨areaIndex (0,3,6),true,(98187/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(99321/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(100469/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(130359/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(62211/500000)⟩,
    ⟨areaIndex (1,6,8),true,(34239/250000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 15,[415,
    24,
    27,
    405,
    412],⟨areaIndex (0,6,7),true,(102743/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[397,
    348,
    387,
    18,
    380],⟨areaIndex (2,4,5),true,(140721/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[23,
    364,
    376,
    19,
    396],⟨areaIndex (5,8,9),true,(11977/125000)⟩⟩,
    .regular ⟨.polynomial 17,[23,
    353,
    377,
    356,
    342],⟨areaIndex (1,3,9),true,(12353/100000)⟩⟩,
    .regular ⟨.polynomial 36,[390,
    23,
    12,
    91,
    383],⟨areaIndex (1,4,7),true,(94867/500000)⟩⟩,
    .regular ⟨.polynomial 18,[391,
    18,
    0,
    352,
    387],⟨areaIndex (4,5,7),true,(13829/100000)⟩⟩,
    .regular ⟨.polynomial 37,[57,
    357,
    377,
    21,
    376],⟨areaIndex (3,5,7),true,(113587/1000000)⟩⟩,
    .support 19 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [37,
    425] ⟨areaIndex (0,2,3),true,(19789/125000)⟩]
def state42 : List Endpoint := [⟨areaIndex (0,2,3),true,(19789/125000)⟩,
    ⟨areaIndex (3,5,7),true,(113587/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(13829/100000)⟩,
    ⟨areaIndex (1,4,7),true,(94867/500000)⟩,
    ⟨areaIndex (1,3,9),true,(12353/100000)⟩,
    ⟨areaIndex (5,8,9),true,(11977/125000)⟩,
    ⟨areaIndex (2,4,5),true,(140721/1000000)⟩,
    ⟨areaIndex (0,6,7),true,(102743/1000000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.support 38 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [26,
    366] ⟨areaIndex (2,3,4),true,(91401/500000)⟩,
    .support 39 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [26,
    363] ⟨areaIndex (2,3,5),true,(168001/1000000)⟩,
    .support 8 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [26,
    362] ⟨areaIndex (2,3,6),true,(174863/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[440,
    377,
    420,
    15,
    40,
    2,
    69],⟨areaIndex (3,4,6),true,(42167/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[441,
    378,
    421,
    16,
    39,
    379,
    6],⟨areaIndex (4,6,7),true,(130549/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[442,
    379,
    422,
    17,
    39,
    31,
    360],⟨areaIndex (4,6,8),true,(4841/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[443,
    380,
    423,
    18,
    39,
    20,
    121],⟨areaIndex (4,6,9),true,(76747/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,3,7,false⟩,[438,
    3,
    430,
    17,
    435,
    375],⟨areaIndex (3,6,7),false,(104153/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,6,7),false,(104153/250000)⟩,
    ⟨areaIndex (4,6,9),true,(76747/500000)⟩,
    ⟨areaIndex (4,6,8),true,(4841/31250)⟩,
    ⟨areaIndex (4,6,7),true,(130549/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(42167/250000)⟩,
    ⟨areaIndex (2,3,6),true,(174863/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(168001/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(91401/500000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[424,
    19,
    421,
    425,
    27,
    39,
    38],⟨areaIndex (1,3,6),true,(148437/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[425,
    20,
    422,
    426,
    56,
    37,
    391],⟨areaIndex (1,6,9),true,(31103/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[407,
    368,
    392,
    14,
    29,
    436],⟨areaIndex (0,3,9),false,(441971/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[404,
    368,
    400,
    403,
    393,
    363,
    16],⟨areaIndex (6,8,9),true,(46751/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[378,
    364,
    370,
    377,
    12,
    51,
    50],⟨areaIndex (0,2,9),true,(250707/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[379,
    365,
    371,
    378,
    26,
    48,
    45],⟨areaIndex (0,7,9),true,(119397/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[380,
    366,
    372,
    379,
    12,
    20,
    39],⟨areaIndex (2,5,9),true,(202069/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[381,
    367,
    373,
    380,
    12,
    33,
    39],⟨areaIndex (2,6,9),true,(177277/1000000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,6,9),true,(177277/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(202069/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(119397/500000)⟩,
    ⟨areaIndex (0,2,9),true,(250707/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(46751/500000)⟩,
    ⟨areaIndex (0,3,9),false,(441971/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(31103/250000)⟩,
    ⟨areaIndex (1,3,6),true,(148437/1000000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[382,
    368,
    374,
    381,
    17,
    18,
    36],⟨areaIndex (5,7,9),true,(34841/200000)⟩⟩,
    .regular ⟨.polynomial 1,[440,
    29,
    35],⟨areaIndex (0,2,4),true,(297761/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[426,
    5,
    388],⟨areaIndex (0,2,8),true,(436707/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[442,
    29,
    15],⟨areaIndex (0,3,4),true,(71971/200000)⟩⟩,
    .regular ⟨.polynomial 41,[428,
    28,
    378],⟨areaIndex (0,3,8),true,(357921/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[444,
    28,
    16],⟨areaIndex (0,4,7),true,(81573/250000)⟩⟩,
    .regular ⟨.polynomial 42,[445,
    435,
    16],⟨areaIndex (0,4,8),true,(21307/62500)⟩⟩,
    .regular ⟨.polynomial 20,[446,
    205,
    16],⟨areaIndex (0,4,9),true,(340617/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,4,9),true,(340617/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(21307/62500)⟩,
    ⟨areaIndex (0,4,7),true,(81573/250000)⟩,
    ⟨areaIndex (0,3,8),true,(357921/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(71971/200000)⟩,
    ⟨areaIndex (0,2,8),true,(436707/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(297761/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(34841/200000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 21,[432,
    10,
    368],⟨areaIndex (0,7,8),true,(212397/500000)⟩⟩,
    .regular ⟨.polynomial 43,[414,
    16,
    389],⟨areaIndex (1,3,5),true,(334437/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[408,
    30,
    384],⟨areaIndex (1,3,8),true,(30953/100000)⟩⟩,
    .regular ⟨.polynomial 11,[416,
    42,
    38],⟨areaIndex (1,5,8),true,(329277/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[398,
    42,
    380],⟨areaIndex (2,4,8),true,(155211/500000)⟩⟩,
    .regular ⟨.polynomial 24,[399,
    14,
    34],⟨areaIndex (2,5,8),true,(78177/200000)⟩⟩,
    .regular ⟨.polynomial 2,[400,
    14,
    18],⟨areaIndex (2,6,8),true,(363779/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[389,
    392,
    36],⟨areaIndex (3,5,8),true,(35227/125000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,5,8),true,(35227/125000)⟩,
    ⟨areaIndex (2,6,8),true,(363779/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(78177/200000)⟩,
    ⟨areaIndex (2,4,8),true,(155211/500000)⟩,
    ⟨areaIndex (1,5,8),true,(329277/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(30953/100000)⟩,
    ⟨areaIndex (1,3,5),true,(334437/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(212397/500000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 13,[384,
    41,
    376],⟨areaIndex (4,7,8),true,(155423/500000)⟩⟩,
    .regular ⟨.polynomial 26,[38,
    16,
    377],⟨areaIndex (5,7,8),true,(363021/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[481,
    14,
    480,
    34,
    472],⟨areaIndex (0,1,3),true,(101037/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[17,
    427,
    458,
    105,
    480],⟨areaIndex (2,4,6),true,(52147/500000)⟩⟩,
    .regular ⟨.polynomial 28,[53,
    403,
    13,
    9,
    462],⟨areaIndex (1,4,8),true,(30931/125000)⟩⟩,
    .regular ⟨.polynomial 14,[24,
    402,
    13,
    414,
    26],⟨areaIndex (2,4,9),true,(124427/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[38,
    397,
    17,
    417,
    416],⟨areaIndex (0,3,7),true,(130363/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[21,
    452,
    20,
    462,
    459],⟨areaIndex (0,2,6),true,(100471/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,2,6),true,(100471/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(130363/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(124427/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(30931/125000)⟩,
    ⟨areaIndex (2,4,6),true,(52147/500000)⟩,
    ⟨areaIndex (0,1,3),true,(101037/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(363021/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(155423/500000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 6,[457,
    9,
    453,
    414,
    382],⟨areaIndex (5,6,8),true,(49661/500000)⟩⟩,
    .regular ⟨.polynomial 46,[21,
    454,
    20,
    464,
    461],⟨areaIndex (0,3,6),true,(24547/250000)⟩⟩,
    .regular ⟨.polynomial 7,[18,
    94,
    28,
    407,
    31],⟨areaIndex (4,7,9),true,(124849/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[19,
    401,
    451,
    408,
    394],⟨areaIndex (0,3,9),true,(171923/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[467,
    19,
    22,
    457,
    464],⟨areaIndex (0,6,7),true,(20549/200000)⟩⟩,
    .regular ⟨.polynomial 32,[449,
    8,
    448,
    439,
    432],⟨areaIndex (1,2,4),true,(40233/200000)⟩⟩,
    .regular ⟨.polynomial 33,[450,
    401,
    440,
    16,
    433],⟨areaIndex (2,4,5),true,(5629/40000)⟩⟩,
    .regular ⟨.polynomial 16,[19,
    417,
    429,
    17,
    449],⟨areaIndex (5,8,9),true,(95819/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (5,8,9),true,(95819/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(5629/40000)⟩,
    ⟨areaIndex (1,2,4),true,(40233/200000)⟩,
    ⟨areaIndex (0,6,7),true,(20549/200000)⟩,
    ⟨areaIndex (0,3,9),true,(171923/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(124849/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(24547/250000)⟩,
    ⟨areaIndex (5,6,8),true,(49661/500000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 34,[22,
    415,
    21,
    114,
    410],⟨areaIndex (1,3,4),true,(229717/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[0,
    404,
    443,
    416,
    439],⟨areaIndex (3,4,5),true,(65723/500000)⟩⟩,
    .regular ⟨.polynomial 18,[444,
    17,
    53,
    405,
    440],⟨areaIndex (4,5,7),true,(34573/250000)⟩⟩,
    .regular ⟨.polynomial 37,[49,
    410,
    430,
    19,
    429],⟨areaIndex (3,5,7),true,(113591/1000000)⟩⟩,
    .support 19 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [33,
    478] ⟨areaIndex (0,2,3),true,(39579/250000)⟩,
    .support 38 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [24,
    419] ⟨areaIndex (2,3,4),true,(91403/500000)⟩,
    .support 39 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [24,
    416] ⟨areaIndex (2,3,5),true,(168007/1000000)⟩,
    .support 8 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [24,
    415] ⟨areaIndex (2,3,6),true,(87433/500000)⟩]
def state49 : List Endpoint := [⟨areaIndex (2,3,6),true,(87433/500000)⟩,
    ⟨areaIndex (2,3,5),true,(168007/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(91403/500000)⟩,
    ⟨areaIndex (0,2,3),true,(39579/250000)⟩,
    ⟨areaIndex (3,5,7),true,(113591/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(34573/250000)⟩,
    ⟨areaIndex (3,4,5),true,(65723/500000)⟩,
    ⟨areaIndex (1,3,4),true,(229717/1000000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[493,
    430,
    473,
    16,
    36,
    2,
    6],⟨areaIndex (3,4,6),true,(168669/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[494,
    431,
    474,
    17,
    35,
    432,
    6],⟨areaIndex (4,6,7),true,(2611/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[495,
    432,
    475,
    18,
    35,
    29,
    413],⟨areaIndex (4,6,8),true,(154913/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[496,
    433,
    476,
    19,
    35,
    21,
    174],⟨areaIndex (4,6,9),true,(153499/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,8),9,3,7,true⟩,[494,
    430,
    468,
    47,
    21,
    439,
    419],⟨areaIndex (3,7,9),true,(48401/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[477,
    20,
    474,
    478,
    26,
    35,
    34],⟨areaIndex (1,3,6),true,(3711/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),9,0,3,true⟩,[459,
    420,
    444,
    66,
    27,
    488],⟨areaIndex (0,3,9),false,(44197/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,8),9,0,6,true⟩,[447,
    407,
    445,
    103,
    507,
    18,
    476],⟨areaIndex (0,6,9),true,(23531/250000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,6,9),true,(23531/250000)⟩,
    ⟨areaIndex (0,3,9),false,(44197/100000)⟩,
    ⟨areaIndex (1,3,6),true,(3711/25000)⟩,
    ⟨areaIndex (3,7,9),true,(48401/500000)⟩,
    ⟨areaIndex (4,6,9),true,(153499/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(154913/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(2611/20000)⟩,
    ⟨areaIndex (3,4,6),true,(168669/1000000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[430,
    416,
    422,
    429,
    29,
    510,
    81],⟨areaIndex (0,1,9),true,(162313/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[431,
    417,
    423,
    430,
    12,
    47,
    46],⟨areaIndex (0,2,9),true,(250713/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[432,
    418,
    424,
    431,
    27,
    44,
    41],⟨areaIndex (0,7,9),true,(119399/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,8,false⟩,[433,
    419,
    425,
    432,
    493,
    44],⟨areaIndex (0,8,9),false,(288331/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[434,
    420,
    426,
    433,
    13,
    21,
    38],⟨areaIndex (2,5,9),true,(50519/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[435,
    421,
    427,
    434,
    13,
    33,
    38],⟨areaIndex (2,6,9),true,(554/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[436,
    422,
    428,
    435,
    434,
    427,
    29],⟨areaIndex (5,6,9),true,(47199/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[437,
    423,
    429,
    436,
    19,
    20,
    37],⟨areaIndex (5,7,9),true,(17421/100000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (5,7,9),true,(17421/100000)⟩,
    ⟨areaIndex (5,6,9),true,(47199/500000)⟩,
    ⟨areaIndex (2,6,9),true,(554/3125)⟩,
    ⟨areaIndex (2,5,9),true,(50519/250000)⟩,
    ⟨areaIndex (0,8,9),false,(288331/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(119399/500000)⟩,
    ⟨areaIndex (0,2,9),true,(250713/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(162313/1000000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 1,[495,
    32,
    36],⟨areaIndex (0,2,4),true,(59553/200000)⟩⟩,
    .regular ⟨.polynomial 9,[481,
    7,
    443],⟨areaIndex (0,2,8),true,(436713/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[497,
    32,
    17],⟨areaIndex (0,3,4),true,(359857/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[483,
    31,
    433],⟨areaIndex (0,3,8),true,(357923/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[499,
    31,
    18],⟨areaIndex (0,4,7),true,(65259/200000)⟩⟩,
    .regular ⟨.polynomial 42,[500,
    490,
    18],⟨areaIndex (0,4,8),true,(340913/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[501,
    14,
    18],⟨areaIndex (0,4,9),true,(340623/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[487,
    12,
    423],⟨areaIndex (0,7,8),true,(212399/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (0,7,8),true,(212399/500000)⟩,
    ⟨areaIndex (0,4,9),true,(340623/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(340913/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(65259/200000)⟩,
    ⟨areaIndex (0,3,8),true,(357923/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(359857/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(436713/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(59553/200000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.polynomial 43,[469,
    18,
    444],⟨areaIndex (1,3,5),true,(8361/25000)⟩⟩,
    .regular ⟨.polynomial 11,[470,
    96,
    40],⟨areaIndex (1,5,8),true,(164639/500000)⟩⟩,
    .regular ⟨.polynomial 12,[471,
    72,
    11],⟨areaIndex (1,5,9),true,(31181/100000)⟩⟩,
    .regular ⟨.polynomial 23,[453,
    45,
    435],⟨areaIndex (2,4,8),true,(310427/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[454,
    15,
    36],⟨areaIndex (2,5,8),true,(78179/200000)⟩⟩,
    .regular ⟨.polynomial 2,[455,
    15,
    73],⟨areaIndex (2,6,8),true,(181891/500000)⟩⟩,
    .regular ⟨.polynomial 25,[444,
    447,
    38],⟨areaIndex (3,5,8),true,(281819/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[439,
    44,
    431],⟨areaIndex (4,7,8),true,(310849/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,7,8),true,(310849/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(281819/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(181891/500000)⟩,
    ⟨areaIndex (2,5,8),true,(78179/200000)⟩,
    ⟨areaIndex (2,4,8),true,(310427/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(31181/100000)⟩,
    ⟨areaIndex (1,5,8),true,(164639/500000)⟩,
    ⟨areaIndex (1,3,5),true,(8361/25000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.polynomial 26,[40,
    16,
    432],⟨areaIndex (5,7,8),true,(363029/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[536,
    14,
    535,
    36,
    527],⟨areaIndex (0,1,3),true,(101039/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[17,
    482,
    513,
    44,
    535],⟨areaIndex (2,4,6),true,(20859/200000)⟩⟩,
    .regular ⟨.polynomial 28,[108,
    458,
    13,
    64,
    517],⟨areaIndex (1,4,8),true,(247449/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[26,
    457,
    13,
    469,
    29],⟨areaIndex (2,4,9),true,(124429/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[40,
    452,
    17,
    472,
    471],⟨areaIndex (0,3,7),true,(32591/250000)⟩⟩,
    .regular ⟨.polynomial 5,[21,
    507,
    20,
    517,
    514],⟨areaIndex (0,2,6),true,(100473/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[512,
    9,
    508,
    469,
    437],⟨areaIndex (5,6,8),true,(99323/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (5,6,8),true,(99323/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(100473/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(32591/250000)⟩,
    ⟨areaIndex (2,4,9),true,(124429/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(247449/1000000)⟩,
    ⟨areaIndex (2,4,6),true,(20859/200000)⟩,
    ⟨areaIndex (0,1,3),true,(101039/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(363029/1000000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.polynomial 7,[17,
    35,
    29,
    461,
    33],⟨areaIndex (4,7,9),true,(31213/250000)⟩⟩,
    .regular ⟨.polynomial 30,[18,
    455,
    505,
    462,
    448],⟨areaIndex (0,3,9),true,(6877/40000)⟩⟩,
    .regular ⟨.polynomial 15,[521,
    18,
    21,
    511,
    518],⟨areaIndex (0,6,7),true,(51373/500000)⟩⟩,
    .regular ⟨.polynomial 33,[503,
    454,
    493,
    14,
    486],⟨areaIndex (2,4,5),true,(17591/125000)⟩⟩,
    .regular ⟨.polynomial 16,[18,
    470,
    482,
    15,
    502],⟨areaIndex (5,8,9),true,(4791/50000)⟩⟩,
    .regular ⟨.polynomial 17,[18,
    459,
    483,
    462,
    448],⟨areaIndex (1,3,9),true,(123531/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[496,
    129,
    10,
    197,
    489],⟨areaIndex (1,4,7),true,(37947/200000)⟩⟩,
    .regular ⟨.polynomial 18,[497,
    15,
    0,
    458,
    493],⟨areaIndex (4,5,7),true,(138293/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (4,5,7),true,(138293/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(37947/200000)⟩,
    ⟨areaIndex (1,3,9),true,(123531/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(4791/50000)⟩,
    ⟨areaIndex (2,4,5),true,(17591/125000)⟩,
    ⟨areaIndex (0,6,7),true,(51373/500000)⟩,
    ⟨areaIndex (0,3,9),true,(6877/40000)⟩,
    ⟨areaIndex (4,7,9),true,(31213/250000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.polynomial 37,[49,
    463,
    483,
    17,
    482],⟨areaIndex (3,5,7),true,(113593/1000000)⟩⟩,
    .support 19 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [31,
    531] ⟨areaIndex (0,2,3),true,(158319/1000000)⟩,
    .support 38 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [22,
    472] ⟨areaIndex (2,3,4),true,(182809/1000000)⟩,
    .support 39 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [22,
    469] ⟨areaIndex (2,3,5),true,(42003/250000)⟩,
    .support 8 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [22,
    468] ⟨areaIndex (2,3,6),true,(174867/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[554,
    501,
    532,
    553,
    11,
    7,
    474],⟨areaIndex (3,6,9),true,(2897/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[547,
    484,
    527,
    15,
    35,
    3,
    60],⟨areaIndex (3,4,6),true,(16867/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[548,
    485,
    528,
    16,
    34,
    486,
    7],⟨areaIndex (4,6,7),true,(130551/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (4,6,7),true,(130551/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(16867/100000)⟩,
    ⟨areaIndex (3,6,9),true,(2897/25000)⟩,
    ⟨areaIndex (2,3,6),true,(174867/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(42003/250000)⟩,
    ⟨areaIndex (2,3,4),true,(182809/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(158319/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(113593/1000000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[549,
    486,
    529,
    17,
    34,
    28,
    467],⟨areaIndex (4,6,8),true,(77457/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[550,
    487,
    530,
    18,
    34,
    20,
    228],⟨areaIndex (4,6,9),true,(153501/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[530,
    18,
    527,
    531,
    24,
    33,
    87],⟨areaIndex (1,3,6),true,(74221/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,9,false⟩,[531,
    19,
    528,
    532,
    50,
    32,
    497],⟨areaIndex (1,6,9),true,(124413/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[482,
    468,
    474,
    481,
    10,
    43,
    42],⟨areaIndex (0,2,9),true,(250717/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[483,
    469,
    475,
    482,
    23,
    40,
    37],⟨areaIndex (0,7,9),true,(597/2500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[484,
    470,
    476,
    483,
    10,
    18,
    33],⟨areaIndex (2,5,9),true,(202081/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[485,
    471,
    477,
    484,
    10,
    28,
    33],⟨areaIndex (2,6,9),true,(88641/500000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,6,9),true,(88641/500000)⟩,
    ⟨areaIndex (2,5,9),true,(202081/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(597/2500)⟩,
    ⟨areaIndex (0,2,9),true,(250717/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(124413/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(74221/500000)⟩,
    ⟨areaIndex (4,6,9),true,(153501/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(77457/500000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[486,
    472,
    478,
    485,
    15,
    16,
    31],⟨areaIndex (5,7,9),true,(174213/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[544,
    26,
    30],⟨areaIndex (0,2,4),true,(37221/125000)⟩⟩,
    .regular ⟨.polynomial 9,[530,
    5,
    492],⟨areaIndex (0,2,8),true,(436717/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[546,
    81,
    12],⟨areaIndex (0,3,4),true,(179929/500000)⟩⟩,
    .regular ⟨.polynomial 41,[532,
    26,
    482],⟨areaIndex (0,3,8),true,(14317/40000)⟩⟩,
    .regular ⟨.polynomial 10,[548,
    26,
    13],⟨areaIndex (0,4,7),true,(326297/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[549,
    539,
    13],⟨areaIndex (0,4,8),true,(170457/500000)⟩⟩,
    .regular ⟨.polynomial 20,[550,
    63,
    13],⟨areaIndex (0,4,9),true,(109/320)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (0,4,9),true,(109/320)⟩,
    ⟨areaIndex (0,4,8),true,(170457/500000)⟩,
    ⟨areaIndex (0,4,7),true,(326297/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(14317/40000)⟩,
    ⟨areaIndex (0,3,4),true,(179929/500000)⟩,
    ⟨areaIndex (0,2,8),true,(436717/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(37221/125000)⟩,
    ⟨areaIndex (5,7,9),true,(174213/1000000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 48,[545,
    29,
    478],⟨areaIndex (0,5,7),true,(144373/500000)⟩⟩,
    .regular ⟨.polynomial 21,[537,
    11,
    473],⟨areaIndex (0,7,8),true,(531/1250)⟩⟩,
    .regular ⟨.polynomial 43,[519,
    15,
    494],⟨areaIndex (1,3,5),true,(167221/500000)⟩⟩,
    .regular ⟨.polynomial 22,[513,
    29,
    489],⟨areaIndex (1,3,8),true,(309531/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[521,
    147,
    36],⟨areaIndex (1,5,8),true,(329279/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[522,
    17,
    62],⟨areaIndex (1,5,9),true,(311811/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[504,
    41,
    486],⟨areaIndex (2,4,8),true,(310429/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[505,
    16,
    34],⟨areaIndex (2,5,8),true,(390901/1000000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (2,5,8),true,(390901/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(310429/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(311811/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(329279/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(309531/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(167221/500000)⟩,
    ⟨areaIndex (0,7,8),true,(531/1250)⟩,
    ⟨areaIndex (0,5,7),true,(144373/500000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.polynomial 25,[494,
    497,
    35],⟨areaIndex (3,5,8),true,(14091/50000)⟩⟩,
    .regular ⟨.polynomial 3,[495,
    27,
    125],⟨areaIndex (3,6,8),true,(151191/500000)⟩⟩,
    .regular ⟨.polynomial 13,[490,
    41,
    482],⟨areaIndex (4,7,8),true,(77713/250000)⟩⟩,
    .regular ⟨.polynomial 26,[38,
    18,
    483],⟨areaIndex (5,7,8),true,(363033/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[587,
    16,
    586,
    34,
    578],⟨areaIndex (0,1,3),true,(1263/12500)⟩⟩,
    .regular ⟨.polynomial 4,[158,
    3,
    554,
    9,
    567],⟨areaIndex (1,6,8),true,(136957/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[25,
    507,
    14,
    519,
    79],⟨areaIndex (2,4,9),true,(124431/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[37,
    502,
    18,
    522,
    521],⟨areaIndex (0,3,7),true,(26073/200000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (0,3,7),true,(26073/200000)⟩,
    ⟨areaIndex (2,4,9),true,(124431/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(136957/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(1263/12500)⟩,
    ⟨areaIndex (5,7,8),true,(363033/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(77713/250000)⟩,
    ⟨areaIndex (3,6,8),true,(151191/500000)⟩,
    ⟨areaIndex (3,5,8),true,(14091/50000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 5,[22,
    557,
    21,
    567,
    564],⟨areaIndex (0,2,6),true,(50237/500000)⟩⟩,
    .regular ⟨.polynomial 46,[21,
    558,
    20,
    568,
    565],⟨areaIndex (0,3,6),true,(98189/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[18,
    504,
    554,
    511,
    497],⟨areaIndex (0,3,9),true,(85963/500000)⟩⟩,
    .regular ⟨.polynomial 31,[554,
    506,
    15,
    526,
    525],⟨areaIndex (1,3,7),true,(14957/125000)⟩⟩,
    .regular ⟨.polynomial 33,[552,
    503,
    542,
    12,
    535],⟨areaIndex (2,4,5),true,(14073/100000)⟩⟩,
    .regular ⟨.polynomial 16,[16,
    519,
    531,
    13,
    551],⟨areaIndex (5,8,9),true,(95821/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[544,
    11,
    47,
    505,
    540],⟨areaIndex (4,5,7),true,(69147/500000)⟩⟩,
    .regular ⟨.polynomial 37,[43,
    510,
    530,
    14,
    529],⟨areaIndex (3,5,7),true,(56797/500000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (3,5,7),true,(56797/500000)⟩,
    ⟨areaIndex (4,5,7),true,(69147/500000)⟩,
    ⟨areaIndex (5,8,9),true,(95821/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(14073/100000)⟩,
    ⟨areaIndex (1,3,7),true,(14957/125000)⟩,
    ⟨areaIndex (0,3,9),true,(85963/500000)⟩,
    ⟨areaIndex (0,3,6),true,(98189/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(50237/500000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.support 19 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [29,
    578] ⟨areaIndex (0,2,3),true,(1979/12500)⟩,
    .support 39 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [17,
    515] ⟨areaIndex (2,3,5),true,(84007/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,8,true⟩,[591,
    528,
    571,
    9,
    27,
    19,
    509],⟨areaIndex (4,6,8),true,(30983/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[592,
    529,
    572,
    10,
    27,
    12,
    270],⟨areaIndex (4,6,9),true,(153503/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,9,4),6,2,4,true⟩,[574,
    0,
    92,
    579,
    594,
    13],⟨areaIndex (2,4,6),false,(499423/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[573,
    61,
    570,
    574,
    16,
    26,
    25],⟨areaIndex (1,3,6),true,(148443/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[524,
    510,
    516,
    523,
    5,
    36,
    35],⟨areaIndex (0,2,9),true,(250719/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[525,
    511,
    517,
    524,
    15,
    33,
    29],⟨areaIndex (0,7,9),true,(238801/1000000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,7,9),true,(238801/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(250719/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(148443/1000000)⟩,
    ⟨areaIndex (2,4,6),false,(499423/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(153503/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(30983/200000)⟩,
    ⟨areaIndex (2,3,5),true,(84007/500000)⟩,
    ⟨areaIndex (0,2,3),true,(1979/12500)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[526,
    512,
    518,
    525,
    6,
    11,
    24],⟨areaIndex (2,5,9),true,(50521/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[527,
    513,
    519,
    526,
    9,
    10,
    21],⟨areaIndex (5,7,9),true,(34843/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,5),9,1,7,false⟩,[524,
    12,
    520,
    523,
    14,
    257,
    189],⟨areaIndex (1,7,9),true,(97993/500000)⟩⟩,
    .regular ⟨.polynomial 1,[586,
    18,
    72],⟨areaIndex (0,2,4),true,(297769/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[572,
    5,
    534],⟨areaIndex (0,2,8),true,(436719/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[588,
    19,
    54],⟨areaIndex (0,3,4),true,(359859/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[574,
    19,
    524],⟨areaIndex (0,3,8),true,(178963/500000)⟩⟩,
    .regular ⟨.polynomial 42,[590,
    580,
    12],⟨areaIndex (0,4,8),true,(68183/200000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (0,4,8),true,(68183/200000)⟩,
    ⟨areaIndex (0,3,8),true,(178963/500000)⟩,
    ⟨areaIndex (0,3,4),true,(359859/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(436719/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(297769/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(97993/500000)⟩,
    ⟨areaIndex (5,7,9),true,(34843/200000)⟩,
    ⟨areaIndex (2,5,9),true,(50521/250000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.polynomial 20,[591,
    104,
    12],⟨areaIndex (0,4,9),true,(340627/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[577,
    9,
    513],⟨areaIndex (0,7,8),true,(424801/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[559,
    12,
    534],⟨areaIndex (1,3,5),true,(334443/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[560,
    29,
    75],⟨areaIndex (1,5,8),true,(1029/3125)⟩⟩,
    .regular ⟨.polynomial 44,[554,
    9,
    516],⟨areaIndex (1,7,8),true,(190993/500000)⟩⟩,
    .regular ⟨.polynomial 23,[543,
    30,
    525],⟨areaIndex (2,4,8),true,(310431/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[544,
    13,
    24],⟨areaIndex (2,5,8),true,(78181/200000)⟩⟩,
    .regular ⟨.polynomial 25,[533,
    536,
    25],⟨areaIndex (3,5,8),true,(281821/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (3,5,8),true,(281821/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(78181/200000)⟩,
    ⟨areaIndex (2,4,8),true,(310431/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(190993/500000)⟩,
    ⟨areaIndex (1,5,8),true,(1029/3125)⟩,
    ⟨areaIndex (1,3,5),true,(334443/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(424801/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(340627/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.polynomial 26,[26,
    14,
    520],⟨areaIndex (5,7,8),true,(90759/250000)⟩⟩,
    .regular ⟨.polynomial 29,[24,
    536,
    10,
    556,
    555],⟨areaIndex (0,3,7),true,(65183/500000)⟩⟩,
    .regular ⟨.polynomial 7,[9,
    117,
    18,
    543,
    115],⟨areaIndex (4,7,9),true,(62427/500000)⟩⟩,
    .regular ⟨.polynomial 30,[10,
    537,
    587,
    544,
    530],⟨areaIndex (0,3,9),true,(171927/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[584,
    535,
    574,
    5,
    567],⟨areaIndex (2,4,5),true,(140731/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[9,
    551,
    563,
    6,
    583],⟨areaIndex (5,8,9),true,(47911/500000)⟩⟩,
    .regular ⟨.polynomial 37,[28,
    541,
    561,
    6,
    560],⟨areaIndex (3,5,7),true,(22719/200000)⟩⟩,
    .support 19 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [18,
    609] ⟨areaIndex (0,2,3),true,(158321/1000000)⟩]
def state65 : List Endpoint := [⟨areaIndex (0,2,3),true,(158321/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(22719/200000)⟩,
    ⟨areaIndex (5,8,9),true,(47911/500000)⟩,
    ⟨areaIndex (2,4,5),true,(140731/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(171927/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(62427/500000)⟩,
    ⟨areaIndex (0,3,7),true,(65183/500000)⟩,
    ⟨areaIndex (5,7,8),true,(90759/250000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.support 38 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [10,
    550] ⟨areaIndex (2,3,4),true,(182811/1000000)⟩,
    .support 39 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [10,
    547] ⟨areaIndex (2,3,5),true,(10501/62500)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[623,
    560,
    603,
    41,
    20,
    1,
    136],⟨areaIndex (3,4,6),true,(168671/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,8,9,true⟩,[580,
    544,
    576,
    579,
    569,
    539,
    5],⟨areaIndex (6,8,9),true,(93503/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[554,
    540,
    546,
    553,
    4,
    24,
    23],⟨areaIndex (0,2,9),true,(1567/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[555,
    541,
    547,
    554,
    11,
    63,
    19],⟨areaIndex (0,7,9),true,(119401/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[556,
    542,
    548,
    555,
    4,
    9,
    15],⟨areaIndex (2,5,9),true,(101043/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[557,
    543,
    549,
    556,
    8,
    40,
    14],⟨areaIndex (5,7,9),true,(21777/125000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (5,7,9),true,(21777/125000)⟩,
    ⟨areaIndex (2,5,9),true,(101043/500000)⟩,
    ⟨areaIndex (0,7,9),true,(119401/500000)⟩,
    ⟨areaIndex (0,2,9),true,(1567/6250)⟩,
    ⟨areaIndex (6,8,9),true,(93503/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(168671/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(10501/62500)⟩,
    ⟨areaIndex (2,3,4),true,(182811/1000000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 9,[600,
    3,
    562],⟨areaIndex (0,2,8),true,(5459/12500)⟩⟩,
    .regular ⟨.polynomial 40,[616,
    47,
    6],⟨areaIndex (0,3,4),true,(17993/50000)⟩⟩,
    .regular ⟨.polynomial 41,[602,
    14,
    552],⟨areaIndex (0,3,8),true,(357927/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[603,
    5,
    539],⟨areaIndex (0,7,8),true,(212401/500000)⟩⟩,
    .regular ⟨.polynomial 24,[566,
    5,
    14],⟨areaIndex (2,5,8),true,(97727/250000)⟩⟩,
    .regular ⟨.polynomial 2,[567,
    77,
    9],⟨areaIndex (2,6,8),true,(72757/200000)⟩⟩,
    .regular ⟨.polynomial 25,[556,
    559,
    16],⟨areaIndex (3,5,8),true,(140911/500000)⟩⟩,
    .regular ⟨.polynomial 13,[551,
    20,
    543],⟨areaIndex (4,7,8),true,(155427/500000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (4,7,8),true,(155427/500000)⟩,
    ⟨areaIndex (3,5,8),true,(140911/500000)⟩,
    ⟨areaIndex (2,6,8),true,(72757/200000)⟩,
    ⟨areaIndex (2,5,8),true,(97727/250000)⟩,
    ⟨areaIndex (0,7,8),true,(212401/500000)⟩,
    ⟨areaIndex (0,3,8),true,(357927/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(17993/50000)⟩,
    ⟨areaIndex (0,2,8),true,(5459/12500)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.polynomial 26,[18,
    8,
    544],⟨areaIndex (5,7,8),true,(181519/500000)⟩⟩,
    .regular ⟨.polynomial 27,[648,
    7,
    647,
    17,
    639],⟨areaIndex (0,1,3),true,(101041/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[13,
    567,
    33,
    579,
    139],⟨areaIndex (2,4,9),true,(7777/62500)⟩⟩,
    .regular ⟨.polynomial 33,[607,
    558,
    597,
    6,
    590],⟨areaIndex (2,4,5),true,(35183/250000)⟩⟩,
    .regular ⟨.polynomial 18,[598,
    4,
    101,
    559,
    594],⟨areaIndex (4,5,7),true,(27659/200000)⟩⟩,
    .regular ⟨.polynomial 37,[19,
    564,
    584,
    6,
    583],⟨areaIndex (3,5,7),true,(28399/250000)⟩⟩,
    .support 39 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [9,
    568] ⟨areaIndex (2,3,5),true,(168017/1000000)⟩,
    .support 8 ⟨areaIndex (2,6,8),areaIndex (3,6,8),areaIndex (2,3,6),(1023/1000)⟩ [9,
    567] ⟨areaIndex (2,3,6),true,(174869/1000000)⟩]
def state68 : List Endpoint := [⟨areaIndex (2,3,6),true,(174869/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(168017/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(28399/250000)⟩,
    ⟨areaIndex (4,5,7),true,(27659/200000)⟩,
    ⟨areaIndex (2,4,5),true,(35183/250000)⟩,
    ⟨areaIndex (2,4,9),true,(7777/62500)⟩,
    ⟨areaIndex (0,1,3),true,(101041/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(181519/500000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[645,
    582,
    625,
    63,
    39,
    5,
    323],⟨areaIndex (4,6,9),true,(4797/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),6,1,3,false⟩,[625,
    113,
    622,
    626,
    7,
    38,
    77],⟨areaIndex (1,3,6),true,(37111/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,1,false⟩,[576,
    562,
    568,
    575,
    8,
    656,
    227],⟨areaIndex (0,1,9),true,(32463/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,2,false⟩,[577,
    563,
    569,
    576,
    27,
    47,
    18],⟨areaIndex (0,2,9),true,(250721/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[578,
    564,
    570,
    577,
    5,
    8,
    15],⟨areaIndex (2,5,9),true,(25261/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[579,
    565,
    571,
    578,
    5,
    122,
    15],⟨areaIndex (2,6,9),true,(177283/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[580,
    566,
    572,
    579,
    8,
    9,
    13],⟨areaIndex (5,7,9),true,(174217/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[623,
    3,
    585],⟨areaIndex (0,2,8),true,(436721/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (0,2,8),true,(436721/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(174217/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(177283/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(25261/125000)⟩,
    ⟨areaIndex (0,2,9),true,(250721/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(32463/200000)⟩,
    ⟨areaIndex (1,3,6),true,(37111/250000)⟩,
    ⟨areaIndex (4,6,9),true,(4797/31250)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.polynomial 20,[639,
    152,
    7],⟨areaIndex (0,4,9),true,(85157/250000)⟩⟩,
    .regular ⟨.polynomial 43,[606,
    7,
    581],⟨areaIndex (1,3,5),true,(83611/250000)⟩⟩,
    .regular ⟨.polynomial 24,[588,
    5,
    36],⟨areaIndex (2,5,8),true,(39091/100000)⟩⟩,
    .regular ⟨.polynomial 2,[589,
    5,
    31],⟨areaIndex (2,6,8),true,(181893/500000)⟩⟩,
    .regular ⟨.polynomial 26,[38,
    5,
    564],⟨areaIndex (5,7,8),true,(363039/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[10,
    573,
    4,
    603,
    153],⟨areaIndex (1,4,9),true,(81111/500000)⟩⟩,
    .regular ⟨.polynomial 6,[639,
    2,
    635,
    596,
    564],⟨areaIndex (5,6,8),true,(24831/250000)⟩⟩,
    .support 39 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [4,
    585] ⟨areaIndex (2,3,5),true,(84009/500000)⟩]
def state70 : List Endpoint := [⟨areaIndex (2,3,5),true,(84009/500000)⟩,
    ⟨areaIndex (5,6,8),true,(24831/250000)⟩,
    ⟨areaIndex (1,4,9),true,(81111/500000)⟩,
    ⟨areaIndex (5,7,8),true,(363039/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(181893/500000)⟩,
    ⟨areaIndex (2,5,8),true,(39091/100000)⟩,
    ⟨areaIndex (1,3,5),true,(83611/250000)⟩,
    ⟨areaIndex (0,4,9),true,(85157/250000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[590,
    576,
    582,
    589,
    18,
    19,
    3],⟨areaIndex (5,7,9),true,(87109/500000)⟩⟩,
    .regular ⟨.polynomial 11,[614,
    83,
    2],⟨areaIndex (1,5,8),true,(329281/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[0,
    596,
    608,
    7,
    628],⟨areaIndex (5,8,9),true,(95823/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[597,
    14,
    0],⟨areaIndex (2,5,8),true,(390911/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[586,
    589,
    1],⟨areaIndex (3,5,8),true,(281823/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[2,
    4,
    573],⟨areaIndex (5,7,8),true,(363041/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[6,
    589,
    609,
    1,
    608],⟨areaIndex (3,5,7),true,(113597/1000000)⟩⟩,
    .support 39 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [3,
    593] ⟨areaIndex (2,3,5),true,(168019/1000000)⟩]
def state71 : List Endpoint := [⟨areaIndex (2,3,5),true,(168019/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(113597/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(363041/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(281823/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(390911/1000000)⟩,
    ⟨areaIndex (5,8,9),true,(95823/1000000)⟩,
    ⟨areaIndex (1,5,8),true,(329281/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(87109/500000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[598,
    584,
    590,
    597,
    0,
    28,
    4],⟨areaIndex (2,5,9),true,(202089/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[599,
    585,
    591,
    598,
    2,
    28,
    3],⟨areaIndex (5,7,9),true,(174219/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[604,
    1,
    7],⟨areaIndex (2,5,8),true,(6108/15625)⟩⟩,
    .regular ⟨.polynomial 33,[639,
    590,
    629,
    0,
    622],⟨areaIndex (2,4,5),true,(140733/1000000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (2,4,5),true,(140733/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(6108/15625)⟩,
    ⟨areaIndex (5,7,9),true,(174219/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(202089/1000000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def bounds : List Endpoint := state72

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage78Coordinates.final_holds S ht hg
  have hs := Context27.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed103 S ht hg hbox hs,
      seed102 S ht hg hbox hs,
      seed101 S ht hg hbox hs,
      seed100 S ht hg hbox hs,
      seed99 S ht hg hbox hs,
      seed98 S ht hg hbox hs,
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
      clause44_holds S hs,
      clause45_holds S hs,
      clause46_holds S hs,
      clause47_holds S hs,
      clause48_holds S hs,
      clause49_holds S hs,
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
  exact h73

theorem bound59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,5,9),false,(182181/250000)⟩ : Endpoint).Holds (areaVars W) :=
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

theorem bound97 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,9),false,(434517/1000000)⟩ : Endpoint).Holds (areaVars W) :=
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

theorem bound587 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (4,5,9),true,(63283/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound618 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,5,7),true,(13443/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound726 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,1,8),true,(200173/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound760 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (3,6,7),false,(104153/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound819 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,2,4),true,(40233/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound823 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (3,4,5),true,(65723/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound838 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (3,7,9),true,(48401/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound844 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,3,9),false,(44197/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound846 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,6,9),true,(23531/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound896 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,9),true,(123531/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound935 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,4,7),true,(326297/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound938 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,5,7),true,(144373/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound942 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,8),true,(309531/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound944 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,5,9),true,(311811/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound959 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,2,6),true,(50237/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound964 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,7),true,(14957/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound976 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (4,6,8),true,(30983/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound978 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,4,6),false,(499423/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound988 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,2,4),true,(297769/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound994 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,4,8),true,(68183/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound999 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,7,8),true,(190993/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1009 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,3,9),true,(171927/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1014 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,2,3),true,(158321/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1017 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (3,4,6),true,(168671/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1020 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (6,8,9),true,(93503/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1026 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,3,4),true,(17993/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1027 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,3,8),true,(357927/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1028 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,7,8),true,(212401/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1040 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (4,5,7),true,(27659/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1043 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,3,6),true,(174869/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1044 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (4,6,9),true,(4797/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1046 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,1,9),true,(32463/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1051 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,2,8),true,(436721/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1052 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (0,4,9),true,(85157/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1053 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,3,5),true,(83611/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1056 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,6,8),true,(181893/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1058 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (1,4,9),true,(81111/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1077 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,3,5),true,(168019/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1078 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,5,9),true,(202089/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1079 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (5,7,9),true,(174219/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1080 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,5,8),true,(6108/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1082 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) :
    (⟨areaIndex (2,4,5),true,(140733/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage78Areas
