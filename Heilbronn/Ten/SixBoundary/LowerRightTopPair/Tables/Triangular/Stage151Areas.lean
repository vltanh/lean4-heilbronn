module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage150Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage151Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 151 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage151Areas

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

theorem previous150 (hg : AllHold (SFact.Holds W) Context54.given) :
    AllHold (SFact.Holds W) Context54.given := by
  have hn : Context54.given.all (Context54.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(588796743/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (588796743/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(697839001/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (697839001/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(62789/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound954 S ht (previous150 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(99052173473/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (99052173473/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(24023/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound982 S ht (previous150 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(724469124403/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (724469124403/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(114943/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound447 S ht (previous150 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(105639/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound24 S ht (previous150 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(922862613541/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (922862613541/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(103373/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound969 S ht (previous150 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(163597/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound719 S ht (previous150 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(172921212931/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (172921212931/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(174787/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound1005 S ht (previous150 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(410603/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound1008 S ht (previous150 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(436019/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (436019/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(142701/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound761 S ht (previous150 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(3191515201/4000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (3191515201/4000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(7479/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound970 S ht (previous150 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(7057/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound971 S ht (previous150 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(406179/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound983 S ht (previous150 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(37633/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound847 S ht (previous150 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(868867/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (868867/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(17483/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound833 S ht (previous150 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(84723/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound868 S ht (previous150 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),false,(526153/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound897 S ht (previous150 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(38223/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound862 S ht (previous150 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,7,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(436019/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (436019/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(362234699823/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (362234699823/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(128771/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound395 S ht (previous150 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(38313/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound961 S ht (previous150 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(368191/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound962 S ht (previous150 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(85288232957/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (85288232957/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(321877/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound873 S ht (previous150 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(178593/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (178593/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(38549/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound875 S ht (previous150 hg)

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(122983/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound926 S ht (previous150 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(206017/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound736 S ht (previous150 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,7),true,(98411/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound289 S ht (previous150 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(106583/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound953 S ht (previous150 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(132701/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound164 S ht (previous150 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(12719929239/25000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (12719929239/25000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(164599/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound935 S ht (previous150 hg)

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(207281/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound1004 S ht (previous150 hg)

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(71223/125000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (71223/125000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(182191/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound951 S ht (previous150 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(142913/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound692 S ht (previous150 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93043/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound996 S ht (previous150 hg)

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93111/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound991 S ht (previous150 hg)

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93011/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound206 S ht (previous150 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(4463/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound993 S ht (previous150 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(293821/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound924 S ht (previous150 hg)

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(388231/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound990 S ht (previous150 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(77869941267/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (77869941267/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(68377/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound933 S ht (previous150 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(336647/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound1001 S ht (previous150 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(109249/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound1002 S ht (previous150 hg)

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),false,(436019/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,7,8) true false [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10])] (436019/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),false,(467799/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound948 S ht (previous150 hg)

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hbox : Box.Holds Stage151Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(167163/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage150Areas.bound930 S ht (previous150 hg)

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(167163/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),false,(467799/1000000)⟩,
    ⟨areaIndex (5,7,8),false,(436019/500000)⟩,
    ⟨areaIndex (5,7,8),true,(109249/250000)⟩,
    ⟨areaIndex (5,6,8),true,(336647/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(68377/500000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(77869941267/100000000000)⟩,
    ⟨areaIndex (4,7,8),true,(388231/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(293821/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(4463/31250)⟩,
    ⟨areaIndex (4,5,9),true,(93011/1000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93111/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(93043/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(142913/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(182191/1000000)⟩,
    ⟨areaIndex (3,5,8),false,(71223/125000)⟩,
    ⟨areaIndex (3,5,8),true,(279/1000)⟩,
    ⟨areaIndex (3,5,7),true,(207281/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(164599/1000000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(12719929239/25000000000)⟩,
    ⟨areaIndex (2,7,8),true,(132701/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(106583/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(98411/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(206017/500000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(122983/1000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,8),true,(38549/100000)⟩,
    ⟨areaIndex (1,4,7),false,(178593/200000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),true,(321877/1000000)⟩,
    ⟨areaIndex (1,3,8),false,(85288232957/125000000000)⟩,
    ⟨areaIndex (1,3,8),true,(368191/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(38313/100000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(128771/1000000)⟩,
    ⟨areaIndex (1,2,5),false,(362234699823/500000000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),false,(436019/500000)⟩,
    ⟨areaIndex (0,7,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,6,9),true,(38223/250000)⟩,
    ⟨areaIndex (0,6,8),false,(526153/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(84723/250000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(17483/125000)⟩,
    ⟨areaIndex (0,5,8),false,(868867/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(37633/250000)⟩,
    ⟨areaIndex (0,5,7),true,(406179/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(7057/40000)⟩,
    ⟨areaIndex (0,4,9),true,(7479/62500)⟩,
    ⟨areaIndex (0,4,8),false,(3191515201/4000000000)⟩,
    ⟨areaIndex (0,4,8),true,(142701/1000000)⟩,
    ⟨areaIndex (0,4,7),false,(436019/500000)⟩,
    ⟨areaIndex (0,4,7),true,(410603/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174787/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,8),false,(172921212931/250000000000)⟩,
    ⟨areaIndex (0,3,7),true,(163597/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(103373/500000)⟩,
    ⟨areaIndex (0,2,8),false,(922862613541/1000000000000)⟩,
    ⟨areaIndex (0,2,8),true,(13857/20000)⟩,
    ⟨areaIndex (0,2,7),true,(105639/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(114943/1000000)⟩,
    ⟨areaIndex (0,2,5),false,(724469124403/1000000000000)⟩,
    ⟨areaIndex (0,2,5),true,(24023/62500)⟩,
    ⟨areaIndex (0,2,4),false,(99052173473/125000000000)⟩,
    ⟨areaIndex (0,2,3),true,(62789/200000)⟩,
    ⟨areaIndex (0,1,8),false,(697839001/1000000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(588796743/1000000000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .plucker ⟨2,0,3,5,8⟩
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨2,0,5,6,8⟩
def clause1 : Clause := [(relation1.index facts true).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨8,0,2,6,9⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def terms3 : SignedPoly := [((1),[(1,3,9),
    (0,1,3)]),
    ((-1023/1000),[(1,3,9)]),
    ((1023/1000),[(0,3,9)])]
def clause3 : Clause := [(terms3.index facts).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 := by
  apply UpperPairSidePair.signed_clause hs terms3 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms3,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation4 : Relation := .affine (0,3,6,7)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (0,6,8,9)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .affine (1,5,8,9)
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .affine (2,5,8,9)
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .affine (5,6,8,9)
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def relation9 : Relation := .affine (5,7,8,9)
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .fan (0,7,8) 6
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨9,0,4,5,7⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨0,4,6,7,8⟩
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨6,0,5,7,8⟩
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨6,1,2,4,8⟩
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .plucker ⟨6,1,2,5,8⟩
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .plucker ⟨9,1,3,4,5⟩
def clause17 : Clause := [(relation17.index facts false).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel)

def relation18 : Relation := .plucker ⟨7,2,4,6,8⟩
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .plucker ⟨6,2,5,7,8⟩
def clause19 : Clause := [(relation19.index facts false).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel)

def relation20 : Relation := .plucker ⟨6,3,5,7,8⟩
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def terms21 : SignedPoly := [((1),[(4,6,8),
    (0,6,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((-1023/1000),[(0,4,8)])]
def clause21 : Clause := [(terms21.index facts).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 6) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation22 : Relation := .affine (0,4,6,7)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,5,6,7)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (1,3,5,6)
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .affine (1,3,6,9)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (4,6,8,9)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .affine (4,7,8,9)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .plucker ⟨0,2,6,7,8⟩
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .plucker ⟨7,0,3,5,8⟩
def clause29 : Clause := [(relation29.index facts false).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel)

def relation30 : Relation := .plucker ⟨6,2,3,7,9⟩
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .affine (0,2,5,6)
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .affine (0,3,8,9)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .affine (1,2,6,9)
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .plucker ⟨8,0,2,3,7⟩
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .plucker ⟨0,2,4,5,8⟩
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .plucker ⟨0,3,5,7,8⟩
def clause36 : Clause := [(relation36.index facts true).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel)

def relation37 : Relation := .plucker ⟨4,0,5,7,8⟩
def clause37 : Clause := [(relation37.index facts true).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel)

def relation38 : Relation := .plucker ⟨8,0,6,7,9⟩
def clause38 : Clause := [(relation38.index facts false).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel)

def terms39 : SignedPoly := [((1),[(1,2,9),
    (1,3,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,3)])]
def clause39 : Clause := [(terms39.index facts).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation40 : Relation := .affine (0,2,3,6)
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

def relation41 : Relation := .affine (0,7,8,9)
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .affine (1,3,6,8)
def clause42 : Clause := [(relation42.index facts false).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel)

def relation43 : Relation := .affine (1,6,7,9)
def clause43 : Clause := [(relation43.index facts true).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel)

def relation44 : Relation := .plucker ⟨9,0,1,7,8⟩
def clause44 : Clause := [(relation44.index facts true).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel)

def relation45 : Relation := .plucker ⟨7,2,5,6,8⟩
def clause45 : Clause := [(relation45.index facts true).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel)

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
    clause45]

def steps0 : List Step := [.regular ⟨.polynomial 0,[81,
    30,
    79,
    34,
    74],⟨areaIndex (2,3,5),true,(19139/100000)⟩⟩,
    .regular ⟨.polynomial 1,[78,
    31,
    76,
    32,
    79],⟨areaIndex (2,6,8),true,(154313/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[77,
    3,
    53,
    0,
    57],⟨areaIndex (2,8,9),true,(7487/50000)⟩⟩,
    .support 3 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [46,
    87] ⟨areaIndex (0,3,9),true,(136617/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[82,
    35,
    66,
    81,
    75,
    39,
    27],⟨areaIndex (3,6,7),true,(28239/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[83,
    36,
    67,
    82,
    58,
    32,
    10],⟨areaIndex (6,7,8),true,(126443/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),9,1,3,true⟩,[76,
    23,
    57,
    2,
    90,
    50],⟨areaIndex (1,3,9),false,(115599/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,5,8,false⟩,[73,
    19,
    64,
    75,
    66,
    21,
    11],⟨areaIndex (5,6,8),false,(768601/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (5,6,8),false,(768601/1000000)⟩,
    ⟨areaIndex (1,3,9),false,(115599/200000)⟩,
    ⟨areaIndex (6,7,8),true,(126443/500000)⟩,
    ⟨areaIndex (3,6,7),true,(28239/200000)⟩,
    ⟨areaIndex (0,3,9),true,(136617/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(7487/50000)⟩,
    ⟨areaIndex (2,6,8),true,(154313/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(19139/100000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,0,3,true⟩,[63,
    9,
    59,
    62,
    80,
    78],⟨areaIndex (0,3,9),false,(43073/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[64,
    10,
    60,
    63,
    82,
    33,
    30],⟨areaIndex (3,5,9),false,(75681/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[62,
    4,
    66,
    67,
    62],⟨areaIndex (0,6,8),false,(65769/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[63,
    5,
    67,
    68,
    85,
    38],⟨areaIndex (2,6,8),false,(414229/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[38,
    20,
    29,
    37,
    84,
    80,
    68],⟨areaIndex (0,6,9),true,(76447/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[39,
    21,
    30,
    38,
    84,
    80,
    66],⟨areaIndex (0,7,9),true,(16371/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[40,
    22,
    31,
    39,
    61,
    56,
    54],⟨areaIndex (1,5,9),true,(199493/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[41,
    23,
    32,
    40,
    14,
    48,
    45],⟨areaIndex (2,5,9),true,(84649/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,5,9),true,(84649/500000)⟩,
    ⟨areaIndex (1,5,9),true,(199493/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(16371/40000)⟩,
    ⟨areaIndex (0,6,9),true,(76447/500000)⟩,
    ⟨areaIndex (2,6,8),false,(414229/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(65769/125000)⟩,
    ⟨areaIndex (3,5,9),false,(75681/250000)⟩,
    ⟨areaIndex (0,3,9),false,(43073/100000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[42,
    24,
    33,
    41,
    40,
    32,
    22],⟨areaIndex (5,6,9),true,(150649/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[43,
    25,
    34,
    42,
    40,
    32,
    22],⟨areaIndex (5,7,9),true,(44209/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[44,
    26,
    35,
    43,
    13,
    30,
    12],⟨areaIndex (6,7,9),true,(80953/500000)⟩⟩,
    .regular ⟨.polynomial 4,[91,
    76,
    14],⟨areaIndex (0,3,7),true,(65439/200000)⟩⟩,
    .regular ⟨.polynomial 5,[71,
    7,
    21],⟨areaIndex (0,6,8),true,(169447/500000)⟩⟩,
    .regular ⟨.polynomial 6,[57,
    6,
    23],⟨areaIndex (1,5,8),true,(385493/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[19,
    6,
    24],⟨areaIndex (2,5,8),true,(206019/500000)⟩⟩,
    .regular ⟨.polynomial 8,[25,
    6,
    24],⟨areaIndex (5,6,8),true,(336649/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (5,6,8),true,(336649/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(206019/500000)⟩,
    ⟨areaIndex (1,5,8),true,(385493/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(169447/500000)⟩,
    ⟨areaIndex (0,3,7),true,(65439/200000)⟩,
    ⟨areaIndex (6,7,9),true,(80953/500000)⟩,
    ⟨areaIndex (5,7,9),true,(44209/250000)⟩,
    ⟨areaIndex (5,6,9),true,(150649/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 9,[26,
    6,
    24],⟨areaIndex (5,7,8),true,(436999/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[77,
    82,
    4],⟨areaIndex (6,7,8),false,(27509/62500)⟩⟩,
    .regular ⟨.polynomial 0,[107,
    3,
    105,
    60,
    100],⟨areaIndex (2,3,5),true,(191391/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[90,
    45,
    13,
    52,
    18],⟨areaIndex (4,7,9),true,(128071/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[86,
    0,
    14,
    41,
    31],⟨areaIndex (0,4,9),true,(23933/200000)⟩⟩,
    .regular ⟨.polynomial 13,[96,
    8,
    94,
    86,
    81],⟨areaIndex (0,4,6),true,(43697/250000)⟩⟩,
    .regular ⟨.polynomial 14,[87,
    6,
    9,
    37,
    4],⟨areaIndex (0,5,6),true,(176427/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[80,
    42,
    69,
    63,
    19],⟨areaIndex (1,4,6),true,(112219/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,4,6),true,(112219/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(176427/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(43697/250000)⟩,
    ⟨areaIndex (0,4,9),true,(23933/200000)⟩,
    ⟨areaIndex (4,7,9),true,(128071/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(191391/1000000)⟩,
    ⟨areaIndex (6,7,8),false,(27509/62500)⟩,
    ⟨areaIndex (5,7,8),true,(436999/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 16,[81,
    8,
    70,
    63,
    20],⟨areaIndex (1,5,6),true,(125533/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[76,
    46,
    18,
    58,
    23],⟨areaIndex (1,4,9),true,(80091/500000)⟩⟩,
    .regular ⟨.polynomial 18,[63,
    44,
    61,
    46,
    8],⟨areaIndex (2,4,7),true,(64931/500000)⟩⟩,
    .regular ⟨.polynomial 19,[66,
    29,
    64,
    11,
    23],⟨areaIndex (5,6,7),true,(34189/250000)⟩⟩,
    .regular ⟨.polynomial 20,[31,
    12,
    56,
    0,
    10],⟨areaIndex (3,5,6),true,(82301/500000)⟩⟩,
    .support 21 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [48,
    26] ⟨areaIndex (0,4,8),true,(71351/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[122,
    84,
    110,
    121,
    9,
    4,
    63],⟨areaIndex (4,6,9),true,(107823/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[117,
    70,
    8,
    116,
    106,
    4,
    54],⟨areaIndex (4,6,7),true,(142817/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (4,6,7),true,(142817/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(107823/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(71351/500000)⟩,
    ⟨areaIndex (3,5,6),true,(82301/500000)⟩,
    ⟨areaIndex (5,6,7),true,(34189/250000)⟩,
    ⟨areaIndex (2,4,7),true,(64931/500000)⟩,
    ⟨areaIndex (1,4,9),true,(80091/500000)⟩,
    ⟨areaIndex (1,5,6),true,(125533/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[29,
    41,
    91,
    27,
    101,
    4,
    44],⟨areaIndex (5,7,9),false,(233899/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[30,
    42,
    92,
    28,
    98,
    15],⟨areaIndex (6,7,9),false,(268111/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[94,
    36,
    21,
    99,
    116,
    69],⟨areaIndex (2,6,8),false,(414227/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[84,
    3,
    82,
    11,
    86,
    68,
    61],⟨areaIndex (3,6,9),true,(67939/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[70,
    52,
    61,
    69,
    116,
    14,
    23],⟨areaIndex (0,6,9),true,(30579/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[71,
    53,
    62,
    70,
    25,
    112,
    98],⟨areaIndex (0,7,9),true,(102319/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[72,
    54,
    63,
    71,
    93,
    88,
    24],⟨areaIndex (1,5,9),true,(99747/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[73,
    55,
    64,
    72,
    20,
    80,
    24],⟨areaIndex (2,5,9),true,(169299/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (2,5,9),true,(169299/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(99747/500000)⟩,
    ⟨areaIndex (0,7,9),true,(102319/250000)⟩,
    ⟨areaIndex (0,6,9),true,(30579/200000)⟩,
    ⟨areaIndex (3,6,9),true,(67939/500000)⟩,
    ⟨areaIndex (2,6,8),false,(414227/1000000)⟩,
    ⟨areaIndex (6,7,9),false,(268111/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(233899/500000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[74,
    56,
    65,
    73,
    11,
    64,
    24],⟨areaIndex (5,6,9),true,(3013/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[58,
    49,
    57,
    21,
    118,
    110,
    109],⟨areaIndex (0,5,9),true,(27973/200000)⟩⟩,
    .regular ⟨.polynomial 22,[20,
    107,
    10],⟨areaIndex (0,4,7),true,(82121/200000)⟩⟩,
    .regular ⟨.polynomial 23,[20,
    108,
    15],⟨areaIndex (0,5,7),true,(406183/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[103,
    7,
    53],⟨areaIndex (0,6,8),true,(67779/200000)⟩⟩,
    .regular ⟨.polynomial 24,[20,
    99,
    16],⟨areaIndex (1,3,5),true,(76627/200000)⟩⟩,
    .regular ⟨.polynomial 25,[100,
    91,
    10],⟨areaIndex (1,3,9),true,(160939/500000)⟩⟩,
    .regular ⟨.polynomial 6,[91,
    8,
    57],⟨areaIndex (1,5,8),true,(192747/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,5,8),true,(192747/500000)⟩,
    ⟨areaIndex (1,3,9),true,(160939/500000)⟩,
    ⟨areaIndex (1,3,5),true,(76627/200000)⟩,
    ⟨areaIndex (0,6,8),true,(67779/200000)⟩,
    ⟨areaIndex (0,5,7),true,(406183/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(82121/200000)⟩,
    ⟨areaIndex (0,5,9),true,(27973/200000)⟩,
    ⟨areaIndex (5,6,9),true,(3013/20000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 7,[53,
    8,
    58],⟨areaIndex (2,5,8),true,(412039/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[65,
    18,
    58],⟨areaIndex (4,6,8),true,(293823/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[66,
    30,
    58],⟨areaIndex (4,7,8),true,(194117/500000)⟩⟩,
    .regular ⟨.polynomial 8,[61,
    10,
    60],⟨areaIndex (5,6,8),true,(6733/20000)⟩⟩,
    .regular ⟨.polynomial 10,[112,
    117,
    7],⟨areaIndex (6,7,8),false,(440143/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[137,
    8,
    136,
    118,
    113],⟨areaIndex (0,2,6),true,(1796/15625)⟩⟩,
    .regular ⟨.polynomial 29,[42,
    37,
    10,
    81,
    114],⟨areaIndex (3,5,7),true,(207283/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[13,
    35,
    17,
    76,
    22],⟨areaIndex (0,4,9),true,(59833/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,4,9),true,(59833/500000)⟩,
    ⟨areaIndex (3,5,7),true,(207283/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(1796/15625)⟩,
    ⟨areaIndex (6,7,8),false,(440143/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(6733/20000)⟩,
    ⟨areaIndex (4,7,8),true,(194117/500000)⟩,
    ⟨areaIndex (4,6,8),true,(293823/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(412039/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 13,[13,
    11,
    26,
    121,
    116],⟨areaIndex (0,4,6),true,(174789/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[122,
    5,
    12,
    29,
    4],⟨areaIndex (0,5,6),true,(176429/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[95,
    22,
    94,
    61,
    24],⟨areaIndex (2,3,6),true,(26501/250000)⟩⟩,
    .regular ⟨.polynomial 18,[96,
    8,
    94,
    27,
    6],⟨areaIndex (2,4,7),true,(129863/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[99,
    62,
    97,
    8,
    25],⟨areaIndex (5,6,7),true,(136757/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[64,
    9,
    89,
    0,
    8],⟨areaIndex (3,5,6),true,(164603/1000000)⟩⟩,
    .support 3 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [15,
    154] ⟨areaIndex (0,3,9),true,(68309/500000)⟩,
    .support 21 ⟨areaIndex (4,6,8),areaIndex (0,6,8),areaIndex (0,4,8),(1023/1000)⟩ [13,
    60] ⟨areaIndex (0,4,8),true,(142703/1000000)⟩]
def state8 : List Endpoint := [⟨areaIndex (0,4,8),true,(142703/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(68309/500000)⟩,
    ⟨areaIndex (3,5,6),true,(164603/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(136757/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(129863/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(26501/250000)⟩,
    ⟨areaIndex (0,5,6),true,(176429/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(174789/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,2,8,false⟩,[150,
    103,
    6,
    10,
    147,
    15],⟨areaIndex (2,6,8),true,(30863/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[151,
    104,
    7,
    11,
    126,
    100,
    48],⟨areaIndex (6,7,8),true,(252887/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,6,7,true⟩,[63,
    75,
    125,
    29,
    131,
    13],⟨areaIndex (6,7,9),false,(26811/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,0,8,false⟩,[127,
    1,
    22,
    132,
    127],⟨areaIndex (0,6,8),false,(526151/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),6,2,8,true⟩,[128,
    2,
    23,
    133,
    150,
    103],⟨areaIndex (2,6,8),false,(16569/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[103,
    85,
    94,
    102,
    23,
    119,
    21],⟨areaIndex (1,5,9),true,(39899/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[104,
    86,
    95,
    103,
    11,
    110,
    5],⟨areaIndex (2,6,9),true,(13323/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[105,
    87,
    96,
    104,
    16,
    94,
    54],⟨areaIndex (5,7,9),true,(176837/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (5,7,9),true,(176837/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(13323/125000)⟩,
    ⟨areaIndex (1,5,9),true,(39899/200000)⟩,
    ⟨areaIndex (2,6,8),false,(16569/40000)⟩,
    ⟨areaIndex (0,6,8),false,(526151/1000000)⟩,
    ⟨areaIndex (6,7,9),false,(26811/100000)⟩,
    ⟨areaIndex (6,7,8),true,(252887/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(30863/200000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 31,[14,
    18,
    111],⟨areaIndex (0,2,5),true,(384373/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[132,
    10,
    98],⟨areaIndex (0,3,8),true,(161309/500000)⟩⟩,
    .regular ⟨.polynomial 22,[17,
    139,
    42],⟨areaIndex (0,4,7),true,(205303/500000)⟩⟩,
    .regular ⟨.polynomial 23,[17,
    140,
    14],⟨areaIndex (0,5,7),true,(203093/500000)⟩⟩,
    .regular ⟨.polynomial 33,[133,
    121,
    5],⟨areaIndex (1,2,9),true,(65671/200000)⟩⟩,
    .regular ⟨.polynomial 6,[121,
    7,
    87],⟨areaIndex (1,5,8),true,(77099/200000)⟩⟩,
    .regular ⟨.polynomial 34,[161,
    105,
    4,
    113,
    138],⟨areaIndex (2,3,8),true,(15373/125000)⟩⟩,
    .regular ⟨.polynomial 35,[6,
    15,
    162,
    156,
    167],⟨areaIndex (0,5,8),true,(75267/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,5,8),true,(75267/500000)⟩,
    ⟨areaIndex (2,3,8),true,(15373/125000)⟩,
    ⟨areaIndex (1,5,8),true,(77099/200000)⟩,
    ⟨areaIndex (1,2,9),true,(65671/200000)⟩,
    ⟨areaIndex (0,5,7),true,(203093/500000)⟩,
    ⟨areaIndex (0,4,7),true,(205303/500000)⟩,
    ⟨areaIndex (0,3,8),true,(161309/500000)⟩,
    ⟨areaIndex (0,2,5),true,(384373/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 11,[24,
    106,
    42,
    113,
    79],⟨areaIndex (4,7,9),true,(16009/125000)⟩⟩,
    .regular ⟨.polynomial 36,[69,
    1,
    7,
    5,
    141],⟨areaIndex (0,3,5),true,(206753/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[159,
    31,
    7,
    104,
    154],⟨areaIndex (4,5,7),true,(11639/125000)⟩⟩,
    .regular ⟨.polynomial 13,[8,
    38,
    19,
    148,
    143],⟨areaIndex (0,4,6),true,(17479/100000)⟩⟩,
    .regular ⟨.polynomial 14,[149,
    32,
    39,
    23,
    31],⟨areaIndex (0,5,6),true,(17643/100000)⟩⟩,
    .regular ⟨.polynomial 38,[146,
    94,
    144,
    19,
    17],⟨areaIndex (7,8,9),true,(41791/250000)⟩⟩,
    .regular ⟨.polynomial 16,[143,
    34,
    132,
    125,
    17],⟨areaIndex (1,5,6),true,(25107/200000)⟩⟩,
    .regular ⟨.polynomial 30,[124,
    51,
    16,
    90,
    20],⟨areaIndex (2,3,6),true,(21201/200000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,3,6),true,(21201/200000)⟩,
    ⟨areaIndex (1,5,6),true,(25107/200000)⟩,
    ⟨areaIndex (7,8,9),true,(41791/250000)⟩,
    ⟨areaIndex (0,5,6),true,(17643/100000)⟩,
    ⟨areaIndex (0,4,6),true,(17479/100000)⟩,
    ⟨areaIndex (4,5,7),true,(11639/125000)⟩,
    ⟨areaIndex (0,3,5),true,(206753/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(16009/125000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.support 39 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [11,
    89] ⟨areaIndex (1,2,3),true,(71417/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[175,
    128,
    4,
    35,
    14,
    29,
    6],⟨areaIndex (4,6,7),true,(71409/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,8),9,0,7,true⟩,[150,
    4,
    149,
    52,
    150],⟨areaIndex (0,7,9),false,(305937/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,9),6,1,2,false⟩,[0,
    80,
    54,
    156,
    184,
    147,
    14],⟨areaIndex (1,2,6),true,(32193/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[150,
    131,
    5,
    0,
    145,
    13,
    122],⟨areaIndex (3,6,8),true,(11387/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,7,false⟩,[127,
    109,
    118,
    126,
    81,
    18,
    154],⟨areaIndex (0,7,9),true,(409277/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,6,7,false⟩,[128,
    110,
    119,
    127,
    97,
    4,
    28],⟨areaIndex (6,7,9),true,(161907/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,0,5,true⟩,[112,
    9,
    111,
    14,
    172,
    19,
    15],⟨areaIndex (0,5,9),true,(69933/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,9),true,(69933/500000)⟩,
    ⟨areaIndex (6,7,9),true,(161907/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(409277/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(11387/62500)⟩,
    ⟨areaIndex (1,2,6),true,(32193/250000)⟩,
    ⟨areaIndex (0,7,9),false,(305937/500000)⟩,
    ⟨areaIndex (4,6,7),true,(71409/500000)⟩,
    ⟨areaIndex (1,2,3),true,(71417/500000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 40,[176,
    42,
    8],⟨areaIndex (0,2,3),true,(313949/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[12,
    43,
    136],⟨areaIndex (0,2,5),true,(192187/500000)⟩⟩,
    .regular ⟨.polynomial 22,[14,
    163,
    8],⟨areaIndex (0,4,7),true,(25663/62500)⟩⟩,
    .regular ⟨.polynomial 23,[14,
    164,
    38],⟨areaIndex (0,5,7),true,(406187/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[160,
    159,
    6],⟨areaIndex (7,8,9),false,(369761/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[14,
    155,
    39],⟨areaIndex (1,3,5),true,(191569/500000)⟩⟩,
    .regular ⟨.polynomial 42,[156,
    148,
    9],⟨areaIndex (1,3,8),true,(5753/15625)⟩⟩,
    .regular ⟨.polynomial 43,[150,
    148,
    8],⟨areaIndex (1,7,9),true,(347907/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,7,9),true,(347907/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(5753/15625)⟩,
    ⟨areaIndex (1,3,5),true,(191569/500000)⟩,
    ⟨areaIndex (7,8,9),false,(369761/1000000)⟩,
    ⟨areaIndex (0,5,7),true,(406187/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(25663/62500)⟩,
    ⟨areaIndex (0,2,5),true,(192187/500000)⟩,
    ⟨areaIndex (0,2,3),true,(313949/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 27,[120,
    23,
    18],⟨areaIndex (4,7,8),true,(97059/250000)⟩⟩,
    .regular ⟨.polynomial 9,[115,
    33,
    19],⟨areaIndex (5,7,8),true,(437001/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[12,
    150,
    165,
    2,
    5],⟨areaIndex (0,1,9),true,(95221/500000)⟩⟩,
    .regular ⟨.polynomial 0,[10,
    58,
    9,
    28,
    189],⟨areaIndex (2,3,5),true,(95697/500000)⟩⟩,
    .regular ⟨.polynomial 29,[96,
    2,
    8,
    135,
    168],⟨areaIndex (3,5,7),true,(51821/250000)⟩⟩,
    .regular ⟨.polynomial 15,[17,
    59,
    155,
    149,
    40],⟨areaIndex (1,4,6),true,(56111/500000)⟩⟩,
    .regular ⟨.polynomial 18,[147,
    5,
    145,
    20,
    57],⟨areaIndex (2,4,7),true,(16233/125000)⟩⟩,
    .regular ⟨.polynomial 45,[148,
    5,
    146,
    50,
    58],⟨areaIndex (2,5,7),true,(6947/50000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (2,5,7),true,(6947/50000)⟩,
    ⟨areaIndex (2,4,7),true,(16233/125000)⟩,
    ⟨areaIndex (1,4,6),true,(56111/500000)⟩,
    ⟨areaIndex (3,5,7),true,(51821/250000)⟩,
    ⟨areaIndex (2,3,5),true,(95697/500000)⟩,
    ⟨areaIndex (0,1,9),true,(95221/500000)⟩,
    ⟨areaIndex (5,7,8),true,(437001/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(97059/250000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 20,[115,
    60,
    19,
    51,
    59],⟨areaIndex (3,5,6),true,(41151/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),9,2,3,false⟩,[203,
    157,
    172,
    6,
    16,
    24,
    34],⟨areaIndex (2,3,9),true,(151079/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[200,
    153,
    29,
    60,
    15,
    3,
    31],⟨areaIndex (4,6,7),true,(142819/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,3,5,false⟩,[47,
    124,
    174,
    78,
    33,
    2,
    144],⟨areaIndex (3,5,9),false,(946/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(0,6,8),9,5,7,true⟩,[48,
    125,
    175,
    79,
    16,
    55,
    128],⟨areaIndex (5,7,9),false,(93559/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,4),6,3,9,false⟩,[166,
    2,
    164,
    7,
    70,
    150,
    143],⟨areaIndex (3,6,9),true,(135879/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[152,
    134,
    143,
    151,
    16,
    168,
    40],⟨areaIndex (1,5,9),true,(24937/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[153,
    135,
    144,
    152,
    11,
    160,
    70],⟨areaIndex (2,5,9),true,(1693/10000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,5,9),true,(1693/10000)⟩,
    ⟨areaIndex (1,5,9),true,(24937/125000)⟩,
    ⟨areaIndex (3,6,9),true,(135879/1000000)⟩,
    ⟨areaIndex (5,7,9),false,(93559/200000)⟩,
    ⟨areaIndex (3,5,9),false,(946/3125)⟩,
    ⟨areaIndex (4,6,7),true,(142819/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(151079/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(41151/250000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[154,
    136,
    145,
    153,
    11,
    37,
    14],⟨areaIndex (5,7,9),true,(88419/500000)⟩⟩,
    .regular ⟨.polynomial 22,[37,
    186,
    6],⟨areaIndex (0,4,7),true,(410609/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[35,
    176,
    9],⟨areaIndex (1,3,5),true,(383139/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[177,
    168,
    5],⟨areaIndex (1,3,9),true,(321879/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[168,
    5,
    134],⟨areaIndex (1,5,8),true,(48187/125000)⟩⟩,
    .regular ⟨.polynomial 7,[130,
    5,
    135],⟨areaIndex (2,5,8),true,(10301/25000)⟩⟩,
    .regular ⟨.polynomial 9,[136,
    5,
    40],⟨areaIndex (5,7,8),true,(218501/500000)⟩⟩,
    .regular ⟨.polynomial 0,[30,
    1,
    29,
    48,
    209],⟨areaIndex (2,3,5),true,(38279/200000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,3,5),true,(38279/200000)⟩,
    ⟨areaIndex (5,7,8),true,(218501/500000)⟩,
    ⟨areaIndex (2,5,8),true,(10301/25000)⟩,
    ⟨areaIndex (1,5,8),true,(48187/125000)⟩,
    ⟨areaIndex (1,3,9),true,(321879/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(383139/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(410609/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(88419/500000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 12,[32,
    47,
    34,
    149,
    11],⟨areaIndex (0,4,9),true,(29917/250000)⟩⟩,
    .regular ⟨.polynomial 13,[7,
    84,
    65,
    194,
    189],⟨areaIndex (0,4,6),true,(174791/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[6,
    151,
    11,
    163,
    14],⟨areaIndex (1,4,9),true,(32037/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,4,9,true⟩,[223,
    185,
    211,
    222,
    2,
    0,
    164],⟨areaIndex (4,6,9),true,(6739/62500)⟩⟩,
    .regular ⟨.polynomial 22,[2,
    197,
    17],⟨areaIndex (0,4,7),true,(41061/100000)⟩⟩,
    .regular ⟨.polynomial 26,[149,
    1,
    142],⟨areaIndex (4,6,8),true,(4591/15625)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,6,8),true,(4591/15625)⟩,
    ⟨areaIndex (0,4,7),true,(41061/100000)⟩,
    ⟨areaIndex (4,6,9),true,(6739/62500)⟩,
    ⟨areaIndex (1,4,9),true,(32037/200000)⟩,
    ⟨areaIndex (0,4,6),true,(174791/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(29917/250000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def bounds : List Endpoint := state17

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage151Coordinates.final_holds S ht hg
  have hs := Context54.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed85 S ht hg hbox hs,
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
  exact h18

theorem bound24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,7),true,(105639/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound158 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,7),true,(98411/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound164 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,7,8),true,(132701/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound196 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,7,9),true,(142913/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound200 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,5,6),true,(93043/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound243 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,8,9),true,(7487/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound249 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,7),true,(28239/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound253 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,8),false,(768601/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound289 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,3,7),true,(65439/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound354 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,9),true,(30579/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound365 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),true,(67779/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound383 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,8),true,(6733/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound389 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,6),true,(1796/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound403 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,6,7),true,(136757/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound408 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,8),true,(142703/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound412 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,8),true,(30863/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound413 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (6,7,8),true,(252887/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound422 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,6,8),false,(526151/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound427 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,8),false,(16569/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound436 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,6,9),true,(13323/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound462 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,8),true,(15373/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound468 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,5,7),true,(11639/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound472 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (7,8,9),true,(41791/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound497 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,7,9),false,(305937/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound498 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,2,6),true,(32193/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound499 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,8),true,(11387/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound506 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,2,5),true,(192187/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound508 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,5,7),true,(406187/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound516 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,8),true,(5753/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound528 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,5,7),true,(51821/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound531 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,5,7),true,(6947/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound533 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,5,6),true,(41151/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound535 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,9),true,(151079/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound536 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,7),true,(142819/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound541 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,9),false,(93559/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound548 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (3,6,9),true,(135879/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound556 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,5),true,(383139/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound557 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,3,9),true,(321879/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound559 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (1,5,8),true,(48187/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound561 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,5,8),true,(10301/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound562 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (5,7,8),true,(218501/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound564 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (2,3,5),true,(38279/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound566 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,9),true,(29917/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound567 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,6),true,(174791/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound573 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (0,4,7),true,(41061/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound576 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) :
    (⟨areaIndex (4,6,8),true,(4591/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage151Areas
