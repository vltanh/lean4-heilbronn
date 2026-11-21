module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage21Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage22Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 22 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage22Areas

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

theorem previous21 (hg : AllHold (SFact.Holds W) Context8.given) :
    AllHold (SFact.Holds W) Context8.given := by
  have hn : Context8.given.all (Context8.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(54600513913/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (54600513913/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(680081023/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (680081023/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(144053/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound14 S ht (previous21 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),false,(11057409063/20000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,9) true false [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12])] (11057409063/20000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(347308682601/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (347308682601/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),false,(112500063433/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,7) true false [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8])] (112500063433/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(186813/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound26 S ht (previous21 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(83659/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound28 S ht (previous21 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(367529/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound30 S ht (previous21 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),false,(433057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,5) true false [((1),[5]),
    ((-1),[0])] (433057/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(234839/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (234839/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(375257/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound38 S ht (previous21 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(323506951727/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (323506951727/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(330479/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound40 S ht (previous21 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(27998604897/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (27998604897/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(8131/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound46 S ht (previous21 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(353903/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound48 S ht (previous21 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(332442437081/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (332442437081/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(371783/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound66 S ht (previous21 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(164521/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound68 S ht (previous21 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(6027/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound76 S ht (previous21 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(53163/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound84 S ht (previous21 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(168867/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound86 S ht (previous21 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(1744/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound96 S ht (previous21 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(156669/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound98 S ht (previous21 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(32603/62500)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (32603/62500)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(73837/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound102 S ht (previous21 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(1154765837/1562500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (1154765837/1562500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(6027/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound110 S ht (previous21 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(51053/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound120 S ht (previous21 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(106403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound124 S ht (previous21 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(168867/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound128 S ht (previous21 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(8961/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound146 S ht (previous21 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),false,(205375279297/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,7) true false [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((1),[]),
    ((1),[3,8])] (205375279297/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(102618669197/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (102618669197/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),false,(283487821147/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,5,8) true false [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10])] (283487821147/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(289997/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage21Areas.bound210 S ht (previous21 hg)

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage22Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,8),true,(289997/1000000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),false,(283487821147/1000000000000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(102618669197/250000000000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (3,4,7),false,(205375279297/500000000000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(8961/31250)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(168867/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(106403/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(51053/500000)⟩,
    ⟨areaIndex (1,5,7),true,(6027/20000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(1154765837/1562500000)⟩,
    ⟨areaIndex (1,4,7),true,(73837/500000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),false,(32603/62500)⟩,
    ⟨areaIndex (1,4,5),true,(156669/500000)⟩,
    ⟨areaIndex (1,3,9),true,(1744/15625)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,4),true,(168867/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(53163/500000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(6027/20000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(164521/500000)⟩,
    ⟨areaIndex (0,7,8),true,(371783/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,8),false,(332442437081/500000000000)⟩,
    ⟨areaIndex (0,4,8),true,(353903/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(8131/25000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(27998604897/50000000000)⟩,
    ⟨areaIndex (0,3,9),true,(330479/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(323506951727/500000000000)⟩,
    ⟨areaIndex (0,3,8),true,(375257/1000000)⟩,
    ⟨areaIndex (0,3,7),false,(234839/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),false,(433057/500000)⟩,
    ⟨areaIndex (0,3,4),true,(367529/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(83659/250000)⟩,
    ⟨areaIndex (0,2,8),true,(186813/500000)⟩,
    ⟨areaIndex (0,2,7),false,(112500063433/250000000000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(347308682601/500000000000)⟩,
    ⟨areaIndex (0,1,9),false,(11057409063/20000000000)⟩,
    ⟨areaIndex (0,1,9),true,(144053/500000)⟩,
    ⟨areaIndex (0,1,8),false,(680081023/1000000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(54600513913/125000000000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,1,4) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (3,4,8) 9
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨2,0,1,7,8⟩
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨6,0,1,4,8⟩
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨0,3,4,6,8⟩
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨3,1,4,7,8⟩
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨7,1,3,4,8⟩
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨4,2,3,8,9⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def terms11 : SignedPoly := [((-1),[(1,4,8)]),
    ((1),[(0,1,4)]),
    ((-93/125),[])]
def clause11 : Clause := [(terms11.index facts).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (1,8,4,0)) (ps := [6,
    9]) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms12 : SignedPoly := [((1),[(0,1,9),
    (0,3,9)]),
    ((-1023/1000),[(0,1,9)]),
    ((1023/1000),[(0,1,3)])]
def clause12 : Clause := [(terms12.index facts).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms13 : SignedPoly := [((1),[(1,2,5),
    (1,4,5)]),
    ((-1023/1000),[(1,2,5)]),
    ((1023/1000),[(1,2,4)])]
def clause13 : Clause := [(terms13.index facts).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((1),[(1,4,8),
    (3,4,8)]),
    ((1023/1000),[(1,4,8)]),
    ((1023/1000),[(1,3,4)])]
def clause14 : Clause := [(terms14.index facts).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((-1),[(1,5,7),
    (1,4,5)]),
    ((1023/1000),[(1,5,7)]),
    ((-1023/1000),[(1,4,7)])]
def clause15 : Clause := [(terms15.index facts).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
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

def relation17 : Relation := .affine (0,1,6,9)
def clause17 : Clause := [(relation17.index facts false).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel)

def relation18 : Relation := .affine (0,2,6,8)
def clause18 : Clause := [(relation18.index facts false).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel)

def relation19 : Relation := .affine (0,2,6,9)
def clause19 : Clause := [(relation19.index facts false).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel)

def relation20 : Relation := .affine (0,3,4,6)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .affine (0,3,6,8)
def clause21 : Clause := [(relation21.index facts false).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel)

def relation22 : Relation := .affine (0,3,6,9)
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,4,6,7)
def clause23 : Clause := [(relation23.index facts true).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel)

def relation24 : Relation := .affine (0,4,8,9)
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .affine (0,6,7,8)
def clause25 : Clause := [(relation25.index facts true).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel)

def relation26 : Relation := .affine (0,6,7,9)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .affine (1,2,5,6)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (1,4,5,6)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .affine (1,5,6,7)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .affine (2,4,8,9)
def clause30 : Clause := [(relation30.index facts false).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel)

def relation31 : Relation := .affine (4,6,8,9)
def clause31 : Clause := [(relation31.index facts true).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel)

def relation32 : Relation := .plucker ⟨7,0,1,2,8⟩
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .plucker ⟨8,0,2,4,9⟩
def clause34 : Clause := [(relation34.index facts false).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel)

def relation35 : Relation := .plucker ⟨8,0,3,4,9⟩
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .affine (3,4,8,9)
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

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
    clause36]

def steps0 : List Step := [.regular ⟨.polynomial 0,[70,
    69,
    29],⟨areaIndex (0,4,6),false,(50161/200000)⟩⟩,
    .regular ⟨.polynomial 1,[14,
    13,
    3],⟨areaIndex (3,8,9),false,(8979/40000)⟩⟩,
    .regular ⟨.polynomial 2,[73,
    19,
    62,
    39,
    63],⟨areaIndex (1,2,8),true,(19287/200000)⟩⟩,
    .regular ⟨.polynomial 3,[72,
    8,
    47,
    32,
    2],⟨areaIndex (1,6,8),true,(142017/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[62,
    48,
    60,
    52,
    57],⟨areaIndex (0,4,6),true,(6481/62500)⟩⟩,
    .regular ⟨.polynomial 5,[57,
    7,
    45,
    17,
    3],⟨areaIndex (0,4,9),true,(175447/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[41,
    14,
    37,
    20,
    33],⟨areaIndex (3,4,5),true,(69769/500000)⟩⟩,
    .regular ⟨.polynomial 7,[42,
    17,
    40,
    21,
    22],⟨areaIndex (1,3,8),true,(101403/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,3,8),true,(101403/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(69769/500000)⟩,
    ⟨areaIndex (0,4,9),true,(175447/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(6481/62500)⟩,
    ⟨areaIndex (1,6,8),true,(142017/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(19287/200000)⟩,
    ⟨areaIndex (3,8,9),false,(8979/40000)⟩,
    ⟨areaIndex (0,4,6),false,(50161/200000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[41,
    12,
    36,
    18,
    23],⟨areaIndex (1,7,8),true,(19321/200000)⟩⟩,
    .regular ⟨.polynomial 9,[40,
    13,
    37,
    17,
    36],⟨areaIndex (4,5,7),true,(136871/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[32,
    12,
    29,
    22,
    23],⟨areaIndex (2,4,9),true,(25807/250000)⟩⟩,
    .regular ⟨.polynomial 11,[81],⟨areaIndex (1,4,8),true,(61439/200000)⟩⟩,
    .support 12 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [78,
    63] ⟨areaIndex (0,1,3),true,(130401/1000000)⟩,
    .support 13 ⟨areaIndex (1,2,5),areaIndex (1,4,5),areaIndex (1,2,4),(1023/1000)⟩ [51,
    43] ⟨areaIndex (1,2,4),true,(29537/200000)⟩,
    .support 14 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [2,
    27] ⟨areaIndex (1,3,4),true,(91967/500000)⟩,
    .support 15 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [40,
    45] ⟨areaIndex (1,4,7),true,(29537/200000)⟩]
def state1 : List Endpoint := [⟨areaIndex (1,4,7),true,(29537/200000)⟩,
    ⟨areaIndex (1,3,4),true,(91967/500000)⟩,
    ⟨areaIndex (1,2,4),true,(29537/200000)⟩,
    ⟨areaIndex (0,1,3),true,(130401/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(61439/200000)⟩,
    ⟨areaIndex (2,4,9),true,(25807/250000)⟩,
    ⟨areaIndex (4,5,7),true,(136871/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(19321/200000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [35,
    29] ⟨areaIndex (2,3,4),true,(171693/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[87,
    46,
    12,
    86,
    77,
    14,
    36],⟨areaIndex (2,6,8),true,(48993/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[88,
    47,
    13,
    87,
    77,
    54,
    7],⟨areaIndex (2,6,9),true,(9577/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[89,
    48,
    14,
    88,
    73,
    11,
    33],⟨areaIndex (3,6,8),true,(197521/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[90,
    49,
    15,
    89,
    72,
    52,
    32],⟨areaIndex (3,6,9),true,(147981/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[91,
    50,
    16,
    90,
    63,
    12,
    25],⟨areaIndex (6,7,8),true,(97013/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[92,
    51,
    17,
    91,
    63,
    45,
    25],⟨areaIndex (6,7,9),true,(146437/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[88,
    47,
    66,
    92,
    73,
    54,
    29],⟨areaIndex (4,5,6),true,(130063/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,5,6),true,(130063/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(146437/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(97013/500000)⟩,
    ⟨areaIndex (3,6,9),true,(147981/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(197521/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(9577/62500)⟩,
    ⟨areaIndex (2,6,8),true,(48993/250000)⟩,
    ⟨areaIndex (2,3,4),true,(171693/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[88,
    42,
    70,
    87,
    82,
    7,
    17],⟨areaIndex (3,4,6),true,(5449/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[89,
    43,
    71,
    88,
    74,
    45,
    15],⟨areaIndex (4,6,7),true,(129967/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[90,
    44,
    72,
    89,
    20,
    15,
    32],⟨areaIndex (4,6,9),true,(105407/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,2,false⟩,[84,
    38,
    73,
    83,
    98,
    66,
    65],⟨areaIndex (1,2,6),true,(115371/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[85,
    39,
    74,
    84,
    96,
    61,
    53],⟨areaIndex (1,6,7),true,(115371/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,0,1,true⟩,[76,
    31,
    69,
    23,
    99,
    96],⟨areaIndex (0,1,9),false,(34433/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[77,
    32,
    70,
    24,
    17,
    15,
    22],⟨areaIndex (1,3,9),true,(58501/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,4,8,false⟩,[61,
    7,
    57,
    60,
    58,
    38],⟨areaIndex (4,6,8),false,(263037/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,6,8),false,(263037/500000)⟩,
    ⟨areaIndex (1,3,9),true,(58501/500000)⟩,
    ⟨areaIndex (0,1,9),false,(34433/62500)⟩,
    ⟨areaIndex (1,6,7),true,(115371/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(115371/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(105407/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(129967/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(5449/31250)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[45,
    34,
    41,
    44,
    66,
    61,
    28],⟨areaIndex (1,6,9),true,(20821/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[46,
    35,
    42,
    45,
    16,
    52],⟨areaIndex (2,4,9),true,(25967/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[2,
    34,
    36,
    7,
    20,
    6,
    31],⟨areaIndex (1,2,9),true,(54421/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[3,
    35,
    37,
    8,
    19,
    6,
    26],⟨areaIndex (1,7,9),true,(13619/125000)⟩⟩,
    .regular ⟨.polynomial 17,[105,
    79,
    3],⟨areaIndex (0,1,9),true,(58021/200000)⟩⟩,
    .regular ⟨.polynomial 18,[100,
    81,
    19],⟨areaIndex (0,2,8),true,(95493/250000)⟩⟩,
    .regular ⟨.polynomial 19,[101,
    81,
    19],⟨areaIndex (0,2,9),true,(10601/31250)⟩⟩,
    .regular ⟨.polynomial 20,[34,
    95,
    14],⟨areaIndex (0,3,4),true,(46383/125000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,3,4),true,(46383/125000)⟩,
    ⟨areaIndex (0,2,9),true,(10601/31250)⟩,
    ⟨areaIndex (0,2,8),true,(95493/250000)⟩,
    ⟨areaIndex (0,1,9),true,(58021/200000)⟩,
    ⟨areaIndex (1,7,9),true,(13619/125000)⟩,
    ⟨areaIndex (1,2,9),true,(54421/500000)⟩,
    ⟨areaIndex (2,4,9),true,(25967/250000)⟩,
    ⟨areaIndex (1,6,9),true,(20821/200000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 21,[96,
    84,
    20],⟨areaIndex (0,3,8),true,(383521/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[97,
    84,
    20],⟨areaIndex (0,3,9),true,(333981/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[37,
    87,
    16],⟨areaIndex (0,4,7),true,(326663/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[83,
    37,
    45],⟨areaIndex (0,4,8),true,(361447/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[89,
    88,
    22],⟨areaIndex (0,7,8),true,(190013/500000)⟩⟩,
    .regular ⟨.polynomial 26,[90,
    88,
    22],⟨areaIndex (0,7,9),true,(332437/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[72,
    18,
    64],⟨areaIndex (1,2,5),true,(301371/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[73,
    76,
    23],⟨areaIndex (1,4,5),true,(316063/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,4,5),true,(316063/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(301371/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(332437/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(190013/500000)⟩,
    ⟨areaIndex (0,4,8),true,(361447/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(326663/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(333981/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(383521/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 29,[74,
    19,
    49],⟨areaIndex (1,5,7),true,(301371/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[65,
    15,
    51],⟨areaIndex (2,4,8),true,(72467/250000)⟩⟩,
    .regular ⟨.polynomial 31,[52,
    23,
    50],⟨areaIndex (4,6,8),true,(291407/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[122,
    68,
    13,
    88,
    112],⟨areaIndex (1,2,8),true,(1227/12500)⟩⟩,
    .regular ⟨.polynomial 32,[120,
    69,
    7,
    89,
    113],⟨areaIndex (1,7,8),true,(48879/500000)⟩⟩,
    .regular ⟨.polynomial 3,[122,
    2,
    97,
    82,
    52],⟨areaIndex (1,6,8),true,(7127/50000)⟩⟩,
    .regular ⟨.polynomial 33,[116,
    64,
    9,
    75,
    109],⟨areaIndex (2,7,8),true,(46831/500000)⟩⟩,
    .regular ⟨.polynomial 34,[17,
    57,
    95,
    5,
    102],⟨areaIndex (2,8,9),true,(23493/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (2,8,9),true,(23493/250000)⟩,
    ⟨areaIndex (2,7,8),true,(46831/500000)⟩,
    ⟨areaIndex (1,6,8),true,(7127/50000)⟩,
    ⟨areaIndex (1,7,8),true,(48879/500000)⟩,
    ⟨areaIndex (1,2,8),true,(1227/12500)⟩,
    ⟨areaIndex (4,6,8),true,(291407/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(72467/250000)⟩,
    ⟨areaIndex (1,5,7),true,(301371/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 4,[16,
    100,
    112,
    12,
    109],⟨areaIndex (0,4,6),true,(105289/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[15,
    59,
    97,
    69,
    55],⟨areaIndex (0,4,9),true,(88449/500000)⟩⟩,
    .regular ⟨.polynomial 6,[43,
    66,
    10,
    72,
    85],⟨areaIndex (3,4,5),true,(142463/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[44,
    69,
    92,
    73,
    74],⟨areaIndex (1,3,8),true,(20963/200000)⟩⟩,
    .regular ⟨.polynomial 9,[12,
    64,
    44,
    68,
    87],⟨areaIndex (4,5,7),true,(137901/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[44,
    63,
    11,
    73,
    74],⟨areaIndex (2,4,9),true,(52287/500000)⟩⟩,
    .support 12 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [25,
    113] ⟨areaIndex (0,1,3),true,(65653/500000)⟩,
    .support 13 ⟨areaIndex (1,2,5),areaIndex (1,4,5),areaIndex (1,2,4),(1023/1000)⟩ [16,
    93] ⟨areaIndex (1,2,4),true,(29539/200000)⟩]
def state7 : List Endpoint := [⟨areaIndex (1,2,4),true,(29539/200000)⟩,
    ⟨areaIndex (0,1,3),true,(65653/500000)⟩,
    ⟨areaIndex (2,4,9),true,(52287/500000)⟩,
    ⟨areaIndex (4,5,7),true,(137901/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(20963/200000)⟩,
    ⟨areaIndex (3,4,5),true,(142463/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(88449/500000)⟩,
    ⟨areaIndex (0,4,6),true,(105289/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.support 15 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [15,
    94] ⟨areaIndex (1,4,7),true,(29539/200000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    78] ⟨areaIndex (2,3,4),true,(173559/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[136,
    95,
    9,
    135,
    28,
    14,
    16],⟨areaIndex (2,6,8),true,(199403/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[137,
    96,
    10,
    136,
    28,
    32,
    5],⟨areaIndex (2,6,9),true,(155563/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[138,
    97,
    11,
    137,
    27,
    8,
    82],⟨areaIndex (3,6,8),true,(5031/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[139,
    98,
    12,
    138,
    27,
    38,
    81],⟨areaIndex (3,6,9),true,(37523/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[140,
    99,
    13,
    139,
    25,
    17,
    74],⟨areaIndex (6,7,8),true,(196443/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[141,
    100,
    14,
    140,
    25,
    35,
    74],⟨areaIndex (6,7,9),true,(147823/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (6,7,9),true,(147823/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(196443/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(37523/250000)⟩,
    ⟨areaIndex (3,6,8),true,(5031/25000)⟩,
    ⟨areaIndex (2,6,9),true,(155563/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(199403/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(173559/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(29539/200000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[42,
    39,
    115,
    141,
    122,
    24,
    78],⟨areaIndex (4,5,6),true,(65327/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[137,
    91,
    119,
    136,
    33,
    7,
    14],⟨areaIndex (3,4,6),true,(11077/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[138,
    92,
    120,
    137,
    31,
    94,
    13],⟨areaIndex (4,6,7),true,(16287/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,2,false⟩,[132,
    86,
    121,
    131,
    146,
    114,
    28],⟨areaIndex (1,2,6),true,(57687/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[133,
    87,
    122,
    132,
    144,
    109,
    27],⟨areaIndex (1,6,7),true,(57687/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[124,
    79,
    117,
    19,
    14,
    62,
    17],⟨areaIndex (1,3,9),true,(119587/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[91,
    80,
    87,
    90,
    112,
    107,
    24],⟨areaIndex (1,6,9),true,(3257/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[92,
    81,
    88,
    91,
    13,
    29],⟨areaIndex (2,4,9),true,(104997/1000000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (2,4,9),true,(104997/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(3257/31250)⟩,
    ⟨areaIndex (1,3,9),true,(119587/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(57687/500000)⟩,
    ⟨areaIndex (1,2,6),true,(57687/500000)⟩,
    ⟨areaIndex (4,6,7),true,(16287/125000)⟩,
    ⟨areaIndex (3,4,6),true,(11077/62500)⟩,
    ⟨areaIndex (4,5,6),true,(65327/500000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[93,
    82,
    89,
    92,
    6,
    29],⟨areaIndex (4,6,9),true,(53089/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[49,
    81,
    83,
    0,
    17,
    5,
    29],⟨areaIndex (1,2,9),true,(109959/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[50,
    82,
    84,
    1,
    17,
    5,
    29],⟨areaIndex (1,7,9),true,(1097/10000)⟩⟩,
    .regular ⟨.polynomial 17,[152,
    126,
    4],⟨areaIndex (0,1,9),true,(18139/62500)⟩⟩,
    .regular ⟨.polynomial 18,[147,
    128,
    17],⟨areaIndex (0,2,8),true,(385403/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[148,
    128,
    17],⟨areaIndex (0,2,9),true,(341563/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[29,
    142,
    12],⟨areaIndex (0,3,4),true,(375521/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[143,
    131,
    18],⟨areaIndex (0,3,8),true,(9681/25000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,3,8),true,(9681/25000)⟩,
    ⟨areaIndex (0,3,4),true,(375521/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(341563/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(385403/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(18139/62500)⟩,
    ⟨areaIndex (1,7,9),true,(1097/10000)⟩,
    ⟨areaIndex (1,2,9),true,(109959/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(53089/500000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 22,[144,
    131,
    18],⟨areaIndex (0,3,9),true,(84023/250000)⟩⟩,
    .regular ⟨.polynomial 23,[32,
    134,
    14],⟨areaIndex (0,4,7),true,(65717/200000)⟩⟩,
    .regular ⟨.polynomial 24,[130,
    32,
    92],⟨areaIndex (0,4,8),true,(181449/500000)⟩⟩,
    .regular ⟨.polynomial 25,[136,
    135,
    20],⟨areaIndex (0,7,8),true,(382443/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[137,
    135,
    20],⟨areaIndex (0,7,9),true,(333823/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[119,
    17,
    111],⟨areaIndex (1,2,5),true,(150687/500000)⟩⟩,
    .regular ⟨.polynomial 28,[120,
    123,
    21],⟨areaIndex (1,4,5),true,(158327/500000)⟩⟩,
    .regular ⟨.polynomial 29,[121,
    18,
    96],⟨areaIndex (1,5,7),true,(150687/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (1,5,7),true,(150687/500000)⟩,
    ⟨areaIndex (1,4,5),true,(158327/500000)⟩,
    ⟨areaIndex (1,2,5),true,(150687/500000)⟩,
    ⟨areaIndex (0,7,9),true,(333823/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(382443/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(181449/500000)⟩,
    ⟨areaIndex (0,4,7),true,(65717/200000)⟩,
    ⟨areaIndex (0,3,9),true,(84023/250000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 30,[40,
    16,
    98],⟨areaIndex (2,4,8),true,(291969/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[99,
    16,
    97],⟨areaIndex (4,6,8),true,(146089/500000)⟩⟩,
    .regular ⟨.polynomial 2,[169,
    43,
    13,
    135,
    159],⟨areaIndex (1,2,8),true,(49503/500000)⟩⟩,
    .regular ⟨.polynomial 32,[167,
    44,
    7,
    136,
    160],⟨areaIndex (1,7,8),true,(49197/500000)⟩⟩,
    .regular ⟨.polynomial 3,[169,
    2,
    144,
    129,
    99],⟨areaIndex (1,6,8),true,(71413/500000)⟩⟩,
    .regular ⟨.polynomial 33,[163,
    111,
    9,
    122,
    156],⟨areaIndex (2,7,8),true,(94141/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[17,
    104,
    142,
    5,
    149],⟨areaIndex (2,8,9),true,(47373/500000)⟩⟩,
    .regular ⟨.polynomial 4,[16,
    147,
    159,
    12,
    156],⟨areaIndex (0,4,6),true,(53069/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,4,6),true,(53069/500000)⟩,
    ⟨areaIndex (2,8,9),true,(47373/500000)⟩,
    ⟨areaIndex (2,7,8),true,(94141/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(71413/500000)⟩,
    ⟨areaIndex (1,7,8),true,(49197/500000)⟩,
    ⟨areaIndex (1,2,8),true,(49503/500000)⟩,
    ⟨areaIndex (4,6,8),true,(146089/500000)⟩,
    ⟨areaIndex (2,4,8),true,(291969/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 35,[16,
    106,
    144,
    118,
    151],⟨areaIndex (3,8,9),true,(93189/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[16,
    107,
    145,
    117,
    103],⟨areaIndex (0,4,9),true,(44443/250000)⟩⟩,
    .regular ⟨.polynomial 6,[91,
    114,
    11,
    120,
    133],⟨areaIndex (3,4,5),true,(71343/500000)⟩⟩,
    .regular ⟨.polynomial 9,[12,
    111,
    42,
    115,
    134],⟨areaIndex (4,5,7),true,(69063/500000)⟩⟩,
    .regular ⟨.polynomial 10,[42,
    110,
    11,
    120,
    121],⟨areaIndex (2,4,9),true,(105473/1000000)⟩⟩,
    .support 12 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [25,
    160] ⟨areaIndex (0,1,3),true,(821/6250)⟩,
    .support 13 ⟨areaIndex (1,2,5),areaIndex (1,4,5),areaIndex (1,2,4),(1023/1000)⟩ [16,
    140] ⟨areaIndex (1,2,4),true,(147697/1000000)⟩,
    .support 15 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [15,
    141] ⟨areaIndex (1,4,7),true,(147697/1000000)⟩]
def state13 : List Endpoint := [⟨areaIndex (1,4,7),true,(147697/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(147697/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(821/6250)⟩,
    ⟨areaIndex (2,4,9),true,(105473/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(69063/500000)⟩,
    ⟨areaIndex (3,4,5),true,(71343/500000)⟩,
    ⟨areaIndex (0,4,9),true,(44443/250000)⟩,
    ⟨areaIndex (3,8,9),true,(93189/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    125] ⟨areaIndex (2,3,4),true,(174817/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[183,
    142,
    9,
    182,
    28,
    14,
    16],⟨areaIndex (2,6,8),true,(100533/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[184,
    143,
    10,
    183,
    28,
    32,
    5],⟨areaIndex (2,6,9),true,(39207/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[185,
    144,
    11,
    184,
    27,
    55,
    129],⟨areaIndex (3,6,8),true,(202031/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[186,
    145,
    12,
    185,
    27,
    38,
    128],⟨areaIndex (3,6,9),true,(151217/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[187,
    146,
    13,
    186,
    25,
    17,
    121],⟨areaIndex (6,7,8),true,(197323/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[188,
    147,
    14,
    187,
    25,
    35,
    121],⟨areaIndex (6,7,9),true,(148331/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[89,
    40,
    162,
    188,
    169,
    24,
    125],⟨areaIndex (4,5,6),true,(65377/500000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (4,5,6),true,(65377/500000)⟩,
    ⟨areaIndex (6,7,9),true,(148331/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(197323/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(151217/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(202031/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(39207/250000)⟩,
    ⟨areaIndex (2,6,8),true,(100533/500000)⟩,
    ⟨areaIndex (2,3,4),true,(174817/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[184,
    138,
    166,
    183,
    33,
    7,
    13],⟨areaIndex (3,4,6),true,(178161/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[185,
    139,
    167,
    184,
    31,
    141,
    13],⟨areaIndex (4,6,7),true,(130583/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[169,
    124,
    162,
    16,
    12,
    107,
    62],⟨areaIndex (1,3,9),true,(59797/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[136,
    125,
    18,
    135,
    157,
    152,
    22],⟨areaIndex (1,6,9),true,(3259/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[137,
    126,
    19,
    136,
    11,
    27],⟨areaIndex (2,4,9),true,(52879/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[138,
    127,
    20,
    137,
    4,
    27],⟨areaIndex (4,6,9),true,(106563/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[94,
    126,
    128,
    0,
    15,
    50,
    27],⟨areaIndex (1,2,9),true,(110507/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[95,
    127,
    129,
    1,
    15,
    50,
    27],⟨areaIndex (1,7,9),true,(110111/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,7,9),true,(110111/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(110507/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(106563/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(52879/500000)⟩,
    ⟨areaIndex (1,6,9),true,(3259/31250)⟩,
    ⟨areaIndex (1,3,9),true,(59797/500000)⟩,
    ⟨areaIndex (4,6,7),true,(130583/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(178161/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 17,[197,
    171,
    4],⟨areaIndex (0,1,9),true,(18143/62500)⟩⟩,
    .regular ⟨.polynomial 18,[192,
    173,
    15],⟨areaIndex (0,2,8),true,(193533/500000)⟩⟩,
    .regular ⟨.polynomial 19,[193,
    173,
    15],⟨areaIndex (0,2,9),true,(85707/250000)⟩⟩,
    .regular ⟨.polynomial 20,[27,
    187,
    10],⟨areaIndex (0,3,4),true,(377299/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[188,
    176,
    16],⟨areaIndex (0,3,8),true,(388031/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[189,
    176,
    16],⟨areaIndex (0,3,9),true,(337217/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[30,
    179,
    12],⟨areaIndex (0,4,7),true,(329721/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[175,
    29,
    137],⟨areaIndex (0,4,8),true,(90943/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,8),true,(90943/250000)⟩,
    ⟨areaIndex (0,4,7),true,(329721/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(337217/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(388031/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(377299/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(85707/250000)⟩,
    ⟨areaIndex (0,2,8),true,(193533/500000)⟩,
    ⟨areaIndex (0,1,9),true,(18143/62500)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 25,[181,
    180,
    18],⟨areaIndex (0,7,8),true,(383323/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[182,
    180,
    18],⟨areaIndex (0,7,9),true,(334331/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[164,
    167,
    18],⟨areaIndex (1,4,5),true,(158377/500000)⟩⟩,
    .regular ⟨.polynomial 30,[36,
    14,
    141],⟨areaIndex (2,4,8),true,(4586/15625)⟩⟩,
    .regular ⟨.polynomial 36,[35,
    152,
    142],⟨areaIndex (3,4,8),true,(279189/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[143,
    15,
    141],⟨areaIndex (4,6,8),true,(292563/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[213,
    40,
    12,
    179,
    203],⟨areaIndex (1,2,8),true,(99449/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[211,
    41,
    6,
    180,
    204],⟨areaIndex (1,7,8),true,(3947/40000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (1,7,8),true,(3947/40000)⟩,
    ⟨areaIndex (1,2,8),true,(99449/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(292563/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(279189/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(4586/15625)⟩,
    ⟨areaIndex (1,4,5),true,(158377/500000)⟩,
    ⟨areaIndex (0,7,9),true,(334331/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(383323/1000000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 3,[213,
    2,
    188,
    173,
    143],⟨areaIndex (1,6,8),true,(142969/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[207,
    155,
    8,
    166,
    200],⟨areaIndex (2,7,8),true,(18863/200000)⟩⟩,
    .regular ⟨.polynomial 34,[16,
    148,
    186,
    6,
    193],⟨areaIndex (2,8,9),true,(95193/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[15,
    191,
    203,
    11,
    200],⟨areaIndex (0,4,6),true,(106519/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[15,
    150,
    188,
    7,
    195],⟨areaIndex (3,8,9),true,(46663/500000)⟩⟩,
    .regular ⟨.polynomial 5,[15,
    151,
    189,
    161,
    147],⟨areaIndex (0,4,9),true,(89119/500000)⟩⟩,
    .regular ⟨.polynomial 6,[135,
    158,
    11,
    9,
    177],⟨areaIndex (3,4,5),true,(28561/200000)⟩⟩,
    .regular ⟨.polynomial 7,[136,
    161,
    184,
    10,
    166],⟨areaIndex (1,3,8),true,(104857/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,3,8),true,(104857/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(28561/200000)⟩,
    ⟨areaIndex (0,4,9),true,(89119/500000)⟩,
    ⟨areaIndex (3,8,9),true,(46663/500000)⟩,
    ⟨areaIndex (0,4,6),true,(106519/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(95193/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(18863/200000)⟩,
    ⟨areaIndex (1,6,8),true,(142969/1000000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 9,[13,
    156,
    40,
    160,
    179],⟨areaIndex (4,5,7),true,(34541/250000)⟩⟩,
    .regular ⟨.polynomial 10,[40,
    155,
    13,
    165,
    166],⟨areaIndex (2,4,9),true,(53053/500000)⟩⟩,
    .support 12 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [25,
    205] ⟨areaIndex (0,1,3),true,(131389/1000000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    168] ⟨areaIndex (2,3,4),true,(21967/125000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[226,
    185,
    8,
    225,
    26,
    13,
    16],⟨areaIndex (2,6,8),true,(202001/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[227,
    186,
    9,
    226,
    26,
    30,
    3],⟨areaIndex (2,6,9),true,(157579/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[228,
    187,
    10,
    227,
    25,
    6,
    17],⟨areaIndex (3,6,8),true,(25283/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[229,
    188,
    11,
    228,
    25,
    36,
    171],⟨areaIndex (3,6,9),true,(151481/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,6,9),true,(151481/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(25283/125000)⟩,
    ⟨areaIndex (2,6,9),true,(157579/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(202001/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(21967/125000)⟩,
    ⟨areaIndex (0,1,3),true,(131389/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(53053/500000)⟩,
    ⟨areaIndex (4,5,7),true,(34541/250000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[230,
    189,
    12,
    229,
    23,
    16,
    164],⟨areaIndex (6,7,8),true,(24709/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[231,
    190,
    13,
    230,
    23,
    33,
    164],⟨areaIndex (6,7,9),true,(74277/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[132,
    38,
    205,
    231,
    212,
    23,
    168],⟨areaIndex (4,5,6),true,(130771/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[227,
    181,
    209,
    226,
    31,
    7,
    12],⟨areaIndex (3,4,6),true,(178609/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[228,
    182,
    210,
    227,
    29,
    184,
    11],⟨areaIndex (4,6,7),true,(6537/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[212,
    167,
    205,
    15,
    10,
    150,
    13],⟨areaIndex (1,3,9),true,(29907/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[179,
    168,
    17,
    178,
    200,
    195,
    21],⟨areaIndex (1,6,9),true,(104321/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[180,
    169,
    18,
    179,
    11,
    27],⟨areaIndex (2,4,9),true,(53157/500000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,4,9),true,(53157/500000)⟩,
    ⟨areaIndex (1,6,9),true,(104321/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(29907/250000)⟩,
    ⟨areaIndex (4,6,7),true,(6537/50000)⟩,
    ⟨areaIndex (3,4,6),true,(178609/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(130771/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(74277/500000)⟩,
    ⟨areaIndex (6,7,8),true,(24709/125000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[181,
    170,
    19,
    180,
    4,
    26],⟨areaIndex (4,6,9),true,(1668/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[137,
    169,
    171,
    0,
    58,
    93,
    26],⟨areaIndex (1,2,9),true,(110793/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[138,
    170,
    172,
    1,
    58,
    93,
    26],⟨areaIndex (1,7,9),true,(110293/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[240,
    214,
    4],⟨areaIndex (0,1,9),true,(290321/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[235,
    216,
    15],⟨areaIndex (0,2,8),true,(388001/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[236,
    216,
    15],⟨areaIndex (0,2,9),true,(343579/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[26,
    230,
    10],⟨areaIndex (0,3,4),true,(23633/62500)⟩⟩,
    .regular ⟨.polynomial 21,[231,
    219,
    16],⟨areaIndex (0,3,8),true,(48533/125000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,3,8),true,(48533/125000)⟩,
    ⟨areaIndex (0,3,4),true,(23633/62500)⟩,
    ⟨areaIndex (0,2,9),true,(343579/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(388001/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(290321/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(110293/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(110793/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(1668/15625)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 22,[232,
    219,
    16],⟨areaIndex (0,3,9),true,(337481/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[29,
    222,
    12],⟨areaIndex (0,4,7),true,(330259/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[218,
    28,
    180],⟨areaIndex (0,4,8),true,(182119/500000)⟩⟩,
    .regular ⟨.polynomial 25,[224,
    223,
    18],⟨areaIndex (0,7,8),true,(47959/125000)⟩⟩,
    .regular ⟨.polynomial 26,[225,
    223,
    18],⟨areaIndex (0,7,9),true,(167277/500000)⟩⟩,
    .regular ⟨.polynomial 28,[207,
    210,
    18],⟨areaIndex (1,4,5),true,(316771/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[35,
    14,
    184],⟨areaIndex (2,4,8),true,(294507/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[34,
    195,
    185],⟨areaIndex (3,4,8),true,(139663/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (3,4,8),true,(139663/500000)⟩,
    ⟨areaIndex (2,4,8),true,(294507/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(316771/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(167277/500000)⟩,
    ⟨areaIndex (0,7,8),true,(47959/125000)⟩,
    ⟨areaIndex (0,4,8),true,(182119/500000)⟩,
    ⟨areaIndex (0,4,7),true,(330259/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(337481/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 31,[186,
    15,
    184],⟨areaIndex (4,6,8),true,(18297/62500)⟩⟩,
    .regular ⟨.polynomial 2,[256,
    39,
    12,
    222,
    246],⟨areaIndex (1,2,8),true,(49839/500000)⟩⟩,
    .regular ⟨.polynomial 32,[254,
    40,
    6,
    223,
    247],⟨areaIndex (1,7,8),true,(98783/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[256,
    2,
    231,
    216,
    186],⟨areaIndex (1,6,8),true,(143039/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[250,
    198,
    8,
    209,
    243],⟨areaIndex (2,7,8),true,(5899/62500)⟩⟩,
    .regular ⟨.polynomial 34,[16,
    191,
    229,
    6,
    236],⟨areaIndex (2,8,9),true,(19093/200000)⟩⟩,
    .regular ⟨.polynomial 4,[15,
    234,
    246,
    11,
    243],⟨areaIndex (0,4,6),true,(21341/200000)⟩⟩,
    .regular ⟨.polynomial 35,[15,
    193,
    231,
    7,
    238],⟨areaIndex (3,8,9),true,(46689/500000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (3,8,9),true,(46689/500000)⟩,
    ⟨areaIndex (0,4,6),true,(21341/200000)⟩,
    ⟨areaIndex (2,8,9),true,(19093/200000)⟩,
    ⟨areaIndex (2,7,8),true,(5899/62500)⟩,
    ⟨areaIndex (1,6,8),true,(143039/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(98783/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(49839/500000)⟩,
    ⟨areaIndex (4,6,8),true,(18297/62500)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 5,[15,
    194,
    232,
    204,
    190],⟨areaIndex (0,4,9),true,(44587/250000)⟩⟩,
    .regular ⟨.polynomial 6,[178,
    201,
    11,
    9,
    220],⟨areaIndex (3,4,5),true,(14287/100000)⟩⟩,
    .regular ⟨.polynomial 7,[179,
    204,
    227,
    10,
    209],⟨areaIndex (1,3,8),true,(13111/125000)⟩⟩,
    .regular ⟨.polynomial 9,[13,
    199,
    83,
    203,
    222],⟨areaIndex (4,5,7),true,(13817/100000)⟩⟩,
    .regular ⟨.polynomial 10,[40,
    198,
    13,
    208,
    209],⟨areaIndex (2,4,9),true,(106541/1000000)⟩⟩,
    .support 12 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [25,
    248] ⟨areaIndex (0,1,3),true,(32851/250000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    211] ⟨areaIndex (2,3,4),true,(176337/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[269,
    228,
    8,
    268,
    26,
    13,
    16],⟨areaIndex (2,6,8),true,(40509/200000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,6,8),true,(40509/200000)⟩,
    ⟨areaIndex (2,3,4),true,(176337/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(32851/250000)⟩,
    ⟨areaIndex (2,4,9),true,(106541/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(13817/100000)⟩,
    ⟨areaIndex (1,3,8),true,(13111/125000)⟩,
    ⟨areaIndex (3,4,5),true,(14287/100000)⟩,
    ⟨areaIndex (0,4,9),true,(44587/250000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[270,
    229,
    9,
    269,
    26,
    30,
    3],⟨areaIndex (2,6,9),true,(158047/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[271,
    230,
    10,
    270,
    25,
    6,
    17],⟨areaIndex (3,6,8),true,(202361/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[272,
    231,
    11,
    271,
    25,
    36,
    214],⟨areaIndex (3,6,9),true,(151557/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[273,
    232,
    12,
    272,
    23,
    16,
    207],⟨areaIndex (6,7,8),true,(12363/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[274,
    233,
    13,
    273,
    23,
    33,
    207],⟨areaIndex (6,7,9),true,(148653/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[175,
    38,
    248,
    274,
    255,
    23,
    211],⟨areaIndex (4,5,6),true,(130773/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[270,
    224,
    252,
    269,
    31,
    7,
    12],⟨areaIndex (3,4,6),true,(5589/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[271,
    225,
    253,
    270,
    29,
    227,
    11],⟨areaIndex (4,6,7),true,(130813/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (4,6,7),true,(130813/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(5589/31250)⟩,
    ⟨areaIndex (4,5,6),true,(130773/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(148653/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(12363/62500)⟩,
    ⟨areaIndex (3,6,9),true,(151557/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(202361/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(158047/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[255,
    210,
    248,
    15,
    10,
    193,
    13],⟨areaIndex (1,3,9),true,(119653/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[222,
    211,
    17,
    221,
    243,
    238,
    21],⟨areaIndex (1,6,9),true,(104337/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[223,
    212,
    18,
    222,
    11,
    27],⟨areaIndex (2,4,9),true,(106677/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[224,
    213,
    19,
    223,
    4,
    26],⟨areaIndex (4,6,9),true,(3339/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[180,
    212,
    214,
    0,
    101,
    136,
    26],⟨areaIndex (1,2,9),true,(110941/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[181,
    213,
    215,
    1,
    101,
    136,
    26],⟨areaIndex (1,7,9),true,(110363/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[283,
    257,
    4],⟨areaIndex (0,1,9),true,(290337/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[278,
    259,
    15],⟨areaIndex (0,2,8),true,(77709/200000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (0,2,8),true,(77709/200000)⟩,
    ⟨areaIndex (0,1,9),true,(290337/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(110363/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(110941/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(3339/31250)⟩,
    ⟨areaIndex (2,4,9),true,(106677/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(104337/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(119653/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 19,[279,
    259,
    15],⟨areaIndex (0,2,9),true,(344047/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[26,
    273,
    10],⟨areaIndex (0,3,4),true,(378553/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[274,
    262,
    16],⟨areaIndex (0,3,8),true,(388361/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[275,
    262,
    16],⟨areaIndex (0,3,9),true,(337557/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[29,
    265,
    12],⟨areaIndex (0,4,7),true,(165259/500000)⟩⟩,
    .regular ⟨.polynomial 24,[261,
    28,
    223],⟨areaIndex (0,4,8),true,(91087/250000)⟩⟩,
    .regular ⟨.polynomial 25,[267,
    266,
    18],⟨areaIndex (0,7,8),true,(5997/15625)⟩⟩,
    .regular ⟨.polynomial 26,[268,
    266,
    18],⟨areaIndex (0,7,9),true,(334653/1000000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,7,9),true,(334653/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(5997/15625)⟩,
    ⟨areaIndex (0,4,8),true,(91087/250000)⟩,
    ⟨areaIndex (0,4,7),true,(165259/500000)⟩,
    ⟨areaIndex (0,3,9),true,(337557/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(388361/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(378553/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(344047/1000000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 28,[250,
    253,
    18],⟨areaIndex (1,4,5),true,(316773/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[35,
    14,
    227],⟨areaIndex (2,4,8),true,(147571/500000)⟩⟩,
    .regular ⟨.polynomial 36,[34,
    238,
    228],⟨areaIndex (3,4,8),true,(139689/500000)⟩⟩,
    .regular ⟨.polynomial 31,[229,
    15,
    227],⟨areaIndex (4,6,8),true,(18303/62500)⟩⟩,
    .regular ⟨.polynomial 2,[299,
    39,
    12,
    265,
    289],⟨areaIndex (1,2,8),true,(19961/200000)⟩⟩,
    .regular ⟨.polynomial 32,[297,
    40,
    6,
    266,
    290],⟨areaIndex (1,7,8),true,(49413/500000)⟩⟩,
    .regular ⟨.polynomial 3,[299,
    2,
    274,
    259,
    229],⟨areaIndex (1,6,8),true,(71537/500000)⟩⟩,
    .regular ⟨.polynomial 33,[293,
    241,
    8,
    252,
    286],⟨areaIndex (2,7,8),true,(94411/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (2,7,8),true,(94411/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(71537/500000)⟩,
    ⟨areaIndex (1,7,8),true,(49413/500000)⟩,
    ⟨areaIndex (1,2,8),true,(19961/200000)⟩,
    ⟨areaIndex (4,6,8),true,(18303/62500)⟩,
    ⟨areaIndex (3,4,8),true,(139689/500000)⟩,
    ⟨areaIndex (2,4,8),true,(147571/500000)⟩,
    ⟨areaIndex (1,4,5),true,(316773/1000000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 34,[16,
    234,
    272,
    6,
    279],⟨areaIndex (2,8,9),true,(95629/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[15,
    277,
    289,
    11,
    286],⟨areaIndex (0,4,6),true,(53391/500000)⟩⟩,
    .regular ⟨.polynomial 35,[15,
    236,
    274,
    7,
    281],⟨areaIndex (3,8,9),true,(93399/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[15,
    237,
    275,
    247,
    233],⟨areaIndex (0,4,9),true,(178379/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[221,
    244,
    11,
    9,
    263],⟨areaIndex (3,4,5),true,(142893/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[222,
    247,
    270,
    10,
    252],⟨areaIndex (1,3,8),true,(1049/10000)⟩⟩,
    .regular ⟨.polynomial 9,[13,
    242,
    126,
    246,
    265],⟨areaIndex (4,5,7),true,(138171/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[40,
    241,
    13,
    251,
    252],⟨areaIndex (2,4,9),true,(106821/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (2,4,9),true,(106821/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(138171/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(1049/10000)⟩,
    ⟨areaIndex (3,4,5),true,(142893/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(178379/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(93399/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(53391/500000)⟩,
    ⟨areaIndex (2,8,9),true,(95629/1000000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.support 12 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [25,
    291] ⟨areaIndex (0,1,3),true,(131411/1000000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [15,
    254] ⟨areaIndex (2,3,4),true,(176717/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[312,
    271,
    8,
    311,
    26,
    13,
    16],⟨areaIndex (2,6,8),true,(202869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[313,
    272,
    9,
    312,
    26,
    30,
    3],⟨areaIndex (2,6,9),true,(31667/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[314,
    273,
    10,
    313,
    25,
    6,
    17],⟨areaIndex (3,6,8),true,(202399/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[315,
    274,
    11,
    314,
    25,
    36,
    257],⟨areaIndex (3,6,9),true,(4737/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[316,
    275,
    12,
    315,
    23,
    16,
    250],⟨areaIndex (6,7,8),true,(98931/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[317,
    276,
    13,
    316,
    23,
    33,
    250],⟨areaIndex (6,7,9),true,(74347/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (6,7,9),true,(74347/500000)⟩,
    ⟨areaIndex (6,7,8),true,(98931/500000)⟩,
    ⟨areaIndex (3,6,9),true,(4737/31250)⟩,
    ⟨areaIndex (3,6,8),true,(202399/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(31667/200000)⟩,
    ⟨areaIndex (2,6,8),true,(202869/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(176717/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(131411/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[218,
    38,
    291,
    317,
    298,
    23,
    254],⟨areaIndex (4,5,6),true,(65387/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[313,
    267,
    295,
    312,
    31,
    7,
    12],⟨areaIndex (3,4,6),true,(178973/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[314,
    268,
    296,
    313,
    29,
    270,
    11],⟨areaIndex (4,6,7),true,(4089/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[298,
    253,
    291,
    15,
    10,
    236,
    13],⟨areaIndex (1,3,9),true,(59831/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[265,
    254,
    17,
    264,
    286,
    281,
    21],⟨areaIndex (1,6,9),true,(20869/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[266,
    255,
    18,
    265,
    11,
    27],⟨areaIndex (2,4,9),true,(106907/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[267,
    256,
    19,
    266,
    4,
    26],⟨areaIndex (4,6,9),true,(106899/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[223,
    255,
    257,
    0,
    144,
    179,
    26],⟨areaIndex (1,2,9),true,(111023/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,2,9),true,(111023/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(106899/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(106907/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(20869/200000)⟩,
    ⟨areaIndex (1,3,9),true,(59831/500000)⟩,
    ⟨areaIndex (4,6,7),true,(4089/31250)⟩,
    ⟨areaIndex (3,4,6),true,(178973/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(65387/500000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[224,
    256,
    258,
    1,
    144,
    179,
    26],⟨areaIndex (1,7,9),true,(11039/100000)⟩⟩,
    .regular ⟨.polynomial 17,[326,
    300,
    4],⟨areaIndex (0,1,9),true,(58069/200000)⟩⟩,
    .regular ⟨.polynomial 18,[321,
    302,
    15],⟨areaIndex (0,2,8),true,(388869/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[322,
    302,
    15],⟨areaIndex (0,2,9),true,(68867/200000)⟩⟩,
    .regular ⟨.polynomial 20,[26,
    316,
    10],⟨areaIndex (0,3,4),true,(75751/200000)⟩⟩,
    .regular ⟨.polynomial 21,[317,
    305,
    16],⟨areaIndex (0,3,8),true,(388399/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[318,
    305,
    16],⟨areaIndex (0,3,9),true,(21099/62500)⟩⟩,
    .regular ⟨.polynomial 23,[29,
    308,
    12],⟨areaIndex (0,4,7),true,(33063/100000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (0,4,7),true,(33063/100000)⟩,
    ⟨areaIndex (0,3,9),true,(21099/62500)⟩,
    ⟨areaIndex (0,3,8),true,(388399/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(75751/200000)⟩,
    ⟨areaIndex (0,2,9),true,(68867/200000)⟩,
    ⟨areaIndex (0,2,8),true,(388869/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(58069/200000)⟩,
    ⟨areaIndex (1,7,9),true,(11039/100000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 24,[304,
    28,
    266],⟨areaIndex (0,4,8),true,(364379/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[310,
    309,
    18],⟨areaIndex (0,7,8),true,(191931/500000)⟩⟩,
    .regular ⟨.polynomial 26,[311,
    309,
    18],⟨areaIndex (0,7,9),true,(167347/500000)⟩⟩,
    .regular ⟨.polynomial 28,[293,
    296,
    18],⟨areaIndex (1,4,5),true,(158387/500000)⟩⟩,
    .regular ⟨.polynomial 30,[35,
    14,
    270],⟨areaIndex (2,4,8),true,(18471/62500)⟩⟩,
    .regular ⟨.polynomial 36,[34,
    281,
    271],⟨areaIndex (3,4,8),true,(279399/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[272,
    15,
    270],⟨areaIndex (4,6,8),true,(292899/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[342,
    39,
    12,
    308,
    332],⟨areaIndex (1,2,8),true,(99877/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,2,8),true,(99877/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(292899/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(279399/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(18471/62500)⟩,
    ⟨areaIndex (1,4,5),true,(158387/500000)⟩,
    ⟨areaIndex (0,7,9),true,(167347/500000)⟩,
    ⟨areaIndex (0,7,8),true,(191931/500000)⟩,
    ⟨areaIndex (0,4,8),true,(364379/1000000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 32,[340,
    40,
    6,
    309,
    333],⟨areaIndex (1,7,8),true,(98843/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[342,
    2,
    317,
    302,
    272],⟨areaIndex (1,6,8),true,(143093/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[336,
    284,
    8,
    295,
    329],⟨areaIndex (2,7,8),true,(47211/500000)⟩⟩,
    .regular ⟨.polynomial 34,[16,
    277,
    315,
    6,
    322],⟨areaIndex (2,8,9),true,(9573/100000)⟩⟩,
    .regular ⟨.polynomial 4,[15,
    320,
    332,
    11,
    329],⟨areaIndex (0,4,6),true,(1669/15625)⟩⟩,
    .regular ⟨.polynomial 35,[15,
    279,
    317,
    7,
    324],⟨areaIndex (3,8,9),true,(93407/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[15,
    280,
    318,
    290,
    276],⟨areaIndex (0,4,9),true,(17839/100000)⟩⟩,
    .regular ⟨.polynomial 6,[264,
    287,
    11,
    9,
    306],⟨areaIndex (3,4,5),true,(71451/500000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,4,5),true,(71451/500000)⟩,
    ⟨areaIndex (0,4,9),true,(17839/100000)⟩,
    ⟨areaIndex (3,8,9),true,(93407/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(1669/15625)⟩,
    ⟨areaIndex (2,8,9),true,(9573/100000)⟩,
    ⟨areaIndex (2,7,8),true,(47211/500000)⟩,
    ⟨areaIndex (1,6,8),true,(143093/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(98843/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 7,[265,
    290,
    313,
    10,
    295],⟨areaIndex (1,3,8),true,(20981/200000)⟩⟩,
    .regular ⟨.polynomial 10,[39,
    283,
    12,
    293,
    294],⟨areaIndex (2,4,9),true,(26749/250000)⟩⟩,
    .support 12 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [24,
    333] ⟨areaIndex (0,1,3),true,(26283/200000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [14,
    296] ⟨areaIndex (2,3,4),true,(176953/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[354,
    313,
    7,
    353,
    25,
    12,
    15],⟨areaIndex (2,6,8),true,(25383/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[355,
    314,
    8,
    354,
    25,
    29,
    3],⟨areaIndex (2,6,9),true,(9907/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[356,
    315,
    9,
    355,
    24,
    5,
    16],⟨areaIndex (3,6,8),true,(40483/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[357,
    316,
    10,
    356,
    24,
    35,
    299],⟨areaIndex (3,6,9),true,(75797/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,6,9),true,(75797/500000)⟩,
    ⟨areaIndex (3,6,8),true,(40483/200000)⟩,
    ⟨areaIndex (2,6,9),true,(9907/62500)⟩,
    ⟨areaIndex (2,6,8),true,(25383/125000)⟩,
    ⟨areaIndex (2,3,4),true,(176953/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(26283/200000)⟩,
    ⟨areaIndex (2,4,9),true,(26749/250000)⟩,
    ⟨areaIndex (1,3,8),true,(20981/200000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[358,
    317,
    11,
    357,
    22,
    15,
    292],⟨areaIndex (6,7,8),true,(197883/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[359,
    318,
    12,
    358,
    22,
    32,
    292],⟨areaIndex (6,7,9),true,(148711/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[354,
    308,
    336,
    353,
    29,
    6,
    10],⟨areaIndex (3,4,6),true,(89519/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[355,
    309,
    337,
    354,
    27,
    311,
    52],⟨areaIndex (4,6,7),true,(130863/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[339,
    294,
    332,
    13,
    9,
    277,
    11],⟨areaIndex (1,3,9),true,(119667/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[306,
    295,
    15,
    305,
    327,
    322,
    19],⟨areaIndex (1,6,9),true,(104349/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[307,
    296,
    16,
    306,
    10,
    25],⟨areaIndex (2,4,9),true,(2141/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[308,
    297,
    17,
    307,
    4,
    24],⟨areaIndex (4,6,9),true,(4277/40000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (4,6,9),true,(4277/40000)⟩,
    ⟨areaIndex (2,4,9),true,(2141/20000)⟩,
    ⟨areaIndex (1,6,9),true,(104349/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(119667/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(130863/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(89519/500000)⟩,
    ⟨areaIndex (6,7,9),true,(148711/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(197883/1000000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[264,
    296,
    298,
    0,
    185,
    220,
    24],⟨areaIndex (1,2,9),true,(11107/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[265,
    297,
    299,
    1,
    185,
    220,
    24],⟨areaIndex (1,7,9),true,(110401/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[367,
    341,
    4],⟨areaIndex (0,1,9),true,(290349/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[362,
    343,
    14],⟨areaIndex (0,2,8),true,(48633/125000)⟩⟩,
    .regular ⟨.polynomial 19,[363,
    343,
    14],⟨areaIndex (0,2,9),true,(5383/15625)⟩⟩,
    .regular ⟨.polynomial 20,[24,
    357,
    10],⟨areaIndex (0,3,4),true,(189427/500000)⟩⟩,
    .regular ⟨.polynomial 21,[358,
    346,
    15],⟨areaIndex (0,3,8),true,(77683/200000)⟩⟩,
    .regular ⟨.polynomial 22,[359,
    346,
    15],⟨areaIndex (0,3,9),true,(168797/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,3,9),true,(168797/500000)⟩,
    ⟨areaIndex (0,3,8),true,(77683/200000)⟩,
    ⟨areaIndex (0,3,4),true,(189427/500000)⟩,
    ⟨areaIndex (0,2,9),true,(5383/15625)⟩,
    ⟨areaIndex (0,2,8),true,(48633/125000)⟩,
    ⟨areaIndex (0,1,9),true,(290349/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(110401/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(11107/100000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 23,[27,
    349,
    12],⟨areaIndex (0,4,7),true,(330679/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[345,
    26,
    307],⟨areaIndex (0,4,8),true,(36439/100000)⟩⟩,
    .regular ⟨.polynomial 25,[351,
    350,
    17],⟨areaIndex (0,7,8),true,(383883/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[352,
    350,
    17],⟨areaIndex (0,7,9),true,(334711/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[32,
    13,
    310],⟨areaIndex (2,4,8),true,(14789/50000)⟩⟩,
    .regular ⟨.polynomial 36,[31,
    321,
    311],⟨areaIndex (3,4,8),true,(279407/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[312,
    14,
    310],⟨areaIndex (4,6,8),true,(11717/40000)⟩⟩,
    .regular ⟨.polynomial 2,[382,
    36,
    11,
    348,
    372],⟨areaIndex (1,2,8),true,(1249/12500)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (1,2,8),true,(1249/12500)⟩,
    ⟨areaIndex (4,6,8),true,(11717/40000)⟩,
    ⟨areaIndex (3,4,8),true,(279407/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(14789/50000)⟩,
    ⟨areaIndex (0,7,9),true,(334711/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(383883/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(36439/100000)⟩,
    ⟨areaIndex (0,4,7),true,(330679/1000000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 32,[380,
    37,
    5,
    349,
    373],⟨areaIndex (1,7,8),true,(98849/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[382,
    2,
    357,
    342,
    312],⟨areaIndex (1,6,8),true,(143103/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[376,
    324,
    7,
    335,
    369],⟨areaIndex (2,7,8),true,(47213/500000)⟩⟩,
    .regular ⟨.polynomial 34,[15,
    317,
    355,
    6,
    362],⟨areaIndex (2,8,9),true,(95791/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[14,
    360,
    372,
    10,
    369],⟨areaIndex (0,4,6),true,(106831/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[14,
    319,
    357,
    7,
    364],⟨areaIndex (3,8,9),true,(9341/100000)⟩⟩,
    .regular ⟨.polynomial 5,[14,
    320,
    358,
    330,
    316],⟨areaIndex (0,4,9),true,(35679/200000)⟩⟩,
    .regular ⟨.polynomial 6,[304,
    327,
    51,
    9,
    346],⟨areaIndex (3,4,5),true,(71453/500000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (3,4,5),true,(71453/500000)⟩,
    ⟨areaIndex (0,4,9),true,(35679/200000)⟩,
    ⟨areaIndex (3,8,9),true,(9341/100000)⟩,
    ⟨areaIndex (0,4,6),true,(106831/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(95791/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(47213/500000)⟩,
    ⟨areaIndex (1,6,8),true,(143103/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(98849/1000000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 7,[305,
    330,
    353,
    10,
    335],⟨areaIndex (1,3,8),true,(104907/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[37,
    323,
    12,
    333,
    334],⟨areaIndex (2,4,9),true,(21421/200000)⟩⟩,
    .support 12 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [23,
    373] ⟨areaIndex (0,1,3),true,(131417/1000000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [14,
    336] ⟨areaIndex (2,3,4),true,(177099/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[394,
    353,
    7,
    393,
    24,
    12,
    15],⟨areaIndex (2,6,8),true,(101591/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[395,
    354,
    8,
    394,
    24,
    28,
    3],⟨areaIndex (2,6,9),true,(158621/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[396,
    355,
    9,
    395,
    23,
    5,
    16],⟨areaIndex (3,6,8),true,(202421/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[397,
    356,
    10,
    396,
    23,
    34,
    339],⟨areaIndex (3,6,9),true,(75799/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (3,6,9),true,(75799/500000)⟩,
    ⟨areaIndex (3,6,8),true,(202421/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(158621/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(101591/500000)⟩,
    ⟨areaIndex (2,3,4),true,(177099/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(131417/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(21421/200000)⟩,
    ⟨areaIndex (1,3,8),true,(104907/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[398,
    357,
    11,
    397,
    21,
    15,
    332],⟨areaIndex (6,7,8),true,(197891/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[399,
    358,
    12,
    398,
    21,
    31,
    332],⟨areaIndex (6,7,9),true,(74359/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[394,
    348,
    376,
    393,
    28,
    6,
    10],⟨areaIndex (3,4,6),true,(89537/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[395,
    349,
    377,
    394,
    26,
    351,
    92],⟨areaIndex (4,6,7),true,(130869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[379,
    334,
    372,
    13,
    9,
    317,
    11],⟨areaIndex (1,3,9),true,(29917/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[346,
    335,
    15,
    345,
    367,
    362,
    19],⟨areaIndex (1,6,9),true,(104351/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[347,
    336,
    16,
    346,
    10,
    25],⟨areaIndex (2,4,9),true,(53569/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[348,
    337,
    17,
    347,
    4,
    24],⟨areaIndex (4,6,9),true,(106939/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (4,6,9),true,(106939/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(53569/500000)⟩,
    ⟨areaIndex (1,6,9),true,(104351/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(29917/250000)⟩,
    ⟨areaIndex (4,6,7),true,(130869/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(89537/500000)⟩,
    ⟨areaIndex (6,7,9),true,(74359/500000)⟩,
    ⟨areaIndex (6,7,8),true,(197891/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[304,
    336,
    338,
    0,
    225,
    260,
    24],⟨areaIndex (1,2,9),true,(55549/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[305,
    337,
    339,
    1,
    225,
    260,
    24],⟨areaIndex (1,7,9),true,(22081/200000)⟩⟩,
    .regular ⟨.polynomial 17,[407,
    381,
    4],⟨areaIndex (0,1,9),true,(290351/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[402,
    383,
    14],⟨areaIndex (0,2,8),true,(194591/500000)⟩⟩,
    .regular ⟨.polynomial 19,[403,
    383,
    14],⟨areaIndex (0,2,9),true,(344621/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[24,
    397,
    10],⟨areaIndex (0,3,4),true,(75781/200000)⟩⟩,
    .regular ⟨.polynomial 21,[398,
    386,
    15],⟨areaIndex (0,3,8),true,(388421/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[399,
    386,
    15],⟨areaIndex (0,3,9),true,(168799/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (0,3,9),true,(168799/500000)⟩,
    ⟨areaIndex (0,3,8),true,(388421/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(75781/200000)⟩,
    ⟨areaIndex (0,2,9),true,(344621/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(194591/500000)⟩,
    ⟨areaIndex (0,1,9),true,(290351/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(22081/200000)⟩,
    ⟨areaIndex (1,2,9),true,(55549/500000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.polynomial 23,[27,
    389,
    12],⟨areaIndex (0,4,7),true,(3307/10000)⟩⟩,
    .regular ⟨.polynomial 24,[385,
    26,
    347],⟨areaIndex (0,4,8),true,(72879/200000)⟩⟩,
    .regular ⟨.polynomial 25,[391,
    390,
    17],⟨areaIndex (0,7,8),true,(383891/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[392,
    390,
    17],⟨areaIndex (0,7,9),true,(167359/500000)⟩⟩,
    .regular ⟨.polynomial 30,[32,
    13,
    350],⟨areaIndex (2,4,8),true,(295929/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[31,
    361,
    351],⟨areaIndex (3,4,8),true,(27941/100000)⟩⟩,
    .regular ⟨.polynomial 31,[352,
    14,
    350],⟨areaIndex (4,6,8),true,(292939/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[422,
    36,
    11,
    388,
    412],⟨areaIndex (1,2,8),true,(19989/200000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (1,2,8),true,(19989/200000)⟩,
    ⟨areaIndex (4,6,8),true,(292939/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(27941/100000)⟩,
    ⟨areaIndex (2,4,8),true,(295929/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(167359/500000)⟩,
    ⟨areaIndex (0,7,8),true,(383891/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(72879/200000)⟩,
    ⟨areaIndex (0,4,7),true,(3307/10000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 32,[420,
    37,
    5,
    389,
    413],⟨areaIndex (1,7,8),true,(24713/250000)⟩⟩,
    .regular ⟨.polynomial 33,[415,
    363,
    6,
    374,
    408],⟨areaIndex (2,7,8),true,(23607/250000)⟩⟩,
    .regular ⟨.polynomial 34,[14,
    356,
    394,
    5,
    401],⟨areaIndex (2,8,9),true,(95829/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[13,
    399,
    411,
    9,
    408],⟨areaIndex (0,4,6),true,(106839/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[13,
    358,
    396,
    6,
    403],⟨areaIndex (3,8,9),true,(23353/250000)⟩⟩,
    .regular ⟨.polynomial 5,[13,
    359,
    397,
    369,
    355],⟨areaIndex (0,4,9),true,(44599/250000)⟩⟩,
    .regular ⟨.polynomial 6,[343,
    366,
    90,
    8,
    385],⟨areaIndex (3,4,5),true,(142907/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[35,
    361,
    10,
    371,
    372],⟨areaIndex (2,4,9),true,(26793/250000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,4,9),true,(26793/250000)⟩,
    ⟨areaIndex (3,4,5),true,(142907/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(44599/250000)⟩,
    ⟨areaIndex (3,8,9),true,(23353/250000)⟩,
    ⟨areaIndex (0,4,6),true,(106839/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(95829/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(23607/250000)⟩,
    ⟨areaIndex (1,7,8),true,(24713/250000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.support 12 ⟨areaIndex (0,1,9),areaIndex (0,3,9),areaIndex (0,1,3),(1023/1000)⟩ [21,
    411] ⟨areaIndex (0,1,3),true,(65709/500000)⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [12,
    374] ⟨areaIndex (2,3,4),true,(44297/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[432,
    391,
    6,
    431,
    22,
    10,
    13],⟨areaIndex (2,6,8),true,(203253/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[433,
    392,
    7,
    432,
    22,
    26,
    3],⟨areaIndex (2,6,9),true,(158687/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[434,
    393,
    8,
    433,
    21,
    43,
    14],⟨areaIndex (3,6,8),true,(202423/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[435,
    394,
    9,
    434,
    21,
    32,
    377],⟨areaIndex (3,6,9),true,(379/2500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[436,
    395,
    10,
    435,
    19,
    13,
    370],⟨areaIndex (6,7,8),true,(39579/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[437,
    396,
    11,
    436,
    19,
    29,
    370],⟨areaIndex (6,7,9),true,(148721/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (6,7,9),true,(148721/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(39579/200000)⟩,
    ⟨areaIndex (3,6,9),true,(379/2500)⟩,
    ⟨areaIndex (3,6,8),true,(202423/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(158687/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(203253/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(44297/250000)⟩,
    ⟨areaIndex (0,1,3),true,(65709/500000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[432,
    386,
    414,
    431,
    26,
    6,
    9],⟨areaIndex (3,4,6),true,(179093/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[433,
    387,
    415,
    432,
    24,
    389,
    130],⟨areaIndex (4,6,7),true,(16359/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,1,3,false⟩,[417,
    372,
    410,
    12,
    9,
    355,
    49],⟨areaIndex (1,3,9),true,(119669/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[384,
    373,
    14,
    383,
    9,
    22],⟨areaIndex (2,4,9),true,(13399/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[385,
    374,
    15,
    384,
    3,
    21],⟨areaIndex (4,6,9),true,(53473/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[341,
    373,
    375,
    0,
    262,
    297,
    21],⟨areaIndex (1,2,9),true,(55557/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[342,
    374,
    376,
    1,
    262,
    297,
    21],⟨areaIndex (1,7,9),true,(110407/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[438,
    419,
    12],⟨areaIndex (0,2,8),true,(389253/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,2,8),true,(389253/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(110407/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(55557/500000)⟩,
    ⟨areaIndex (4,6,9),true,(53473/500000)⟩,
    ⟨areaIndex (2,4,9),true,(13399/125000)⟩,
    ⟨areaIndex (1,3,9),true,(119669/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(16359/125000)⟩,
    ⟨areaIndex (3,4,6),true,(179093/1000000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 19,[439,
    419,
    12],⟨areaIndex (0,2,9),true,(344687/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[21,
    433,
    8],⟨areaIndex (0,3,4),true,(94733/250000)⟩⟩,
    .regular ⟨.polynomial 21,[434,
    422,
    13],⟨areaIndex (0,3,8),true,(388423/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[435,
    422,
    13],⟨areaIndex (0,3,9),true,(211/625)⟩⟩,
    .regular ⟨.polynomial 23,[24,
    425,
    10],⟨areaIndex (0,4,7),true,(330711/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[421,
    23,
    383],⟨areaIndex (0,4,8),true,(91099/250000)⟩⟩,
    .regular ⟨.polynomial 25,[427,
    426,
    15],⟨areaIndex (0,7,8),true,(76779/200000)⟩⟩,
    .regular ⟨.polynomial 26,[428,
    426,
    15],⟨areaIndex (0,7,9),true,(334721/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,7,9),true,(334721/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(76779/200000)⟩,
    ⟨areaIndex (0,4,8),true,(91099/250000)⟩,
    ⟨areaIndex (0,4,7),true,(330711/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(211/625)⟩,
    ⟨areaIndex (0,3,8),true,(388423/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(94733/250000)⟩,
    ⟨areaIndex (0,2,9),true,(344687/1000000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 30,[29,
    12,
    386],⟨areaIndex (2,4,8),true,(296021/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[28,
    397,
    387],⟨areaIndex (3,4,8),true,(69853/250000)⟩⟩,
    .regular ⟨.polynomial 31,[388,
    13,
    386],⟨areaIndex (4,6,8),true,(146473/500000)⟩⟩,
    .regular ⟨.polynomial 2,[458,
    33,
    11,
    424,
    448],⟨areaIndex (1,2,8),true,(2499/25000)⟩⟩,
    .regular ⟨.polynomial 32,[456,
    34,
    5,
    425,
    449],⟨areaIndex (1,7,8),true,(98853/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[451,
    399,
    6,
    410,
    444],⟨areaIndex (2,7,8),true,(94429/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[14,
    392,
    430,
    5,
    437],⟨areaIndex (2,8,9),true,(95851/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[13,
    435,
    447,
    9,
    444],⟨areaIndex (0,4,6),true,(106843/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,4,6),true,(106843/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(95851/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(94429/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(98853/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(2499/25000)⟩,
    ⟨areaIndex (4,6,8),true,(146473/500000)⟩,
    ⟨areaIndex (3,4,8),true,(69853/250000)⟩,
    ⟨areaIndex (2,4,8),true,(296021/1000000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 5,[12,
    394,
    432,
    404,
    390],⟨areaIndex (0,4,9),true,(178397/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[378,
    401,
    125,
    7,
    420],⟨areaIndex (3,4,5),true,(35727/250000)⟩⟩,
    .regular ⟨.polynomial 7,[379,
    404,
    427,
    8,
    409],⟨areaIndex (1,3,8),true,(26227/250000)⟩⟩,
    .regular ⟨.polynomial 10,[33,
    397,
    10,
    407,
    408],⟨areaIndex (2,4,9),true,(107213/1000000)⟩⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [11,
    409] ⟨areaIndex (2,3,4),true,(177243/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[467,
    426,
    5,
    466,
    21,
    9,
    12],⟨areaIndex (2,6,8),true,(6353/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[468,
    427,
    6,
    467,
    21,
    24,
    2],⟨areaIndex (2,6,9),true,(158727/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[469,
    428,
    7,
    468,
    20,
    4,
    13],⟨areaIndex (3,6,8),true,(25303/125000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (3,6,8),true,(25303/125000)⟩,
    ⟨areaIndex (2,6,9),true,(158727/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(6353/31250)⟩,
    ⟨areaIndex (2,3,4),true,(177243/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(107213/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(26227/250000)⟩,
    ⟨areaIndex (3,4,5),true,(35727/250000)⟩,
    ⟨areaIndex (0,4,9),true,(178397/1000000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[470,
    429,
    8,
    469,
    20,
    29,
    412],⟨areaIndex (3,6,9),true,(151601/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[471,
    430,
    9,
    470,
    18,
    12,
    405],⟨areaIndex (6,7,8),true,(24737/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[472,
    431,
    10,
    471,
    18,
    27,
    405],⟨areaIndex (6,7,9),true,(74361/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[467,
    421,
    449,
    466,
    25,
    6,
    9],⟨areaIndex (3,4,6),true,(35821/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[468,
    422,
    450,
    467,
    23,
    424,
    165],⟨areaIndex (4,6,7),true,(65437/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[418,
    407,
    48,
    417,
    8,
    20],⟨areaIndex (2,4,9),true,(4289/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[419,
    408,
    49,
    418,
    2,
    19],⟨areaIndex (4,6,9),true,(106951/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[375,
    407,
    409,
    0,
    296,
    331,
    19],⟨areaIndex (1,2,9),true,(111123/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (1,2,9),true,(111123/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(106951/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(4289/40000)⟩,
    ⟨areaIndex (4,6,7),true,(65437/500000)⟩,
    ⟨areaIndex (3,4,6),true,(35821/200000)⟩,
    ⟨areaIndex (6,7,9),true,(74361/500000)⟩,
    ⟨areaIndex (6,7,8),true,(24737/125000)⟩,
    ⟨areaIndex (3,6,9),true,(151601/1000000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,1,7,false⟩,[376,
    408,
    410,
    1,
    296,
    331,
    19],⟨areaIndex (1,7,9),true,(13801/125000)⟩⟩,
    .regular ⟨.polynomial 18,[472,
    453,
    11],⟨areaIndex (0,2,8),true,(24331/62500)⟩⟩,
    .regular ⟨.polynomial 19,[473,
    453,
    11],⟨areaIndex (0,2,9),true,(344727/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[19,
    467,
    7],⟨areaIndex (0,3,4),true,(94737/250000)⟩⟩,
    .regular ⟨.polynomial 21,[468,
    456,
    12],⟨areaIndex (0,3,8),true,(48553/125000)⟩⟩,
    .regular ⟨.polynomial 22,[469,
    456,
    12],⟨areaIndex (0,3,9),true,(337601/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[454,
    21,
    416],⟨areaIndex (0,4,8),true,(364397/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[460,
    459,
    13],⟨areaIndex (0,7,8),true,(47987/125000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (0,7,8),true,(47987/125000)⟩,
    ⟨areaIndex (0,4,8),true,(364397/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(337601/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(48553/125000)⟩,
    ⟨areaIndex (0,3,4),true,(94737/250000)⟩,
    ⟨areaIndex (0,2,9),true,(344727/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(24331/62500)⟩,
    ⟨areaIndex (1,7,9),true,(13801/125000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 26,[461,
    459,
    13],⟨areaIndex (0,7,9),true,(167361/500000)⟩⟩,
    .regular ⟨.polynomial 30,[26,
    11,
    419],⟨areaIndex (2,4,8),true,(74019/250000)⟩⟩,
    .regular ⟨.polynomial 31,[420,
    11,
    418],⟨areaIndex (4,6,8),true,(292951/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[490,
    29,
    9,
    456,
    480],⟨areaIndex (1,2,8),true,(99969/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[10,
    422,
    460,
    2,
    467],⟨areaIndex (2,8,9),true,(19173/200000)⟩⟩,
    .regular ⟨.polynomial 4,[9,
    465,
    477,
    6,
    474],⟨areaIndex (0,4,6),true,(53423/500000)⟩⟩,
    .regular ⟨.polynomial 5,[8,
    424,
    462,
    434,
    420],⟨areaIndex (0,4,9),true,(89199/500000)⟩⟩,
    .regular ⟨.polynomial 10,[26,
    425,
    5,
    435,
    436],⟨areaIndex (2,4,9),true,(53619/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (2,4,9),true,(53619/500000)⟩,
    ⟨areaIndex (0,4,9),true,(89199/500000)⟩,
    ⟨areaIndex (0,4,6),true,(53423/500000)⟩,
    ⟨areaIndex (2,8,9),true,(19173/200000)⟩,
    ⟨areaIndex (1,2,8),true,(99969/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(292951/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(74019/250000)⟩,
    ⟨areaIndex (0,7,9),true,(167361/500000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [6,
    437] ⟨areaIndex (2,3,4),true,(44319/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[495,
    454,
    3,
    494,
    15,
    5,
    7],⟨areaIndex (2,6,8),true,(101661/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[496,
    455,
    4,
    495,
    15,
    18,
    2],⟨areaIndex (2,6,9),true,(4961/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[497,
    456,
    5,
    496,
    14,
    32,
    41],⟨areaIndex (3,6,8),true,(8097/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[498,
    457,
    6,
    497,
    11,
    19,
    431],⟨areaIndex (6,7,9),true,(148723/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[493,
    447,
    475,
    492,
    17,
    4,
    35],⟨areaIndex (3,4,6),true,(22389/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[443,
    432,
    73,
    442,
    5,
    12],⟨areaIndex (2,4,9),true,(21449/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[444,
    433,
    74,
    443,
    1,
    12],⟨areaIndex (4,6,9),true,(106953/1000000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (4,6,9),true,(106953/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(21449/200000)⟩,
    ⟨areaIndex (3,4,6),true,(22389/125000)⟩,
    ⟨areaIndex (6,7,9),true,(148723/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(8097/40000)⟩,
    ⟨areaIndex (2,6,9),true,(4961/31250)⟩,
    ⟨areaIndex (2,6,8),true,(101661/500000)⟩,
    ⟨areaIndex (2,3,4),true,(44319/250000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[400,
    432,
    434,
    0,
    321,
    356,
    12],⟨areaIndex (1,2,9),true,(111129/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[496,
    477,
    7],⟨areaIndex (0,2,8),true,(194661/500000)⟩⟩,
    .regular ⟨.polynomial 19,[497,
    477,
    7],⟨areaIndex (0,2,9),true,(21547/62500)⟩⟩,
    .regular ⟨.polynomial 20,[13,
    491,
    5],⟨areaIndex (0,3,4),true,(189479/500000)⟩⟩,
    .regular ⟨.polynomial 21,[492,
    480,
    8],⟨areaIndex (0,3,8),true,(15537/40000)⟩⟩,
    .regular ⟨.polynomial 23,[15,
    482,
    32],⟨areaIndex (0,4,7),true,(2067/6250)⟩⟩,
    .regular ⟨.polynomial 24,[478,
    15,
    440],⟨areaIndex (0,4,8),true,(182199/500000)⟩⟩,
    .regular ⟨.polynomial 26,[484,
    482,
    10],⟨areaIndex (0,7,9),true,(334723/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (0,7,9),true,(334723/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(182199/500000)⟩,
    ⟨areaIndex (0,4,7),true,(2067/6250)⟩,
    ⟨areaIndex (0,3,8),true,(15537/40000)⟩,
    ⟨areaIndex (0,3,4),true,(189479/500000)⟩,
    ⟨areaIndex (0,2,9),true,(21547/62500)⟩,
    ⟨areaIndex (0,2,8),true,(194661/500000)⟩,
    ⟨areaIndex (1,2,9),true,(111129/1000000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.polynomial 30,[19,
    9,
    442],⟨areaIndex (2,4,8),true,(29611/100000)⟩⟩,
    .regular ⟨.polynomial 31,[443,
    9,
    441],⟨areaIndex (4,6,8),true,(292953/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[513,
    52,
    8,
    479,
    503],⟨areaIndex (1,2,8),true,(3999/40000)⟩⟩,
    .regular ⟨.polynomial 34,[9,
    445,
    483,
    2,
    490],⟨areaIndex (2,8,9),true,(47937/500000)⟩⟩,
    .regular ⟨.polynomial 4,[8,
    488,
    500,
    5,
    497],⟨areaIndex (0,4,6),true,(106847/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[20,
    447,
    4,
    457,
    458],⟨areaIndex (2,4,9),true,(107253/1000000)⟩⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [5,
    459] ⟨areaIndex (2,3,4),true,(177297/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[517,
    476,
    2,
    516,
    13,
    4,
    6],⟨areaIndex (2,6,8),true,(203339/1000000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (2,6,8),true,(203339/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(177297/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(107253/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(106847/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(47937/500000)⟩,
    ⟨areaIndex (1,2,8),true,(3999/40000)⟩,
    ⟨areaIndex (4,6,8),true,(292953/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(29611/100000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[518,
    477,
    3,
    517,
    13,
    15,
    2],⟨areaIndex (2,6,9),true,(158767/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[513,
    467,
    495,
    512,
    13,
    2,
    55],⟨areaIndex (3,4,6),true,(44779/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[514,
    468,
    496,
    513,
    12,
    470,
    211],⟨areaIndex (4,6,7),true,(1047/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[464,
    453,
    94,
    463,
    4,
    10],⟨areaIndex (2,4,9),true,(53629/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[465,
    454,
    95,
    464,
    2,
    10],⟨areaIndex (4,6,9),true,(21391/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[421,
    453,
    455,
    0,
    342,
    377,
    10],⟨areaIndex (1,2,9),true,(111133/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[517,
    498,
    6],⟨areaIndex (0,2,8),true,(389339/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[518,
    498,
    6],⟨areaIndex (0,2,9),true,(344767/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,2,9),true,(344767/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(389339/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(111133/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(21391/200000)⟩,
    ⟨areaIndex (2,4,9),true,(53629/500000)⟩,
    ⟨areaIndex (4,6,7),true,(1047/8000)⟩,
    ⟨areaIndex (3,4,6),true,(44779/250000)⟩,
    ⟨areaIndex (2,6,9),true,(158767/1000000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 20,[11,
    512,
    6],⟨areaIndex (0,3,4),true,(378963/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[13,
    5,
    459],⟨areaIndex (2,4,8),true,(74033/250000)⟩⟩,
    .regular ⟨.polynomial 31,[460,
    5,
    458],⟨areaIndex (4,6,8),true,(58591/200000)⟩⟩,
    .regular ⟨.polynomial 2,[530,
    69,
    4,
    496,
    520],⟨areaIndex (1,2,8),true,(49989/500000)⟩⟩,
    .regular ⟨.polynomial 3,[529,
    1,
    504,
    489,
    459],⟨areaIndex (1,6,8),true,(71557/500000)⟩⟩,
    .regular ⟨.polynomial 34,[6,
    463,
    501,
    3,
    508],⟨areaIndex (2,8,9),true,(95879/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[5,
    506,
    518,
    23,
    515],⟨areaIndex (0,4,6),true,(3339/31250)⟩⟩,
    .regular ⟨.polynomial 10,[16,
    465,
    5,
    475,
    476],⟨areaIndex (2,4,9),true,(107263/1000000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (2,4,9),true,(107263/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(3339/31250)⟩,
    ⟨areaIndex (2,8,9),true,(95879/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(71557/500000)⟩,
    ⟨areaIndex (1,2,8),true,(49989/500000)⟩,
    ⟨areaIndex (4,6,8),true,(58591/200000)⟩,
    ⟨areaIndex (2,4,8),true,(74033/250000)⟩,
    ⟨areaIndex (0,3,4),true,(378963/1000000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [6,
    477] ⟨areaIndex (2,3,4),true,(17731/100000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[535,
    494,
    2,
    534,
    10,
    5,
    7],⟨areaIndex (2,6,8),true,(203349/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[536,
    495,
    3,
    535,
    10,
    12,
    2],⟨areaIndex (2,6,9),true,(19847/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[531,
    485,
    513,
    530,
    10,
    2,
    73],⟨areaIndex (3,4,6),true,(89559/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[481,
    470,
    111,
    480,
    502,
    497,
    7],⟨areaIndex (1,6,9),true,(52177/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[482,
    471,
    112,
    481,
    4,
    11],⟨areaIndex (2,4,9),true,(53633/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[483,
    472,
    113,
    482,
    2,
    11],⟨areaIndex (4,6,9),true,(26739/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[439,
    471,
    473,
    0,
    360,
    395,
    11],⟨areaIndex (1,2,9),true,(22227/200000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (1,2,9),true,(22227/200000)⟩,
    ⟨areaIndex (4,6,9),true,(26739/250000)⟩,
    ⟨areaIndex (2,4,9),true,(53633/500000)⟩,
    ⟨areaIndex (1,6,9),true,(52177/500000)⟩,
    ⟨areaIndex (3,4,6),true,(89559/500000)⟩,
    ⟨areaIndex (2,6,9),true,(19847/125000)⟩,
    ⟨areaIndex (2,6,8),true,(203349/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(17731/100000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 17,[541,
    515,
    3],⟨areaIndex (0,1,9),true,(145177/500000)⟩⟩,
    .regular ⟨.polynomial 18,[536,
    517,
    7],⟨areaIndex (0,2,8),true,(389349/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[537,
    517,
    7],⟨areaIndex (0,2,9),true,(43097/125000)⟩⟩,
    .regular ⟨.polynomial 20,[12,
    531,
    7],⟨areaIndex (0,3,4),true,(189483/500000)⟩⟩,
    .regular ⟨.polynomial 30,[14,
    6,
    478],⟨areaIndex (2,4,8),true,(59229/200000)⟩⟩,
    .regular ⟨.polynomial 31,[479,
    6,
    477],⟨areaIndex (4,6,8),true,(73239/250000)⟩⟩,
    .regular ⟨.polynomial 2,[549,
    88,
    4,
    515,
    539],⟨areaIndex (1,2,8),true,(4999/50000)⟩⟩,
    .regular ⟨.polynomial 34,[5,
    481,
    519,
    2,
    526],⟨areaIndex (2,8,9),true,(47941/500000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (2,8,9),true,(47941/500000)⟩,
    ⟨areaIndex (1,2,8),true,(4999/50000)⟩,
    ⟨areaIndex (4,6,8),true,(73239/250000)⟩,
    ⟨areaIndex (2,4,8),true,(59229/200000)⟩,
    ⟨areaIndex (0,3,4),true,(189483/500000)⟩,
    ⟨areaIndex (0,2,9),true,(43097/125000)⟩,
    ⟨areaIndex (0,2,8),true,(389349/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(145177/500000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.polynomial 4,[4,
    524,
    536,
    41,
    533],⟨areaIndex (0,4,6),true,(106849/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[16,
    483,
    4,
    493,
    494],⟨areaIndex (2,4,9),true,(107269/1000000)⟩⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [5,
    495] ⟨areaIndex (2,3,4),true,(177317/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[553,
    512,
    2,
    552,
    9,
    4,
    6],⟨areaIndex (2,6,8),true,(40671/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[554,
    513,
    3,
    553,
    9,
    12,
    2],⟨areaIndex (2,6,9),true,(79391/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[549,
    503,
    531,
    548,
    9,
    2,
    91],⟨areaIndex (3,4,6),true,(179119/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[499,
    488,
    129,
    498,
    3,
    9],⟨areaIndex (2,4,9),true,(10727/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[455,
    487,
    489,
    16,
    376,
    411,
    8],⟨areaIndex (1,2,9),true,(3473/31250)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (1,2,9),true,(3473/31250)⟩,
    ⟨areaIndex (2,4,9),true,(10727/100000)⟩,
    ⟨areaIndex (3,4,6),true,(179119/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(79391/500000)⟩,
    ⟨areaIndex (2,6,8),true,(40671/200000)⟩,
    ⟨areaIndex (2,3,4),true,(177317/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(107269/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(106849/1000000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 18,[551,
    532,
    4],⟨areaIndex (0,2,8),true,(77871/200000)⟩⟩,
    .regular ⟨.polynomial 19,[552,
    532,
    4],⟨areaIndex (0,2,9),true,(172391/500000)⟩⟩,
    .regular ⟨.polynomial 20,[9,
    546,
    4],⟨areaIndex (0,3,4),true,(47371/125000)⟩⟩,
    .regular ⟨.polynomial 23,[10,
    536,
    40],⟨areaIndex (0,4,7),true,(82681/250000)⟩⟩,
    .regular ⟨.polynomial 30,[12,
    5,
    494],⟨areaIndex (2,4,8),true,(37019/125000)⟩⟩,
    .regular ⟨.polynomial 2,[564,
    103,
    4,
    530,
    554],⟨areaIndex (1,2,8),true,(99981/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[5,
    496,
    534,
    1,
    541],⟨areaIndex (2,8,9),true,(23971/250000)⟩⟩,
    .regular ⟨.polynomial 10,[12,
    497,
    2,
    507,
    508],⟨areaIndex (2,4,9),true,(13409/125000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (2,4,9),true,(13409/125000)⟩,
    ⟨areaIndex (2,8,9),true,(23971/250000)⟩,
    ⟨areaIndex (1,2,8),true,(99981/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(37019/125000)⟩,
    ⟨areaIndex (0,4,7),true,(82681/250000)⟩,
    ⟨areaIndex (0,3,4),true,(47371/125000)⟩,
    ⟨areaIndex (0,2,9),true,(172391/500000)⟩,
    ⟨areaIndex (0,2,8),true,(77871/200000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [3,
    509] ⟨areaIndex (2,3,4),true,(88661/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[567,
    526,
    16,
    566,
    8,
    3,
    4],⟨areaIndex (2,6,8),true,(101679/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[568,
    527,
    17,
    567,
    8,
    10,
    2],⟨areaIndex (2,6,9),true,(31757/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[563,
    517,
    545,
    562,
    8,
    2,
    105],⟨areaIndex (3,4,6),true,(2239/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[513,
    502,
    143,
    512,
    3,
    7],⟨areaIndex (2,4,9),true,(107273/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[469,
    501,
    503,
    30,
    390,
    425,
    7],⟨areaIndex (1,2,9),true,(111137/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[565,
    546,
    4],⟨areaIndex (0,2,8),true,(194679/500000)⟩⟩,
    .regular ⟨.polynomial 19,[566,
    546,
    4],⟨areaIndex (0,2,9),true,(68957/200000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (0,2,9),true,(68957/200000)⟩,
    ⟨areaIndex (0,2,8),true,(194679/500000)⟩,
    ⟨areaIndex (1,2,9),true,(111137/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(107273/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(2239/12500)⟩,
    ⟨areaIndex (2,6,9),true,(31757/200000)⟩,
    ⟨areaIndex (2,6,8),true,(101679/500000)⟩,
    ⟨areaIndex (2,3,4),true,(88661/500000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.polynomial 20,[23,
    560,
    4],⟨areaIndex (0,3,4),true,(378969/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[10,
    4,
    507],⟨areaIndex (2,4,8),true,(296157/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[577,
    116,
    3,
    543,
    567],⟨areaIndex (1,2,8),true,(49991/500000)⟩⟩,
    .regular ⟨.polynomial 34,[4,
    509,
    547,
    1,
    554],⟨areaIndex (2,8,9),true,(19177/200000)⟩⟩,
    .regular ⟨.polynomial 10,[11,
    510,
    2,
    520,
    521],⟨areaIndex (2,4,9),true,(53637/500000)⟩⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [3,
    522] ⟨areaIndex (2,3,4),true,(7093/40000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[580,
    539,
    29,
    579,
    7,
    3,
    4],⟨areaIndex (2,6,8),true,(1271/6250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[581,
    540,
    30,
    580,
    7,
    9,
    2],⟨areaIndex (2,6,9),true,(158787/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,6,9),true,(158787/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(1271/6250)⟩,
    ⟨areaIndex (2,3,4),true,(7093/40000)⟩,
    ⟨areaIndex (2,4,9),true,(53637/500000)⟩,
    ⟨areaIndex (2,8,9),true,(19177/200000)⟩,
    ⟨areaIndex (1,2,8),true,(49991/500000)⟩,
    ⟨areaIndex (2,4,8),true,(296157/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(378969/1000000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[576,
    530,
    558,
    575,
    7,
    2,
    118],⟨areaIndex (3,4,6),true,(179121/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[526,
    515,
    156,
    525,
    3,
    7],⟨areaIndex (2,4,9),true,(4291/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[527,
    516,
    157,
    526,
    1,
    36],⟨areaIndex (4,6,9),true,(106957/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,1,2,false⟩,[483,
    515,
    517,
    0,
    404,
    439,
    8],⟨areaIndex (1,2,9),true,(55569/500000)⟩⟩,
    .regular ⟨.polynomial 18,[579,
    560,
    5],⟨areaIndex (0,2,8),true,(4867/12500)⟩⟩,
    .regular ⟨.polynomial 19,[580,
    560,
    5],⟨areaIndex (0,2,9),true,(344787/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[37,
    574,
    5],⟨areaIndex (0,3,4),true,(37897/100000)⟩⟩,
    .regular ⟨.polynomial 30,[11,
    5,
    521],⟨areaIndex (2,4,8),true,(1851/6250)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (2,4,8),true,(1851/6250)⟩,
    ⟨areaIndex (0,3,4),true,(37897/100000)⟩,
    ⟨areaIndex (0,2,9),true,(344787/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(4867/12500)⟩,
    ⟨areaIndex (1,2,9),true,(55569/500000)⟩,
    ⟨areaIndex (4,6,9),true,(106957/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(4291/40000)⟩,
    ⟨areaIndex (3,4,6),true,(179121/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.polynomial 31,[522,
    5,
    520],⟨areaIndex (4,6,8),true,(292957/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[592,
    131,
    4,
    558,
    582],⟨areaIndex (1,2,8),true,(99983/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[5,
    524,
    562,
    2,
    569],⟨areaIndex (2,8,9),true,(47943/500000)⟩⟩,
    .regular ⟨.polynomial 10,[13,
    525,
    3,
    535,
    536],⟨areaIndex (2,4,9),true,(26819/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[594,
    553,
    43,
    593,
    7,
    2,
    4],⟨areaIndex (2,6,8),true,(101681/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[595,
    554,
    44,
    594,
    7,
    9,
    1],⟨areaIndex (2,6,9),true,(158789/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[589,
    570,
    1],⟨areaIndex (0,2,8),true,(194681/500000)⟩⟩,
    .regular ⟨.polynomial 19,[590,
    570,
    1],⟨areaIndex (0,2,9),true,(344789/1000000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (0,2,9),true,(344789/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(194681/500000)⟩,
    ⟨areaIndex (2,6,9),true,(158789/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(101681/500000)⟩,
    ⟨areaIndex (2,4,9),true,(26819/250000)⟩,
    ⟨areaIndex (2,8,9),true,(47943/500000)⟩,
    ⟨areaIndex (1,2,8),true,(99983/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(292957/1000000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.polynomial 30,[5,
    4,
    530],⟨areaIndex (2,4,8),true,(148081/500000)⟩⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [0,
    542] ⟨areaIndex (2,3,4),true,(11083/62500)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[600,
    559,
    49,
    599,
    3,
    8,
    1],⟨areaIndex (2,6,8),true,(203363/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[544,
    533,
    174,
    543,
    1,
    2],⟨areaIndex (2,4,9),true,(107277/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[595,
    576,
    1],⟨areaIndex (0,2,8),true,(389363/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[10,
    1,
    535],⟨areaIndex (2,4,8),true,(296163/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[1,
    536,
    574,
    0,
    581],⟨areaIndex (2,8,9),true,(95887/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[605,
    564,
    54,
    604,
    7,
    19,
    3],⟨areaIndex (2,6,9),true,(15879/100000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (2,6,9),true,(15879/100000)⟩,
    ⟨areaIndex (2,8,9),true,(95887/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(296163/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(389363/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(107277/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(203363/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(11083/62500)⟩,
    ⟨areaIndex (2,4,8),true,(148081/500000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 19,[599,
    579,
    0],⟨areaIndex (0,2,9),true,(34479/100000)⟩⟩,
    .regular ⟨.polynomial 30,[2,
    5,
    539],⟨areaIndex (2,4,8),true,(74041/250000)⟩⟩,
    .support 16 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [0,
    551] ⟨areaIndex (2,3,4),true,(177329/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[603,
    557,
    585,
    602,
    20,
    0,
    145],⟨areaIndex (3,4,6),true,(89561/500000)⟩⟩,
    .regular ⟨.polynomial 20,[59,
    596,
    0],⟨areaIndex (0,3,4),true,(378971/1000000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,3,4),true,(378971/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(89561/500000)⟩,
    ⟨areaIndex (2,3,4),true,(177329/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(74041/250000)⟩,
    ⟨areaIndex (0,2,9),true,(34479/100000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def bounds : List Endpoint := state67

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage22Coordinates.final_holds S ht hg
  have hs := Context8.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed71 S ht hg hbox hs,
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
  exact h68

theorem bound281 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,4),true,(91967/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound474 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,5),true,(150687/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound476 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,5,7),true,(150687/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound505 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,4,7),true,(147697/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound851 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,4,5),true,(158387/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1040 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (3,8,9),true,(23353/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1077 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,9),true,(119669/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1111 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (3,4,8),true,(69853/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1118 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,7,8),true,(94429/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1169 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,7,9),true,(13801/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1180 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,9),true,(337601/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1183 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,7,8),true,(47987/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1237 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,8),true,(15537/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1239 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,8),true,(182199/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1240 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,7,9),true,(334723/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1322 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,6,9),true,(52177/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1330 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,1,9),true,(145177/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1374 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,7),true,(82681/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1430 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,9),true,(55569/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1438 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (4,6,8),true,(292957/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1471 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,8),true,(389363/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1480 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,9),true,(34479/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1481 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,4,8),true,(74041/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1484 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,3,4),true,(177329/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1488 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,4),true,(378971/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage22Areas
