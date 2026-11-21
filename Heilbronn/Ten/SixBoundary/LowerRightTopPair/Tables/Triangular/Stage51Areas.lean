module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage50Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage51Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 51 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage51Areas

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

theorem previous50 (hg : AllHold (SFact.Holds W) Context16.given) :
    AllHold (SFact.Holds W) Context16.given := by
  have hn : Context16.given.all (Context16.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(26083/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound2 S ht (previous50 hg)

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(34671402401/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (34671402401/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(356194005489/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (356194005489/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),false,(839313792637/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,4) true false [((1),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])] (839313792637/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(343337/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound561 S ht (previous50 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(640447135687/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (640447135687/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(324481/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound562 S ht (previous50 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(321778909007/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (321778909007/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(146199/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound554 S ht (previous50 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(870189/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (870189/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(200636435079/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (200636435079/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(20243/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound359 S ht (previous50 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(77707/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound512 S ht (previous50 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(40507/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound503 S ht (previous50 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(351383/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound565 S ht (previous50 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(111441/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound258 S ht (previous50 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),false,(235771256301/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,3) true false [((1),[2,3]),
    ((-1),[1,3])] (235771256301/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(186311/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound381 S ht (previous50 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(356193913859/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (356193913859/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(25687/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound78 S ht (previous50 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(892431/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (892431/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(102533/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound515 S ht (previous50 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(23577134589/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (23577134589/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(151533/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound575 S ht (previous50 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(324481/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound567 S ht (previous50 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(666481594659/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (666481594659/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(151187/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound327 S ht (previous50 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(215813/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound516 S ht (previous50 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(892431/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (892431/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(195423/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound405 S ht (previous50 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(40411/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound328 S ht (previous50 hg)

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),false,(205999458879/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,6) false false [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])] (205999458879/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(199247140931/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,8) false false [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5])] (199247140931/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(128431/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound504 S ht (previous50 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(5854/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound517 S ht (previous50 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(302071/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound518 S ht (previous50 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(38633/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound540 S ht (previous50 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(40617/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound541 S ht (previous50 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(106179/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound491 S ht (previous50 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(154869276157/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (154869276157/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(377879/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound569 S ht (previous50 hg)

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(19909/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound347 S ht (previous50 hg)

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),false,(212737015641/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,9) true false [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9])] (212737015641/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(78281/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound539 S ht (previous50 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(68993/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound536 S ht (previous50 hg)

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(305041/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound570 S ht (previous50 hg)

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(260215923411/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (260215923411/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(40093/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound571 S ht (previous50 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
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
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(157337/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound545 S ht (previous50 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(138481/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound543 S ht (previous50 hg)

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(109999/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound496 S ht (previous50 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(119041/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound533 S ht (previous50 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(749/8000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound357 S ht (previous50 hg)

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(49049/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound534 S ht (previous50 hg)

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(5481/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound485 S ht (previous50 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(776583639459/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (776583639459/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(72329/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound573 S ht (previous50 hg)

theorem seed89 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(76287/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound557 S ht (previous50 hg)

theorem seed90 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(389089/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound581 S ht (previous50 hg)

theorem seed91 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(158493/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage50Areas.bound579 S ht (previous50 hg)

theorem seed92 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage51Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(158493/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(389089/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(76287/500000)⟩,
    ⟨areaIndex (5,6,8),true,(72329/200000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(776583639459/1000000000000)⟩,
    ⟨areaIndex (4,6,9),true,(5481/50000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(49049/500000)⟩,
    ⟨areaIndex (4,5,6),true,(749/8000)⟩,
    ⟨areaIndex (3,8,9),true,(119041/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(109999/1000000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),true,(138481/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(157337/1000000)⟩,
    ⟨areaIndex (3,5,8),false,(291581/500000)⟩,
    ⟨areaIndex (3,5,8),true,(40093/125000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(260215923411/500000000000)⟩,
    ⟨areaIndex (3,4,8),true,(305041/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(68993/500000)⟩,
    ⟨areaIndex (3,4,6),true,(78281/500000)⟩,
    ⟨areaIndex (2,7,9),false,(212737015641/500000000000)⟩,
    ⟨areaIndex (2,7,9),true,(19909/200000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,8),true,(377879/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(154869276157/500000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(106179/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(40617/250000)⟩,
    ⟨areaIndex (2,3,4),true,(38633/250000)⟩,
    ⟨areaIndex (1,8,9),true,(302071/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(5854/15625)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),true,(128431/500000)⟩,
    ⟨areaIndex (1,5,8),false,(199247140931/200000000000)⟩,
    ⟨areaIndex (1,5,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,5,6),false,(205999458879/500000000000)⟩,
    ⟨areaIndex (1,5,6),true,(40411/250000)⟩,
    ⟨areaIndex (1,4,9),true,(195423/1000000)⟩,
    ⟨areaIndex (1,4,8),false,(892431/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,4,7),true,(215813/500000)⟩,
    ⟨areaIndex (1,4,6),true,(151187/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),false,(666481594659/1000000000000)⟩,
    ⟨areaIndex (1,3,9),true,(324481/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(151533/1000000)⟩,
    ⟨areaIndex (1,3,7),false,(23577134589/50000000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(102533/250000)⟩,
    ⟨areaIndex (1,3,4),false,(892431/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(25687/200000)⟩,
    ⟨areaIndex (1,2,5),false,(356193913859/500000000000)⟩,
    ⟨areaIndex (1,2,4),true,(186311/500000)⟩,
    ⟨areaIndex (1,2,3),false,(235771256301/500000000000)⟩,
    ⟨areaIndex (1,2,3),true,(111441/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(351383/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(40507/200000)⟩,
    ⟨areaIndex (0,5,8),true,(77707/200000)⟩,
    ⟨areaIndex (0,5,6),true,(20243/125000)⟩,
    ⟨areaIndex (0,4,8),false,(200636435079/250000000000)⟩,
    ⟨areaIndex (0,4,7),false,(870189/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(146199/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(321778909007/500000000000)⟩,
    ⟨areaIndex (0,3,9),true,(324481/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(640447135687/1000000000000)⟩,
    ⟨areaIndex (0,3,8),true,(343337/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),false,(839313792637/1000000000000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(356194005489/500000000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(34671402401/100000000000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),true,(26083/250000)⟩]

def relation0 : Relation := .fan (1,5,8) 9
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .plucker ⟨7,1,2,3,4⟩
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨1,2,3,4,8⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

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

def relation5 : Relation := .plucker ⟨6,1,5,8,9⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨9,1,5,7,8⟩
def clause6 : Clause := [(relation6.index facts false).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨3,2,4,7,8⟩
def clause7 : Clause := [(relation7.index facts false).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def terms9 : SignedPoly := [((-1),[(3,6,8),
    (2,3,8)]),
    ((1023/1000),[(3,6,8)]),
    ((-1023/1000),[(2,6,8)])]
def clause9 : Clause := [(terms9.index facts).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation10 : Relation := .affine (0,2,6,8)
def clause10 : Clause := [(relation10.index facts false).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel)

def relation11 : Relation := .affine (0,2,6,9)
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .affine (0,6,7,8)
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .affine (1,2,6,9)
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def relation14 : Relation := .affine (1,4,6,7)
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def relation15 : Relation := .affine (1,6,7,9)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .affine (1,6,8,9)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .affine (2,5,8,9)
def clause17 : Clause := [(relation17.index facts false).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel)

def relation18 : Relation := .affine (4,6,8,9)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .affine (5,6,8,9)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (5,7,8,9)
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .fan (1,4,8) 9
def clause21 : Clause := [(relation21.index facts false).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel)

def relation22 : Relation := .plucker ⟨9,1,3,4,5⟩
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .plucker ⟨8,1,3,4,9⟩
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .plucker ⟨4,1,5,7,9⟩
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .plucker ⟨1,5,6,8,9⟩
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def terms26 : SignedPoly := [((1),[(0,2,8),
    (0,3,8)]),
    ((-1023/1000),[(0,2,8)]),
    ((1023/1000),[(0,2,3)])]
def clause26 : Clause := [(terms26.index facts).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[(1,2,9),
    (1,3,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,3)])]
def clause27 : Clause := [(terms27.index facts).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[(1,7,9),
    (1,8,9)]),
    ((-1023/1000),[(1,7,9)]),
    ((1023/1000),[(1,7,8)])]
def clause28 : Clause := [(terms28.index facts).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause29 : Clause := [(terms29.index facts).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause30 : Clause := [(terms30.index facts).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause31 : Clause := [(terms31.index facts).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation32 : Relation := .affine (0,3,5,6)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .affine (0,3,6,9)
def clause33 : Clause := [(relation33.index facts false).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel)

def relation34 : Relation := .affine (1,2,5,6)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .affine (1,3,4,6)
def clause35 : Clause := [(relation35.index facts true).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel)

def relation36 : Relation := .affine (1,3,5,6)
def clause36 : Clause := [(relation36.index facts true).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel)

def relation37 : Relation := .affine (1,3,6,9)
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def relation38 : Relation := .affine (3,4,8,9)
def clause38 : Clause := [(relation38.index facts false).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel)

def relation39 : Relation := .affine (3,5,8,9)
def clause39 : Clause := [(relation39.index facts false).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel)

def relation40 : Relation := .plucker ⟨9,0,3,4,5⟩
def clause40 : Clause := [(relation40.index facts false).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel)

def relation41 : Relation := .plucker ⟨8,1,3,4,7⟩
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .plucker ⟨4,1,3,8,9⟩
def clause42 : Clause := [(relation42.index facts true).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel)

def relation43 : Relation := .plucker ⟨1,4,6,8,9⟩
def clause43 : Clause := [(relation43.index facts false).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel)

def relation44 : Relation := .affine (0,3,6,8)
def clause44 : Clause := [(relation44.index facts false).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel)

def relation45 : Relation := .affine (0,4,8,9)
def clause45 : Clause := [(relation45.index facts false).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel)

def relation46 : Relation := .affine (0,5,8,9)
def clause46 : Clause := [(relation46.index facts false).getD []]
theorem clause46_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause46 :=
  UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel)

def relation47 : Relation := .affine (1,2,4,6)
def clause47 : Clause := [(relation47.index facts true).getD []]
theorem clause47_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause47 :=
  UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel)

def relation48 : Relation := .plucker ⟨2,1,3,5,7⟩
def clause48 : Clause := [(relation48.index facts true).getD []]
theorem clause48_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause48 :=
  UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel)

def relation49 : Relation := .affine (0,2,4,6)
def clause49 : Clause := [(relation49.index facts true).getD []]
theorem clause49_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause49 :=
  UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel)

def relation50 : Relation := .affine (0,3,4,6)
def clause50 : Clause := [(relation50.index facts true).getD []]
theorem clause50_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause50 :=
  UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel)

def relation51 : Relation := .affine (2,4,8,9)
def clause51 : Clause := [(relation51.index facts false).getD []]
theorem clause51_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause51 :=
  UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel)

def relation52 : Relation := .plucker ⟨4,0,3,5,9⟩
def clause52 : Clause := [(relation52.index facts false).getD []]
theorem clause52_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause52 :=
  UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel)

def terms53 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause53 : Clause := [(terms53.index facts).getD []]
theorem clause53_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause53 := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .affine (1,5,6,7)
def clause54 : Clause := [(relation54.index facts true).getD []]
theorem clause54_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause54 :=
  UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel)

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
    clause54]

def steps0 : List Step := [.regular ⟨.polynomial 0,[44,
    0,
    39],⟨areaIndex (1,5,9),false,(120233/200000)⟩⟩,
    .regular ⟨.polynomial 1,[62,
    24,
    52,
    36,
    58],⟨areaIndex (2,4,7),true,(112341/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[68,
    52,
    66,
    58,
    62],⟨areaIndex (1,2,8),true,(149789/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[64,
    17,
    43,
    38,
    28],⟨areaIndex (1,3,7),true,(21187/200000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    4,
    43,
    32,
    48],⟨areaIndex (2,8,9),true,(1607/12500)⟩⟩,
    .regular ⟨.polynomial 5,[47,
    8,
    46,
    9,
    51],⟨areaIndex (6,8,9),true,(58037/500000)⟩⟩,
    .regular ⟨.polynomial 6,[46,
    6,
    45,
    7,
    5],⟨areaIndex (7,8,9),true,(68799/500000)⟩⟩,
    .regular ⟨.polynomial 7,[45,
    22,
    42,
    29,
    40],⟨areaIndex (3,4,7),true,(34497/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (3,4,7),true,(34497/250000)⟩,
    ⟨areaIndex (7,8,9),true,(68799/500000)⟩,
    ⟨areaIndex (6,8,9),true,(58037/500000)⟩,
    ⟨areaIndex (2,8,9),true,(1607/12500)⟩,
    ⟨areaIndex (1,3,7),true,(21187/200000)⟩,
    ⟨areaIndex (1,2,8),true,(149789/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(112341/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(120233/200000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[45,
    23,
    43,
    27,
    41],⟨areaIndex (3,5,7),true,(29017/200000)⟩⟩,
    .support 9 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [26,
    42] ⟨areaIndex (2,6,8),true,(109699/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[97,
    39,
    84,
    96,
    78,
    37,
    12],⟨areaIndex (6,7,8),true,(20673/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,4),6,2,7,false⟩,[95,
    35,
    88,
    94,
    96,
    46,
    9],⟨areaIndex (2,6,7),true,(95143/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[91,
    28,
    81,
    95,
    100,
    8,
    52],⟨areaIndex (1,6,7),true,(135571/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[76,
    42,
    60,
    75,
    64,
    11,
    24],⟨areaIndex (4,6,7),true,(14487/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[77,
    43,
    61,
    76,
    54,
    40,
    15],⟨areaIndex (6,7,9),true,(146087/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[64,
    21,
    54,
    63,
    76,
    13,
    42],⟨areaIndex (2,7,9),true,(49773/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (2,7,9),true,(49773/500000)⟩,
    ⟨areaIndex (6,7,9),true,(146087/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(14487/100000)⟩,
    ⟨areaIndex (1,6,7),true,(135571/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(95143/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(20673/125000)⟩,
    ⟨areaIndex (2,6,8),true,(109699/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(29017/200000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[60,
    16,
    55,
    59,
    82,
    53,
    50],⟨areaIndex (2,3,9),true,(23157/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[61,
    17,
    56,
    60,
    13,
    8,
    32],⟨areaIndex (3,7,9),true,(11/100)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,8,true⟩,[39,
    24,
    31,
    38,
    100,
    93],⟨areaIndex (0,8,9),false,(227183/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[40,
    25,
    32,
    39,
    75,
    68],⟨areaIndex (1,8,9),false,(273201/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[41,
    26,
    33,
    40,
    57,
    52,
    48],⟨areaIndex (2,5,9),true,(156321/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[42,
    27,
    34,
    41,
    57,
    52,
    11],⟨areaIndex (2,6,9),true,(98339/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,7,8,true⟩,[43,
    28,
    35,
    42,
    37,
    30],⟨areaIndex (7,8,9),false,(241209/500000)⟩⟩,
    .regular ⟨.polynomial 10,[109,
    93,
    13],⟨areaIndex (0,2,8),true,(295699/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,2,8),true,(295699/1000000)⟩,
    ⟨areaIndex (7,8,9),false,(241209/500000)⟩,
    ⟨areaIndex (2,6,9),true,(98339/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(156321/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(273201/500000)⟩,
    ⟨areaIndex (0,8,9),false,(227183/500000)⟩,
    ⟨areaIndex (3,7,9),true,(11/100)⟩,
    ⟨areaIndex (2,3,9),true,(23157/200000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 11,[110,
    93,
    2],⟨areaIndex (0,2,9),true,(284339/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[96,
    95,
    14],⟨areaIndex (0,7,8),true,(43923/125000)⟩⟩,
    .regular ⟨.polynomial 13,[88,
    67,
    4],⟨areaIndex (1,2,9),true,(159887/500000)⟩⟩,
    .regular ⟨.polynomial 14,[79,
    14,
    13],⟨areaIndex (1,4,7),true,(107907/250000)⟩⟩,
    .regular ⟨.polynomial 15,[15,
    69,
    13],⟨areaIndex (1,7,9),true,(187329/500000)⟩⟩,
    .regular ⟨.polynomial 16,[71,
    70,
    23],⟨areaIndex (1,8,9),true,(151037/500000)⟩⟩,
    .regular ⟨.polynomial 17,[25,
    9,
    30],⟨areaIndex (2,5,8),true,(377881/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[37,
    40,
    25],⟨areaIndex (4,6,8),true,(159347/500000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (4,6,8),true,(159347/500000)⟩,
    ⟨areaIndex (2,5,8),true,(377881/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(151037/500000)⟩,
    ⟨areaIndex (1,7,9),true,(187329/500000)⟩,
    ⟨areaIndex (1,4,7),true,(107907/250000)⟩,
    ⟨areaIndex (1,2,9),true,(159887/500000)⟩,
    ⟨areaIndex (0,7,8),true,(43923/125000)⟩,
    ⟨areaIndex (0,2,9),true,(284339/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 19,[32,
    35,
    26],⟨areaIndex (5,6,8),true,(22603/62500)⟩⟩,
    .regular ⟨.polynomial 20,[33,
    34,
    26],⟨areaIndex (5,7,8),true,(389091/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[83,
    40,
    4],⟨areaIndex (1,4,9),false,(497357/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[79,
    35,
    5],⟨areaIndex (1,5,9),false,(300581/500000)⟩⟩,
    .regular ⟨.polynomial 1,[97,
    28,
    8,
    71,
    93],⟨areaIndex (2,4,7),true,(56171/500000)⟩⟩,
    .regular ⟨.polynomial 3,[98,
    19,
    8,
    72,
    62],⟨areaIndex (1,3,7),true,(6621/62500)⟩⟩,
    .regular ⟨.polynomial 4,[35,
    38,
    8,
    7,
    82],⟨areaIndex (2,8,9),true,(64281/500000)⟩⟩,
    .regular ⟨.polynomial 22,[94,
    49,
    82,
    59,
    4],⟨areaIndex (3,5,9),true,(3397/31250)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,5,9),true,(3397/31250)⟩,
    ⟨areaIndex (2,8,9),true,(64281/500000)⟩,
    ⟨areaIndex (1,3,7),true,(6621/62500)⟩,
    ⟨areaIndex (2,4,7),true,(56171/500000)⟩,
    ⟨areaIndex (1,5,9),false,(300581/500000)⟩,
    ⟨areaIndex (1,4,9),false,(497357/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(389091/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(22603/62500)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 23,[96,
    46,
    10,
    62,
    89],⟨areaIndex (3,8,9),true,(59521/500000)⟩⟩,
    .regular ⟨.polynomial 24,[94,
    48,
    13,
    51,
    6],⟨areaIndex (4,5,7),true,(98099/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[87,
    83,
    85,
    84,
    22],⟨areaIndex (1,5,6),true,(32329/200000)⟩⟩,
    .regular ⟨.polynomial 6,[14,
    43,
    13,
    44,
    7],⟨areaIndex (7,8,9),true,(137599/1000000)⟩⟩,
    .support 26 ⟨areaIndex (0,2,8),areaIndex (0,3,8),areaIndex (0,2,3),(1023/1000)⟩ [20,
    125] ⟨areaIndex (0,2,3),true,(110577/1000000)⟩,
    .support 27 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [18,
    99] ⟨areaIndex (1,2,3),true,(55721/500000)⟩,
    .support 28 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [17,
    26] ⟨areaIndex (1,7,8),true,(87273/500000)⟩,
    .support 29 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [15,
    68] ⟨areaIndex (3,4,6),true,(39141/250000)⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,6),true,(39141/250000)⟩,
    ⟨areaIndex (1,7,8),true,(87273/500000)⟩,
    ⟨areaIndex (1,2,3),true,(55721/500000)⟩,
    ⟨areaIndex (0,2,3),true,(110577/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(137599/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(32329/200000)⟩,
    ⟨areaIndex (4,5,7),true,(98099/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(59521/500000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.support 30 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [15,
    66] ⟨areaIndex (3,5,6),true,(15549/100000)⟩,
    .support 31 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [18,
    67] ⟨areaIndex (2,3,5),true,(162469/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[137,
    79,
    124,
    136,
    130,
    33,
    10],⟨areaIndex (3,6,9),true,(69241/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[114,
    80,
    8,
    113,
    23,
    14,
    9],⟨areaIndex (4,6,7),true,(144871/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[115,
    81,
    9,
    114,
    23,
    36,
    53],⟨areaIndex (6,7,9),true,(18261/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[97,
    53,
    23,
    96,
    112,
    71],⟨areaIndex (3,5,9),false,(313613/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[75,
    60,
    13,
    74,
    5,
    66,
    21],⟨areaIndex (5,6,9),true,(6103/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[76,
    61,
    14,
    75,
    46,
    13,
    21],⟨areaIndex (5,7,9),true,(79247/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (5,7,9),true,(79247/500000)⟩,
    ⟨areaIndex (5,6,9),true,(6103/40000)⟩,
    ⟨areaIndex (3,5,9),false,(313613/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(18261/125000)⟩,
    ⟨areaIndex (4,6,7),true,(144871/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(69241/500000)⟩,
    ⟨areaIndex (2,3,5),true,(162469/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(15549/100000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 32,[130,
    139,
    7],⟨areaIndex (0,3,5),true,(205217/500000)⟩⟩,
    .regular ⟨.polynomial 33,[140,
    126,
    6],⟨areaIndex (0,3,9),true,(162241/500000)⟩⟩,
    .regular ⟨.polynomial 34,[15,
    120,
    87],⟨areaIndex (1,2,5),true,(9577/25000)⟩⟩,
    .regular ⟨.polynomial 35,[111,
    117,
    11],⟨areaIndex (1,3,4),true,(400751/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[17,
    118,
    11],⟨areaIndex (1,3,5),true,(82027/200000)⟩⟩,
    .regular ⟨.polynomial 37,[119,
    102,
    10],⟨areaIndex (1,3,9),true,(162241/500000)⟩⟩,
    .regular ⟨.polynomial 14,[114,
    49,
    10],⟨areaIndex (1,4,7),true,(431629/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[50,
    104,
    10],⟨areaIndex (1,7,9),true,(374659/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,7,9),true,(374659/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(431629/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(162241/500000)⟩,
    ⟨areaIndex (1,3,5),true,(82027/200000)⟩,
    ⟨areaIndex (1,3,4),true,(400751/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(9577/25000)⟩,
    ⟨areaIndex (0,3,9),true,(162241/500000)⟩,
    ⟨areaIndex (0,3,5),true,(205217/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 17,[25,
    43,
    64],⟨areaIndex (2,5,8),true,(377883/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[24,
    85,
    71],⟨areaIndex (3,4,8),true,(152521/500000)⟩⟩,
    .regular ⟨.polynomial 39,[25,
    26,
    66],⟨areaIndex (3,5,8),true,(160373/500000)⟩⟩,
    .regular ⟨.polynomial 19,[67,
    12,
    61],⟨areaIndex (5,6,8),true,(361649/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[68,
    12,
    24],⟨areaIndex (5,7,8),true,(389093/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[11,
    79,
    141,
    89,
    15],⟨areaIndex (0,4,9),true,(156283/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[120,
    85,
    23,
    4,
    78],⟨areaIndex (1,3,8),true,(75767/500000)⟩⟩,
    .regular ⟨.polynomial 42,[11,
    77,
    121,
    91,
    92],⟨areaIndex (1,4,9),true,(6107/31250)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,4,9),true,(6107/31250)⟩,
    ⟨areaIndex (1,3,8),true,(75767/500000)⟩,
    ⟨areaIndex (0,4,9),true,(156283/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(389093/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(361649/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(160373/500000)⟩,
    ⟨areaIndex (3,4,8),true,(152521/500000)⟩,
    ⟨areaIndex (2,5,8),true,(377883/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 23,[1,
    78,
    42,
    6,
    121],⟨areaIndex (3,8,9),true,(119043/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[123,
    114,
    1,
    115,
    53],⟨areaIndex (1,4,6),true,(37797/250000)⟩⟩,
    .regular ⟨.polynomial 5,[116,
    19,
    115,
    6,
    120],⟨areaIndex (6,8,9),true,(4643/40000)⟩⟩,
    .regular ⟨.polynomial 6,[11,
    75,
    45,
    19,
    39],⟨areaIndex (7,8,9),true,(86/625)⟩⟩,
    .regular ⟨.polynomial 8,[26,
    91,
    111,
    9,
    109],⟨areaIndex (3,5,7),true,(72543/500000)⟩⟩,
    .support 31 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    95] ⟨areaIndex (2,3,5),true,(16247/100000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[165,
    107,
    152,
    164,
    52,
    105,
    9],⟨areaIndex (6,7,8),true,(33077/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[155,
    27,
    150,
    156,
    161,
    13,
    94],⟨areaIndex (3,6,8),true,(78669/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,6,8),true,(78669/500000)⟩,
    ⟨areaIndex (6,7,8),true,(33077/200000)⟩,
    ⟨areaIndex (2,3,5),true,(16247/100000)⟩,
    ⟨areaIndex (3,5,7),true,(72543/500000)⟩,
    ⟨areaIndex (7,8,9),true,(86/625)⟩,
    ⟨areaIndex (6,8,9),true,(4643/40000)⟩,
    ⟨areaIndex (1,4,6),true,(37797/250000)⟩,
    ⟨areaIndex (3,8,9),true,(119043/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[143,
    109,
    37,
    142,
    17,
    43,
    38],⟨areaIndex (4,6,7),true,(18109/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[102,
    87,
    8,
    101,
    24,
    159,
    154],⟨areaIndex (0,5,9),true,(25317/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[103,
    88,
    9,
    102,
    21,
    135,
    127],⟨areaIndex (1,5,9),true,(256863/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[104,
    89,
    10,
    103,
    5,
    115,
    18],⟨areaIndex (2,5,9),true,(78161/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[105,
    90,
    11,
    104,
    7,
    42,
    15],⟨areaIndex (5,7,9),true,(31699/200000)⟩⟩,
    .regular ⟨.polynomial 44,[168,
    155,
    5],⟨areaIndex (0,3,8),true,(171669/500000)⟩⟩,
    .regular ⟨.polynomial 45,[153,
    16,
    92],⟨areaIndex (0,4,8),true,(342283/1000000)⟩⟩,
    .regular ⟨.polynomial 46,[154,
    5,
    87],⟨areaIndex (0,5,8),true,(48567/125000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (0,5,8),true,(48567/125000)⟩,
    ⟨areaIndex (0,4,8),true,(342283/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(171669/500000)⟩,
    ⟨areaIndex (5,7,9),true,(31699/200000)⟩,
    ⟨areaIndex (2,5,9),true,(78161/500000)⟩,
    ⟨areaIndex (1,5,9),true,(256863/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(25317/125000)⟩,
    ⟨areaIndex (4,6,7),true,(18109/125000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 12,[159,
    158,
    9],⟨areaIndex (0,7,8),true,(70277/200000)⟩⟩,
    .regular ⟨.polynomial 47,[15,
    151,
    120],⟨areaIndex (1,2,4),true,(372623/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[16,
    77,
    9],⟨areaIndex (1,4,7),true,(431631/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[133,
    132,
    16],⟨areaIndex (1,8,9),true,(12083/40000)⟩⟩,
    .regular ⟨.polynomial 17,[53,
    8,
    92],⟨areaIndex (2,5,8),true,(94471/250000)⟩⟩,
    .regular ⟨.polynomial 38,[20,
    113,
    99],⟨areaIndex (3,4,8),true,(305043/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[21,
    54,
    94],⟨areaIndex (3,5,8),true,(320747/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[95,
    40,
    20],⟨areaIndex (5,6,8),true,(7233/20000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (5,6,8),true,(7233/20000)⟩,
    ⟨areaIndex (3,5,8),true,(320747/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(305043/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(94471/250000)⟩,
    ⟨areaIndex (1,8,9),true,(12083/40000)⟩,
    ⟨areaIndex (1,4,7),true,(431631/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(372623/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(70277/200000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 20,[96,
    11,
    20],⟨areaIndex (5,7,8),true,(77819/200000)⟩⟩,
    .regular ⟨.polynomial 21,[146,
    103,
    5],⟨areaIndex (1,4,9),false,(124339/250000)⟩⟩,
    .regular ⟨.polynomial 0,[142,
    98,
    6],⟨areaIndex (1,5,9),false,(601161/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[160,
    91,
    8,
    134,
    156],⟨areaIndex (2,4,7),true,(112343/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[54,
    150,
    10,
    29,
    160],⟨areaIndex (1,2,8),true,(14979/100000)⟩⟩,
    .regular ⟨.polynomial 48,[42,
    136,
    162,
    23,
    166],⟨areaIndex (2,5,7),true,(26899/250000)⟩⟩,
    .regular ⟨.polynomial 4,[1,
    102,
    10,
    9,
    146],⟨areaIndex (2,8,9),true,(128563/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[41,
    113,
    20,
    123,
    5],⟨areaIndex (3,5,9),true,(21741/200000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (3,5,9),true,(21741/200000)⟩,
    ⟨areaIndex (2,8,9),true,(128563/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(26899/250000)⟩,
    ⟨areaIndex (1,2,8),true,(14979/100000)⟩,
    ⟨areaIndex (2,4,7),true,(112343/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(601161/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(124339/250000)⟩,
    ⟨areaIndex (5,7,8),true,(77819/200000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 24,[157,
    111,
    13,
    114,
    6],⟨areaIndex (4,5,7),true,(981/10000)⟩⟩,
    .regular ⟨.polynomial 8,[27,
    120,
    140,
    10,
    138],⟨areaIndex (3,5,7),true,(145087/1000000)⟩⟩,
    .support 9 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [26,
    139] ⟨areaIndex (2,6,8),true,(1097/10000)⟩,
    .support 30 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [11,
    125] ⟨areaIndex (3,5,6),true,(155491/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[195,
    137,
    182,
    194,
    50,
    91,
    4],⟨areaIndex (3,6,9),true,(138483/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[172,
    138,
    66,
    171,
    18,
    9,
    4],⟨areaIndex (4,6,7),true,(144873/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,0,4,false⟩,[159,
    116,
    18,
    38,
    200,
    185],⟨areaIndex (0,4,9),false,(241697/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[160,
    117,
    19,
    39,
    172,
    11,
    138],⟨areaIndex (2,7,9),true,(99547/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (2,7,9),true,(99547/1000000)⟩,
    ⟨areaIndex (0,4,9),false,(241697/500000)⟩,
    ⟨areaIndex (4,6,7),true,(144873/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(138483/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(155491/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(1097/10000)⟩,
    ⟨areaIndex (3,5,7),true,(145087/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(981/10000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[156,
    112,
    20,
    29,
    74,
    6,
    127],⟨areaIndex (3,7,9),true,(110001/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[93,
    38,
    154,
    155,
    204,
    26,
    43],⟨areaIndex (0,4,6),true,(731/5000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[94,
    39,
    155,
    156,
    203,
    26,
    32],⟨areaIndex (0,5,6),true,(32389/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[136,
    121,
    42,
    135,
    9,
    10,
    18],⟨areaIndex (5,7,9),true,(4953/31250)⟩⟩,
    .regular ⟨.polynomial 49,[2,
    202,
    147],⟨areaIndex (0,2,4),true,(1661/5000)⟩⟩,
    .regular ⟨.polynomial 10,[203,
    187,
    10],⟨areaIndex (0,2,8),true,(2957/10000)⟩⟩,
    .regular ⟨.polynomial 50,[4,
    201,
    70],⟨areaIndex (0,3,4),true,(98941/250000)⟩⟩,
    .regular ⟨.polynomial 33,[202,
    188,
    10],⟨areaIndex (0,3,9),true,(324483/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,3,9),true,(324483/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(98941/250000)⟩,
    ⟨areaIndex (0,2,8),true,(2957/10000)⟩,
    ⟨areaIndex (0,2,4),true,(1661/5000)⟩,
    ⟨areaIndex (5,7,9),true,(4953/31250)⟩,
    ⟨areaIndex (0,5,6),true,(32389/200000)⟩,
    ⟨areaIndex (0,4,6),true,(731/5000)⟩,
    ⟨areaIndex (3,7,9),true,(110001/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 36,[77,
    178,
    12],⟨areaIndex (1,3,5),true,(51267/125000)⟩⟩,
    .regular ⟨.polynomial 37,[179,
    162,
    12],⟨areaIndex (1,3,9),true,(324483/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[19,
    152,
    128],⟨areaIndex (2,4,8),true,(314563/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[20,
    39,
    123],⟨areaIndex (2,5,8),true,(75577/200000)⟩⟩,
    .regular ⟨.polynomial 39,[51,
    20,
    124],⟨areaIndex (3,5,8),true,(80187/250000)⟩⟩,
    .regular ⟨.polynomial 52,[6,
    135,
    203,
    145,
    14],⟨areaIndex (3,4,5),true,(94033/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[6,
    136,
    44,
    146,
    72],⟨areaIndex (0,4,9),true,(39071/250000)⟩⟩,
    .regular ⟨.polynomial 4,[26,
    127,
    35,
    3,
    171],⟨areaIndex (2,8,9),true,(32141/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,8,9),true,(32141/250000)⟩,
    ⟨areaIndex (0,4,9),true,(39071/250000)⟩,
    ⟨areaIndex (3,4,5),true,(94033/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(80187/250000)⟩,
    ⟨areaIndex (2,5,8),true,(75577/200000)⟩,
    ⟨areaIndex (2,4,8),true,(314563/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(324483/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(51267/125000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 6,[64,
    128,
    36,
    12,
    29],⟨areaIndex (7,8,9),true,(68801/500000)⟩⟩,
    .support 53 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [6,
    150] ⟨areaIndex (2,3,4),true,(30907/200000)⟩,
    .support 31 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [6,
    148] ⟨areaIndex (2,3,5),true,(162471/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[207,
    21,
    202,
    17,
    45,
    37,
    146],⟨areaIndex (3,6,8),true,(157339/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[195,
    161,
    89,
    194,
    68,
    20,
    16],⟨areaIndex (6,7,9),true,(146089/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[177,
    133,
    41,
    50,
    12,
    151],⟨areaIndex (3,5,9),false,(78403/250000)⟩⟩,
    .regular ⟨.polynomial 44,[217,
    204,
    2],⟨areaIndex (0,3,8),true,(343339/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[202,
    8,
    141],⟨areaIndex (0,4,8),true,(85571/250000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,8),true,(85571/250000)⟩,
    ⟨areaIndex (0,3,8),true,(343339/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(78403/250000)⟩,
    ⟨areaIndex (6,7,9),true,(146089/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(157339/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(162471/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(30907/200000)⟩,
    ⟨areaIndex (7,8,9),true,(68801/500000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 15,[123,
    177,
    3],⟨areaIndex (1,7,9),true,(18733/50000)⟩⟩,
    .regular ⟨.polynomial 51,[9,
    167,
    143],⟨areaIndex (2,4,8),true,(78641/250000)⟩⟩,
    .regular ⟨.polynomial 17,[10,
    54,
    138],⟨areaIndex (2,5,8),true,(188943/500000)⟩⟩,
    .regular ⟨.polynomial 20,[139,
    23,
    10],⟨areaIndex (5,7,8),true,(194549/500000)⟩⟩,
    .regular ⟨.polynomial 3,[201,
    27,
    3,
    175,
    165],⟨areaIndex (1,3,7),true,(105937/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[10,
    156,
    176,
    16,
    174],⟨areaIndex (3,5,7),true,(2267/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[229,
    171,
    27,
    228,
    53,
    169,
    2],⟨areaIndex (6,7,8),true,(82693/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[164,
    149,
    70,
    163,
    1,
    38,
    3],⟨areaIndex (5,7,9),true,(158497/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (5,7,9),true,(158497/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(82693/500000)⟩,
    ⟨areaIndex (3,5,7),true,(2267/15625)⟩,
    ⟨areaIndex (1,3,7),true,(105937/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(194549/500000)⟩,
    ⟨areaIndex (2,5,8),true,(188943/500000)⟩,
    ⟨areaIndex (2,4,8),true,(78641/250000)⟩,
    ⟨areaIndex (1,7,9),true,(18733/50000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 12,[215,
    214,
    1],⟨areaIndex (0,7,8),true,(175693/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[208,
    174,
    102,
    207,
    8,
    33,
    1],⟨areaIndex (6,7,9),true,(14609/100000)⟩⟩,
    .regular ⟨.polynomial 15,[133,
    187,
    0],⟨areaIndex (1,7,9),true,(374661/1000000)⟩⟩,
    .support 28 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [0,
    127] ⟨areaIndex (1,7,8),true,(43637/250000)⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[227,
    39,
    217,
    231,
    236,
    7,
    1],⟨areaIndex (1,6,7),true,(33893/250000)⟩⟩,
    .regular ⟨.polynomial 14,[75,
    0,
    39],⟨areaIndex (1,4,7),true,(431633/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[107,
    1,
    155],⟨areaIndex (1,5,7),true,(390217/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[2,
    192,
    5],⟨areaIndex (1,7,9),true,(187331/500000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,7,9),true,(187331/500000)⟩,
    ⟨areaIndex (1,5,7),true,(390217/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(431633/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(33893/250000)⟩,
    ⟨areaIndex (1,7,8),true,(43637/250000)⟩,
    ⟨areaIndex (1,7,9),true,(374661/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(14609/100000)⟩,
    ⟨areaIndex (0,7,8),true,(175693/500000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 41,[202,
    167,
    4,
    58,
    160],⟨areaIndex (1,3,8),true,(30307/200000)⟩⟩,
    .regular ⟨.polynomial 23,[0,
    159,
    61,
    59,
    202],⟨areaIndex (3,8,9),true,(29761/250000)⟩⟩,
    .regular ⟨.polynomial 38,[0,
    174,
    160],⟨areaIndex (3,4,8),true,(76261/250000)⟩⟩,
    .regular ⟨.polynomial 39,[1,
    51,
    155],⟨areaIndex (3,5,8),true,(320749/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[26,
    171,
    191,
    1,
    189],⟨areaIndex (3,4,7),true,(13799/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,3,4,true⟩,[137,
    82,
    198,
    199,
    217,
    2,
    177],⟨areaIndex (3,4,6),false,(520891/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,4,6),false,(520891/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(13799/100000)⟩,
    ⟨areaIndex (3,5,8),true,(320749/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(76261/250000)⟩,
    ⟨areaIndex (3,8,9),true,(29761/250000)⟩,
    ⟨areaIndex (1,3,8),true,(30307/200000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def bounds : List Endpoint := state19

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage51Coordinates.final_holds S ht hg
  have hs := Context16.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed92 S ht hg hbox hs,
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
  exact h20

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

theorem bound212 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,6,9),true,(5481/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound256 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,6,7),true,(95143/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound280 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,8,9),false,(227183/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound282 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),false,(273201/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound284 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,6,9),true,(98339/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound285 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (7,8,9),false,(241209/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound289 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,2,9),true,(284339/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound313 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,6),true,(32329/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound315 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,2,3),true,(110577/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound338 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,9),true,(6103/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound346 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,5),true,(9577/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound364 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,9),true,(6107/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound366 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,6),true,(37797/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound376 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,9),true,(25317/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound377 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,9),true,(256863/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound378 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,5,9),true,(78161/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound385 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,4),true,(372623/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound388 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),true,(12083/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound394 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,8),true,(7233/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound399 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,8),true,(14979/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound400 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,5,7),true,(26899/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound402 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,5,9),true,(21741/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound407 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,6,8),true,(1097/10000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound423 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,6),true,(731/5000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound424 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,6),true,(32389/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound429 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,2,4),true,(1661/5000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound431 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,2,8),true,(2957/10000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound437 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,5),true,(51267/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound438 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,9),true,(324483/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound445 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,5),true,(94033/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound446 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,9),true,(39071/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound447 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,8,9),true,(32141/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound449 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,4),true,(30907/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound451 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,6,8),true,(157339/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound453 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,5,9),false,(78403/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound454 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,8),true,(343339/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound455 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,8),true,(85571/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound458 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,4,8),true,(78641/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound459 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,5,8),true,(188943/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound464 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (6,7,8),true,(82693/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound465 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,9),true,(158497/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound466 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,7,8),true,(175693/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound471 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,8),true,(43637/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound473 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,7),true,(431633/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound474 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,7),true,(390217/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound475 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,9),true,(187331/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound476 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,8),true,(30307/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound477 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,8,9),true,(29761/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound478 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,8),true,(76261/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound479 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,5,8),true,(320749/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound480 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,7),true,(13799/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound481 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,6),false,(520891/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage51Areas
