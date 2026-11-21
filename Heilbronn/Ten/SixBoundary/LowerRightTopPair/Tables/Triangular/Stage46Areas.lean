module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage45Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage46Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 46 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage46Areas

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

theorem previous45 (hg : AllHold (SFact.Holds W) Context16.given) :
    AllHold (SFact.Holds W) Context16.given := by
  have hn : Context16.given.all (Context16.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(71300511417/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (71300511417/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(409791/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1741 S ht (previous45 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(343041/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1666 S ht (previous45 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(162049/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1622 S ht (previous45 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(321815199269/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (321815199269/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(72987/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1756 S ht (previous45 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(54390055781/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (54390055781/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(170851/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1755 S ht (previous45 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(32369/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1738 S ht (previous45 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(388351/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1751 S ht (previous45 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(350923/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1718 S ht (previous45 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(3479/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1501 S ht (previous45 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(372467/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1743 S ht (previous45 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(89125616277/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (89125616277/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(9989/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1628 S ht (previous45 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(10003/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1744 S ht (previous45 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),false,(55781/62500)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,4) true false [((1),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])] (55781/62500)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(16379/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1670 S ht (previous45 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),false,(29959705339/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,5) true false [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3])] (29959705339/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(14755134339/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (14755134339/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(30239/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1729 S ht (previous45 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(162049/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1631 S ht (previous45 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(41660118071/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (41660118071/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(26919/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1752 S ht (previous45 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(55781/62500)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (55781/62500)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(161529/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1579 S ht (previous45 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),false,(103159421323/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,6) false false [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])] (103159421323/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(249137830179/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,8) false false [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5])] (249137830179/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(256689/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1531 S ht (previous45 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(87059/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1725 S ht (previous45 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(373967/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1720 S ht (previous45 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),false,(23690976749/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,7,9) true false [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9])] (23690976749/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(301237/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1672 S ht (previous45 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),false,(546693/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1732 S ht (previous45 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(9631/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1726 S ht (previous45 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(161973/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1727 S ht (previous45 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(38751812851/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (38751812851/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(115547/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1728 S ht (previous45 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(15689/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1721 S ht (previous45 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(376797/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1722 S ht (previous45 hg)

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(99289/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1598 S ht (previous45 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),false,(425868531763/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,9) true false [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9])] (425868531763/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(137369/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1713 S ht (previous45 hg)

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(152261/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1675 S ht (previous45 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(4066379119/7812500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (4066379119/7812500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(319901/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1676 S ht (previous45 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(72899/125000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (72899/125000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(157041/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1657 S ht (previous45 hg)

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(10967/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1731 S ht (previous45 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(1803/12500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1748 S ht (previous45 hg)

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(158873/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1677 S ht (previous45 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(303392859/390625000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (303392859/390625000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(360451/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1679 S ht (previous45 hg)

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(76107/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1614 S ht (previous45 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(193657/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1734 S ht (previous45 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(157783/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage45Areas.bound1733 S ht (previous45 hg)

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hbox : Box.Holds Stage46Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(157783/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(193657/500000)⟩,
    ⟨areaIndex (5,6,9),true,(76107/500000)⟩,
    ⟨areaIndex (5,6,8),true,(360451/1000000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(303392859/390625000)⟩,
    ⟨areaIndex (4,6,8),true,(158873/500000)⟩,
    ⟨areaIndex (4,6,7),true,(1803/12500)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(10967/100000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,8),true,(157041/1000000)⟩,
    ⟨areaIndex (3,5,8),false,(72899/125000)⟩,
    ⟨areaIndex (3,5,8),true,(319901/1000000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(4066379119/7812500000)⟩,
    ⟨areaIndex (3,4,8),true,(152261/500000)⟩,
    ⟨areaIndex (3,4,7),true,(137369/1000000)⟩,
    ⟨areaIndex (2,7,9),false,(425868531763/1000000000000)⟩,
    ⟨areaIndex (2,7,9),true,(99289/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,8),true,(376797/1000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(15689/50000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(115547/1000000)⟩,
    ⟨areaIndex (2,3,8),false,(38751812851/125000000000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(161973/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(9631/62500)⟩,
    ⟨areaIndex (1,8,9),false,(546693/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(301237/1000000)⟩,
    ⟨areaIndex (1,7,9),false,(23690976749/31250000000)⟩,
    ⟨areaIndex (1,7,9),true,(373967/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(87059/500000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,9),true,(256689/1000000)⟩,
    ⟨areaIndex (1,5,8),false,(249137830179/250000000000)⟩,
    ⟨areaIndex (1,5,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,5,6),false,(103159421323/250000000000)⟩,
    ⟨areaIndex (1,5,6),true,(161529/1000000)⟩,
    ⟨areaIndex (1,4,8),false,(55781/62500)⟩,
    ⟨areaIndex (1,4,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,4,7),true,(26919/62500)⟩,
    ⟨areaIndex (1,4,5),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),false,(41660118071/62500000000)⟩,
    ⟨areaIndex (1,3,9),true,(162049/500000)⟩,
    ⟨areaIndex (1,3,8),true,(30239/200000)⟩,
    ⟨areaIndex (1,3,7),false,(14755134339/31250000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),false,(29959705339/31250000000)⟩,
    ⟨areaIndex (1,3,5),true,(16379/40000)⟩,
    ⟨areaIndex (1,3,4),false,(55781/62500)⟩,
    ⟨areaIndex (1,3,4),true,(10003/25000)⟩,
    ⟨areaIndex (1,2,9),true,(9989/31250)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(89125616277/125000000000)⟩,
    ⟨areaIndex (1,2,4),true,(372467/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(3479/31250)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,8),true,(350923/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(388351/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(32369/200000)⟩,
    ⟨areaIndex (0,4,8),true,(170851/500000)⟩,
    ⟨areaIndex (0,4,7),false,(54390055781/62500000000)⟩,
    ⟨areaIndex (0,4,6),true,(72987/500000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(321815199269/500000000000)⟩,
    ⟨areaIndex (0,3,9),true,(162049/500000)⟩,
    ⟨areaIndex (0,3,8),true,(343041/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(409791/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(71300511417/100000000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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

def relation9 : Relation := .plucker ⟨8,1,3,4,9⟩
def clause9 : Clause := [(relation9.index facts false).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨4,1,5,7,9⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨1,4,6,8,9⟩
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨6,1,5,8,9⟩
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨9,1,5,7,8⟩
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨3,2,4,7,8⟩
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def terms16 : SignedPoly := [((-1),[(3,6,8),
    (2,3,8)]),
    ((1023/1000),[(3,6,8)]),
    ((-1023/1000),[(2,6,8)])]
def clause16 : Clause := [(terms16.index facts).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((1),[(1,2,9),
    (1,3,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,3)])]
def clause17 : Clause := [(terms17.index facts).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause18 : Clause := [(terms18.index facts).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause19 : Clause := [(terms19.index facts).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause20 : Clause := [(terms20.index facts).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause21 : Clause := [(terms21.index facts).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation22 : Relation := .affine (0,3,5,6)
def clause22 : Clause := [(relation22.index facts true).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel)

def relation23 : Relation := .affine (0,3,6,8)
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .affine (0,3,6,9)
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .affine (0,5,8,9)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (0,6,7,8)
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .affine (1,2,4,6)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (1,2,6,9)
def clause28 : Clause := [(relation28.index facts false).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel)

def relation29 : Relation := .affine (1,3,4,6)
def clause29 : Clause := [(relation29.index facts true).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel)

def relation30 : Relation := .affine (1,3,5,6)
def clause30 : Clause := [(relation30.index facts true).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 :=
  UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel)

def relation31 : Relation := .affine (1,3,6,9)
def clause31 : Clause := [(relation31.index facts false).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 :=
  UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel)

def relation32 : Relation := .affine (1,4,6,7)
def clause32 : Clause := [(relation32.index facts true).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 :=
  UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel)

def relation33 : Relation := .affine (1,6,7,9)
def clause33 : Clause := [(relation33.index facts true).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 :=
  UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel)

def relation34 : Relation := .affine (1,6,8,9)
def clause34 : Clause := [(relation34.index facts true).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 :=
  UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel)

def relation35 : Relation := .affine (2,4,8,9)
def clause35 : Clause := [(relation35.index facts false).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 :=
  UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel)

def relation36 : Relation := .affine (2,5,8,9)
def clause36 : Clause := [(relation36.index facts false).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 :=
  UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel)

def relation37 : Relation := .affine (3,4,8,9)
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def relation38 : Relation := .affine (3,5,8,9)
def clause38 : Clause := [(relation38.index facts false).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel)

def relation39 : Relation := .affine (4,6,8,9)
def clause39 : Clause := [(relation39.index facts true).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel)

def relation40 : Relation := .affine (5,6,8,9)
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

def relation41 : Relation := .affine (5,7,8,9)
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .plucker ⟨9,0,3,4,5⟩
def clause42 : Clause := [(relation42.index facts false).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel)

def relation43 : Relation := .plucker ⟨1,5,6,8,9⟩
def clause43 : Clause := [(relation43.index facts false).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel)

def terms44 : SignedPoly := [((1),[(1,7,9),
    (1,8,9)]),
    ((-1023/1000),[(1,7,9)]),
    ((1023/1000),[(1,7,8)])]
def clause44 : Clause := [(terms44.index facts).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation45 : Relation := .affine (0,4,8,9)
def clause45 : Clause := [(relation45.index facts false).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel)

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

def steps0 : List Step := [.regular ⟨.polynomial 0,[47,
    5,
    36],⟨areaIndex (1,4,9),false,(498259/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[44,
    1,
    37],⟨areaIndex (1,5,9),false,(120463/200000)⟩⟩,
    .regular ⟨.polynomial 2,[63,
    21,
    51,
    34,
    56],⟨areaIndex (2,4,7),true,(11189/100000)⟩⟩,
    .regular ⟨.polynomial 3,[67,
    51,
    66,
    56,
    61],⟨areaIndex (1,2,8),true,(149523/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[65,
    15,
    42,
    36,
    24],⟨areaIndex (1,3,7),true,(21123/200000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    5,
    41,
    28,
    48],⟨areaIndex (2,8,9),true,(127851/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[58,
    16,
    48,
    22,
    5],⟨areaIndex (3,5,9),true,(108403/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[55,
    19,
    46,
    25,
    14],⟨areaIndex (1,3,8),true,(151229/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,3,8),true,(151229/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(108403/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(127851/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(21123/200000)⟩,
    ⟨areaIndex (1,2,8),true,(149523/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(11189/100000)⟩,
    ⟨areaIndex (1,5,9),false,(120463/200000)⟩,
    ⟨areaIndex (1,4,9),false,(498259/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[67,
    13,
    56,
    24,
    25],⟨areaIndex (1,4,9),true,(195287/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    14,
    45,
    27,
    56],⟨areaIndex (3,8,9),true,(118541/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[60,
    16,
    59,
    20,
    9],⟨areaIndex (4,5,7),true,(97749/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[59,
    51,
    2,
    52,
    46],⟨areaIndex (1,4,6),true,(37771/250000)⟩⟩,
    .regular ⟨.polynomial 12,[53,
    15,
    52,
    16,
    57],⟨areaIndex (6,8,9),true,(14443/125000)⟩⟩,
    .regular ⟨.polynomial 13,[51,
    13,
    49,
    14,
    11],⟨areaIndex (7,8,9),true,(68327/500000)⟩⟩,
    .regular ⟨.polynomial 14,[48,
    26,
    46,
    32,
    44],⟨areaIndex (3,4,7),true,(68789/500000)⟩⟩,
    .regular ⟨.polynomial 15,[48,
    27,
    47,
    30,
    45],⟨areaIndex (3,5,7),true,(28911/200000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,7),true,(28911/200000)⟩,
    ⟨areaIndex (3,4,7),true,(68789/500000)⟩,
    ⟨areaIndex (7,8,9),true,(68327/500000)⟩,
    ⟨areaIndex (6,8,9),true,(14443/125000)⟩,
    ⟨areaIndex (1,4,6),true,(37771/250000)⟩,
    ⟨areaIndex (4,5,7),true,(97749/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(118541/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(195287/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [29,
    46] ⟨areaIndex (2,6,8),true,(2189/20000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [77,
    68] ⟨areaIndex (1,2,3),true,(111373/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [26,
    35] ⟨areaIndex (3,4,6),true,(78039/500000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [45,
    36] ⟨areaIndex (2,3,4),true,(15413/100000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    34] ⟨areaIndex (3,5,6),true,(30993/200000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [44,
    35] ⟨areaIndex (2,3,5),true,(20249/125000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[104,
    46,
    93,
    103,
    99,
    51,
    15],⟨areaIndex (3,6,9),true,(69079/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[105,
    47,
    94,
    104,
    89,
    45,
    25],⟨areaIndex (6,7,8),true,(16503/100000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (6,7,8),true,(16503/100000)⟩,
    ⟨areaIndex (3,6,9),true,(69079/500000)⟩,
    ⟨areaIndex (2,3,5),true,(20249/125000)⟩,
    ⟨areaIndex (3,5,6),true,(30993/200000)⟩,
    ⟨areaIndex (2,3,4),true,(15413/100000)⟩,
    ⟨areaIndex (3,4,6),true,(78039/500000)⟩,
    ⟨areaIndex (1,2,3),true,(111373/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(2189/20000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[100,
    1,
    91,
    103,
    110,
    6,
    84],⟨areaIndex (1,2,6),true,(128403/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[101,
    2,
    92,
    104,
    108,
    20,
    63],⟨areaIndex (1,6,7),true,(6771/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[99,
    35,
    95,
    100,
    104,
    44,
    38],⟨areaIndex (3,6,8),true,(19631/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[89,
    51,
    73,
    2,
    76,
    24,
    16],⟨areaIndex (4,6,7),true,(144381/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[90,
    52,
    74,
    3,
    66,
    49,
    29],⟨areaIndex (6,7,9),true,(2913/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[85,
    8,
    75,
    84,
    20,
    45,
    39],⟨areaIndex (4,6,9),true,(109533/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[77,
    35,
    66,
    21,
    91,
    27,
    52],⟨areaIndex (2,7,9),true,(159/1600)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[74,
    35,
    72,
    77,
    13,
    9,
    62],⟨areaIndex (2,3,6),true,(106083/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (2,3,6),true,(106083/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(159/1600)⟩,
    ⟨areaIndex (4,6,9),true,(109533/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(2913/20000)⟩,
    ⟨areaIndex (4,6,7),true,(144381/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(19631/125000)⟩,
    ⟨areaIndex (1,6,7),true,(6771/50000)⟩,
    ⟨areaIndex (1,2,6),true,(128403/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[75,
    32,
    68,
    74,
    14,
    10,
    63],⟨areaIndex (2,3,9),true,(115569/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[76,
    33,
    69,
    75,
    90,
    47],⟨areaIndex (3,5,9),false,(78567/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[77,
    34,
    70,
    76,
    29,
    18,
    46],⟨areaIndex (3,7,9),true,(109761/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[72,
    6,
    75,
    9,
    85,
    24,
    45],⟨areaIndex (4,5,6),true,(46791/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[53,
    41,
    26,
    52,
    116,
    111,
    106],⟨areaIndex (0,5,9),true,(101187/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[54,
    42,
    27,
    53,
    94,
    87,
    81],⟨areaIndex (1,5,9),true,(64181/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[55,
    43,
    28,
    54,
    30,
    85],⟨areaIndex (1,8,9),false,(546541/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[56,
    44,
    29,
    55,
    17,
    67,
    62],⟨areaIndex (2,5,9),true,(78017/500000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (2,5,9),true,(78017/500000)⟩,
    ⟨areaIndex (1,8,9),false,(546541/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(64181/250000)⟩,
    ⟨areaIndex (0,5,9),true,(101187/500000)⟩,
    ⟨areaIndex (4,5,6),true,(46791/500000)⟩,
    ⟨areaIndex (3,7,9),true,(109761/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(78567/250000)⟩,
    ⟨areaIndex (2,3,9),true,(115569/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[57,
    45,
    30,
    56,
    8,
    67,
    23],⟨areaIndex (2,6,9),true,(24569/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[58,
    46,
    31,
    57,
    20,
    5,
    45],⟨areaIndex (5,6,9),true,(19029/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[59,
    47,
    32,
    58,
    26,
    31,
    44],⟨areaIndex (5,7,9),true,(3157/20000)⟩⟩,
    .regular ⟨.polynomial 22,[114,
    122,
    22],⟨areaIndex (0,3,5),true,(40981/100000)⟩⟩,
    .regular ⟨.polynomial 23,[123,
    112,
    17],⟨areaIndex (0,3,8),true,(42881/125000)⟩⟩,
    .regular ⟨.polynomial 24,[124,
    112,
    22],⟨areaIndex (0,3,9),true,(162079/500000)⟩⟩,
    .regular ⟨.polynomial 25,[111,
    9,
    46],⟨areaIndex (0,5,8),true,(194187/500000)⟩⟩,
    .regular ⟨.polynomial 26,[116,
    115,
    23],⟨areaIndex (0,7,8),true,(35103/100000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,7,8),true,(35103/100000)⟩,
    ⟨areaIndex (0,5,8),true,(194187/500000)⟩,
    ⟨areaIndex (0,3,9),true,(162079/500000)⟩,
    ⟨areaIndex (0,3,8),true,(42881/125000)⟩,
    ⟨areaIndex (0,3,5),true,(40981/100000)⟩,
    ⟨areaIndex (5,7,9),true,(3157/20000)⟩,
    ⟨areaIndex (5,6,9),true,(19029/125000)⟩,
    ⟨areaIndex (2,6,9),true,(24569/250000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 27,[36,
    23,
    75],⟨areaIndex (1,2,4),true,(372487/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[24,
    89,
    8],⟨areaIndex (1,2,9),true,(319679/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[38,
    105,
    31],⟨areaIndex (1,3,4),true,(200081/500000)⟩⟩,
    .regular ⟨.polynomial 30,[97,
    106,
    30],⟨areaIndex (1,3,5),true,(204747/500000)⟩⟩,
    .regular ⟨.polynomial 31,[107,
    92,
    29],⟨areaIndex (1,3,9),true,(162079/500000)⟩⟩,
    .regular ⟨.polynomial 32,[41,
    27,
    25],⟨areaIndex (1,4,7),true,(86177/200000)⟩⟩,
    .regular ⟨.polynomial 33,[28,
    94,
    25],⟨areaIndex (1,7,9),true,(37407/100000)⟩⟩,
    .regular ⟨.polynomial 34,[96,
    95,
    42],⟨areaIndex (1,8,9),true,(37693/125000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (1,8,9),true,(37693/125000)⟩,
    ⟨areaIndex (1,7,9),true,(37407/100000)⟩,
    ⟨areaIndex (1,4,7),true,(86177/200000)⟩,
    ⟨areaIndex (1,3,9),true,(162079/500000)⟩,
    ⟨areaIndex (1,3,5),true,(204747/500000)⟩,
    ⟨areaIndex (1,3,4),true,(200081/500000)⟩,
    ⟨areaIndex (1,2,9),true,(319679/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(372487/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 35,[50,
    81,
    61],⟨areaIndex (2,4,8),true,(313851/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[51,
    17,
    57],⟨areaIndex (2,5,8),true,(75377/200000)⟩⟩,
    .regular ⟨.polynomial 37,[48,
    74,
    63],⟨areaIndex (3,4,8),true,(304541/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[49,
    52,
    59],⟨areaIndex (3,5,8),true,(39993/125000)⟩⟩,
    .regular ⟨.polynomial 39,[65,
    30,
    47],⟨areaIndex (4,6,8),true,(318077/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[61,
    19,
    48],⟨areaIndex (5,6,8),true,(45097/125000)⟩⟩,
    .regular ⟨.polynomial 41,[62,
    19,
    48],⟨areaIndex (5,7,8),true,(24219/62500)⟩⟩,
    .regular ⟨.polynomial 0,[110,
    68,
    7],⟨areaIndex (1,4,9),false,(15561/31250)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,4,9),false,(15561/31250)⟩,
    ⟨areaIndex (5,7,8),true,(24219/62500)⟩,
    ⟨areaIndex (5,6,8),true,(45097/125000)⟩,
    ⟨areaIndex (4,6,8),true,(318077/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(39993/125000)⟩,
    ⟨areaIndex (3,4,8),true,(304541/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(75377/200000)⟩,
    ⟨areaIndex (2,4,8),true,(313851/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 1,[107,
    64,
    8],⟨areaIndex (1,5,9),false,(75251/125000)⟩⟩,
    .regular ⟨.polynomial 42,[19,
    75,
    28,
    81,
    31],⟨areaIndex (0,4,9),true,(77907/500000)⟩⟩,
    .regular ⟨.polynomial 2,[127,
    51,
    12,
    98,
    120],⟨areaIndex (2,4,7),true,(111967/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[49,
    115,
    18,
    59,
    125],⟨areaIndex (1,2,8),true,(5983/40000)⟩⟩,
    .regular ⟨.polynomial 4,[129,
    33,
    13,
    100,
    88],⟨areaIndex (1,3,7),true,(105657/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    69,
    13,
    11,
    112],⟨areaIndex (2,8,9),true,(127999/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    80,
    32,
    86,
    6],⟨areaIndex (3,5,9),true,(13561/125000)⟩⟩,
    .regular ⟨.polynomial 7,[119,
    83,
    110,
    12,
    78],⟨areaIndex (1,3,8),true,(151233/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (1,3,8),true,(151233/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(13561/125000)⟩,
    ⟨areaIndex (2,8,9),true,(127999/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(105657/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(5983/40000)⟩,
    ⟨areaIndex (2,4,7),true,(111967/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(77907/500000)⟩,
    ⟨areaIndex (1,5,9),false,(75251/125000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 8,[21,
    77,
    120,
    88,
    89],⟨areaIndex (1,4,9),true,(97647/500000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    78,
    17,
    14,
    120],⟨areaIndex (3,8,9),true,(29663/250000)⟩⟩,
    .regular ⟨.polynomial 10,[124,
    80,
    20,
    84,
    10],⟨areaIndex (4,5,7),true,(97843/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[123,
    115,
    2,
    116,
    36],⟨areaIndex (1,4,6),true,(151127/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[120,
    116,
    38,
    117,
    37],⟨areaIndex (1,5,6),true,(8079/50000)⟩⟩,
    .regular ⟨.polynomial 12,[118,
    35,
    117,
    15,
    122],⟨areaIndex (6,8,9),true,(115621/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    78,
    22,
    35,
    13],⟨areaIndex (7,8,9),true,(68427/500000)⟩⟩,
    .regular ⟨.polynomial 14,[59,
    91,
    111,
    20,
    109],⟨areaIndex (3,4,7),true,(68797/500000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (3,4,7),true,(68797/500000)⟩,
    ⟨areaIndex (7,8,9),true,(68427/500000)⟩,
    ⟨areaIndex (6,8,9),true,(115621/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(8079/50000)⟩,
    ⟨areaIndex (1,4,6),true,(151127/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(97843/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(29663/250000)⟩,
    ⟨areaIndex (1,4,9),true,(97647/500000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 15,[58,
    92,
    112,
    20,
    110],⟨areaIndex (3,5,7),true,(72287/500000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [54,
    111] ⟨areaIndex (2,6,8),true,(21891/200000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    133] ⟨areaIndex (1,2,3),true,(111383/1000000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    44] ⟨areaIndex (1,7,8),true,(174221/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    101] ⟨areaIndex (3,4,6),true,(156241/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    102] ⟨areaIndex (2,3,4),true,(30833/200000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    100] ⟨areaIndex (3,5,6),true,(4847/31250)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    101] ⟨areaIndex (2,3,5),true,(16203/100000)⟩]
def state10 : List Endpoint := [⟨areaIndex (2,3,5),true,(16203/100000)⟩,
    ⟨areaIndex (3,5,6),true,(4847/31250)⟩,
    ⟨areaIndex (2,3,4),true,(30833/200000)⟩,
    ⟨areaIndex (3,4,6),true,(156241/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(174221/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(111383/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(21891/200000)⟩,
    ⟨areaIndex (3,5,7),true,(72287/500000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[170,
    112,
    159,
    169,
    42,
    55,
    17],⟨areaIndex (3,6,9),true,(5529/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[171,
    113,
    160,
    170,
    41,
    111,
    26],⟨areaIndex (6,7,8),true,(165069/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[166,
    1,
    157,
    169,
    176,
    7,
    40],⟨areaIndex (1,2,6),true,(128409/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[167,
    2,
    158,
    170,
    174,
    22,
    36],⟨areaIndex (1,6,7),true,(135441/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[165,
    64,
    161,
    166,
    47,
    33,
    104],⟨areaIndex (3,6,8),true,(39273/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[155,
    117,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(144483/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[156,
    118,
    17,
    3,
    39,
    63,
    51],⟨areaIndex (6,7,9),true,(29147/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[151,
    8,
    18,
    150,
    22,
    111,
    105],⟨areaIndex (4,6,9),true,(109549/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (4,6,9),true,(109549/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(29147/200000)⟩,
    ⟨areaIndex (4,6,7),true,(144483/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(39273/250000)⟩,
    ⟨areaIndex (1,6,7),true,(135441/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(128409/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(165069/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(5529/40000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[143,
    101,
    40,
    23,
    157,
    29,
    118],⟨areaIndex (2,7,9),true,(6213/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[140,
    35,
    138,
    20,
    14,
    9,
    128],⟨areaIndex (2,3,6),true,(106097/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[141,
    98,
    42,
    60,
    15,
    10,
    129],⟨areaIndex (2,3,9),true,(115603/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[142,
    99,
    43,
    61,
    47,
    113],⟨areaIndex (3,5,9),false,(314087/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[143,
    100,
    44,
    62,
    31,
    19,
    112],⟨areaIndex (3,7,9),true,(54893/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[138,
    6,
    141,
    9,
    151,
    26,
    111],⟨areaIndex (4,5,6),true,(46797/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    24,
    142,
    143,
    187,
    174,
    36],⟨areaIndex (0,4,6),true,(146007/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    25,
    143,
    144,
    187,
    56,
    66],⟨areaIndex (0,5,6),true,(10117/62500)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,5,6),true,(10117/62500)⟩,
    ⟨areaIndex (0,4,6),true,(146007/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(46797/500000)⟩,
    ⟨areaIndex (3,7,9),true,(54893/500000)⟩,
    ⟨areaIndex (3,5,9),false,(314087/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(115603/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(106097/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(6213/62500)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[121,
    109,
    30,
    120,
    60,
    179,
    57],⟨areaIndex (0,5,9),true,(101191/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[122,
    110,
    31,
    121,
    53,
    155,
    149],⟨areaIndex (1,5,9),true,(32091/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[123,
    111,
    32,
    122,
    34,
    153],⟨areaIndex (1,8,9),false,(27327/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[124,
    112,
    33,
    123,
    19,
    135,
    49],⟨areaIndex (2,5,9),true,(156057/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[125,
    113,
    34,
    124,
    10,
    135,
    26],⟨areaIndex (2,6,9),true,(2457/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[126,
    114,
    35,
    125,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(152323/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[127,
    115,
    36,
    126,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(39487/250000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    190,
    24],⟨areaIndex (0,3,5),true,(51247/125000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,3,5),true,(51247/125000)⟩,
    ⟨areaIndex (5,7,9),true,(39487/250000)⟩,
    ⟨areaIndex (5,6,9),true,(152323/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(2457/25000)⟩,
    ⟨areaIndex (2,5,9),true,(156057/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(27327/50000)⟩,
    ⟨areaIndex (1,5,9),true,(32091/125000)⟩,
    ⟨areaIndex (0,5,9),true,(101191/500000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 23,[191,
    180,
    19],⟨areaIndex (0,3,8),true,(85773/250000)⟩⟩,
    .regular ⟨.polynomial 24,[192,
    180,
    24],⟨areaIndex (0,3,9),true,(12969/40000)⟩⟩,
    .regular ⟨.polynomial 45,[179,
    48,
    119],⟨areaIndex (0,4,8),true,(170907/500000)⟩⟩,
    .regular ⟨.polynomial 25,[180,
    10,
    115],⟨areaIndex (0,5,8),true,(194191/500000)⟩⟩,
    .regular ⟨.polynomial 26,[185,
    184,
    26],⟨areaIndex (0,7,8),true,(351069/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    144],⟨areaIndex (1,2,4),true,(46567/125000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    158,
    9],⟨areaIndex (1,2,9),true,(319689/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    174,
    34],⟨areaIndex (1,3,4),true,(25023/62500)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (1,3,4),true,(25023/62500)⟩,
    ⟨areaIndex (1,2,9),true,(319689/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(46567/125000)⟩,
    ⟨areaIndex (0,7,8),true,(351069/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(194191/500000)⟩,
    ⟨areaIndex (0,4,8),true,(170907/500000)⟩,
    ⟨areaIndex (0,3,9),true,(12969/40000)⟩,
    ⟨areaIndex (0,3,8),true,(85773/250000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 30,[43,
    175,
    33],⟨areaIndex (1,3,5),true,(102421/250000)⟩⟩,
    .regular ⟨.polynomial 31,[176,
    161,
    32],⟨areaIndex (1,3,9),true,(12969/40000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(431051/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    163,
    28],⟨areaIndex (1,7,9),true,(11693/31250)⟩⟩,
    .regular ⟨.polynomial 34,[165,
    164,
    46],⟨areaIndex (1,8,9),true,(301621/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    150,
    130],⟨areaIndex (2,4,8),true,(313999/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    126],⟨areaIndex (2,5,8),true,(11783/31250)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    143,
    132],⟨areaIndex (3,4,8),true,(76163/250000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (3,4,8),true,(76163/250000)⟩,
    ⟨areaIndex (2,5,8),true,(11783/31250)⟩,
    ⟨areaIndex (2,4,8),true,(313999/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(301621/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(11693/31250)⟩,
    ⟨areaIndex (1,4,7),true,(431051/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(12969/40000)⟩,
    ⟨areaIndex (1,3,5),true,(102421/250000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 38,[54,
    57,
    128],⟨areaIndex (3,5,8),true,(16007/50000)⟩⟩,
    .regular ⟨.polynomial 39,[134,
    33,
    51],⟨areaIndex (4,6,8),true,(31817/100000)⟩⟩,
    .regular ⟨.polynomial 40,[130,
    20,
    52],⟨areaIndex (5,6,8),true,(22559/62500)⟩⟩,
    .regular ⟨.polynomial 41,[131,
    20,
    52],⟨areaIndex (5,7,8),true,(193901/500000)⟩⟩,
    .regular ⟨.polynomial 0,[179,
    137,
    7],⟨areaIndex (1,4,9),false,(3983/8000)⟩⟩,
    .regular ⟨.polynomial 1,[176,
    133,
    8],⟨areaIndex (1,5,9),false,(601931/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    144,
    29,
    150,
    34],⟨areaIndex (0,4,9),true,(77963/500000)⟩⟩,
    .regular ⟨.polynomial 2,[196,
    55,
    12,
    167,
    189],⟨areaIndex (2,4,7),true,(112003/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (2,4,7),true,(112003/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(77963/500000)⟩,
    ⟨areaIndex (1,5,9),false,(601931/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(3983/8000)⟩,
    ⟨areaIndex (5,7,8),true,(193901/500000)⟩,
    ⟨areaIndex (5,6,8),true,(22559/62500)⟩,
    ⟨areaIndex (4,6,8),true,(31817/100000)⟩,
    ⟨areaIndex (3,5,8),true,(16007/50000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 3,[53,
    184,
    18,
    64,
    194],⟨areaIndex (1,2,8),true,(149593/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[198,
    36,
    13,
    169,
    157],⟨areaIndex (1,3,7),true,(52843/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    138,
    13,
    11,
    181],⟨areaIndex (2,8,9),true,(128081/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    149,
    33,
    155,
    6],⟨areaIndex (3,5,9),true,(54259/500000)⟩⟩,
    .regular ⟨.polynomial 7,[188,
    152,
    56,
    12,
    147],⟨areaIndex (1,3,8),true,(151299/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    146,
    189,
    157,
    158],⟨areaIndex (1,4,9),true,(195331/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    147,
    17,
    14,
    189],⟨areaIndex (3,8,9),true,(118723/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[193,
    149,
    20,
    153,
    10],⟨areaIndex (4,5,7),true,(97889/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (4,5,7),true,(97889/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(118723/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(195331/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(151299/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(54259/500000)⟩,
    ⟨areaIndex (2,8,9),true,(128081/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(52843/500000)⟩,
    ⟨areaIndex (1,2,8),true,(149593/1000000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 11,[192,
    184,
    2,
    185,
    37],⟨areaIndex (1,4,6),true,(75567/500000)⟩⟩,
    .regular ⟨.polynomial 43,[189,
    185,
    39,
    186,
    38],⟨areaIndex (1,5,6),true,(161581/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[187,
    36,
    186,
    15,
    191],⟨areaIndex (6,8,9),true,(115679/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    147,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(136957/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    160,
    180,
    20,
    178],⟨areaIndex (3,4,7),true,(68819/500000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    161,
    181,
    20,
    179],⟨areaIndex (3,5,7),true,(36161/250000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    180] ⟨areaIndex (2,6,8),true,(54743/500000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    202] ⟨areaIndex (1,2,3),true,(111387/1000000)⟩]
def state18 : List Endpoint := [⟨areaIndex (1,2,3),true,(111387/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(54743/500000)⟩,
    ⟨areaIndex (3,5,7),true,(36161/250000)⟩,
    ⟨areaIndex (3,4,7),true,(68819/500000)⟩,
    ⟨areaIndex (7,8,9),true,(136957/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(115679/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(161581/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(75567/500000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(174271/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    170] ⟨areaIndex (3,4,6),true,(78143/500000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    171] ⟨areaIndex (2,3,4),true,(77119/500000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    169] ⟨areaIndex (3,5,6),true,(19397/125000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    170] ⟨areaIndex (2,3,5),true,(162103/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[239,
    181,
    53,
    238,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(138261/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[240,
    182,
    54,
    239,
    41,
    180,
    26],⟨areaIndex (6,7,8),true,(165113/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[235,
    1,
    226,
    238,
    245,
    7,
    40],⟨areaIndex (1,2,6),true,(128411/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,2,6),true,(128411/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(165113/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(138261/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(162103/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(19397/125000)⟩,
    ⟨areaIndex (2,3,4),true,(77119/500000)⟩,
    ⟨areaIndex (3,4,6),true,(78143/500000)⟩,
    ⟨areaIndex (1,7,8),true,(174271/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[236,
    2,
    227,
    239,
    243,
    22,
    36],⟨areaIndex (1,6,7),true,(6773/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[234,
    67,
    230,
    58,
    48,
    33,
    173],⟨areaIndex (3,6,8),true,(7857/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[224,
    186,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(144543/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[225,
    187,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(14579/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[220,
    8,
    18,
    219,
    22,
    180,
    174],⟨areaIndex (4,6,9),true,(109563/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[212,
    170,
    40,
    23,
    226,
    29,
    187],⟨areaIndex (2,7,9),true,(49711/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[209,
    35,
    207,
    20,
    14,
    9,
    197],⟨areaIndex (2,3,6),true,(26527/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[210,
    167,
    42,
    61,
    15,
    10,
    198],⟨areaIndex (2,3,9),true,(11563/100000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (2,3,9),true,(11563/100000)⟩,
    ⟨areaIndex (2,3,6),true,(26527/250000)⟩,
    ⟨areaIndex (2,7,9),true,(49711/500000)⟩,
    ⟨areaIndex (4,6,9),true,(109563/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(14579/100000)⟩,
    ⟨areaIndex (4,6,7),true,(144543/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(7857/50000)⟩,
    ⟨areaIndex (1,6,7),true,(6773/50000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[211,
    168,
    43,
    62,
    47,
    182],⟨areaIndex (3,5,9),false,(39253/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[212,
    169,
    44,
    63,
    31,
    19,
    181],⟨areaIndex (3,7,9),true,(54907/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[207,
    6,
    210,
    9,
    220,
    26,
    180],⟨areaIndex (4,5,6),true,(93599/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    211,
    212,
    256,
    56,
    36],⟨areaIndex (0,4,6),true,(73023/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    212,
    213,
    256,
    56,
    67],⟨areaIndex (0,5,6),true,(259/1600)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[190,
    178,
    30,
    189,
    61,
    248,
    57],⟨areaIndex (0,5,9),true,(202413/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[191,
    179,
    31,
    190,
    53,
    224,
    218],⟨areaIndex (1,5,9),true,(128381/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[192,
    180,
    32,
    191,
    34,
    222],⟨areaIndex (1,8,9),false,(546529/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (1,8,9),false,(546529/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(128381/500000)⟩,
    ⟨areaIndex (0,5,9),true,(202413/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(259/1600)⟩,
    ⟨areaIndex (0,4,6),true,(73023/500000)⟩,
    ⟨areaIndex (4,5,6),true,(93599/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(54907/500000)⟩,
    ⟨areaIndex (3,5,9),false,(39253/125000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[193,
    181,
    33,
    192,
    19,
    204,
    49],⟨areaIndex (2,5,9),true,(1561/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[194,
    182,
    34,
    193,
    10,
    204,
    26],⟨areaIndex (2,6,9),true,(98287/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[195,
    183,
    35,
    194,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(152369/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[196,
    184,
    36,
    195,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(158043/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    259,
    24],⟨areaIndex (0,3,5),true,(410051/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[260,
    249,
    19],⟨areaIndex (0,3,8),true,(17157/50000)⟩⟩,
    .regular ⟨.polynomial 24,[261,
    249,
    24],⟨areaIndex (0,3,9),true,(324261/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[248,
    48,
    188],⟨areaIndex (0,4,8),true,(170963/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (0,4,8),true,(170963/500000)⟩,
    ⟨areaIndex (0,3,9),true,(324261/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(17157/50000)⟩,
    ⟨areaIndex (0,3,5),true,(410051/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(158043/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(152369/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(98287/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(1561/10000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 25,[249,
    10,
    184],⟨areaIndex (0,5,8),true,(388413/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[254,
    253,
    26],⟨areaIndex (0,7,8),true,(351113/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    213],⟨areaIndex (1,2,4),true,(74509/200000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    227,
    9],⟨areaIndex (1,2,9),true,(159849/500000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    243,
    34],⟨areaIndex (1,3,4),true,(20021/50000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    244,
    33],⟨areaIndex (1,3,5),true,(409757/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[245,
    230,
    32],⟨areaIndex (1,3,9),true,(324261/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(431137/1000000)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,4,7),true,(431137/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(324261/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(409757/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(20021/50000)⟩,
    ⟨areaIndex (1,2,9),true,(159849/500000)⟩,
    ⟨areaIndex (1,2,4),true,(74509/200000)⟩,
    ⟨areaIndex (0,7,8),true,(351113/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(388413/1000000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.polynomial 33,[31,
    232,
    28],⟨areaIndex (1,7,9),true,(1497/4000)⟩⟩,
    .regular ⟨.polynomial 34,[234,
    233,
    46],⟨areaIndex (1,8,9),true,(301679/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    219,
    199],⟨areaIndex (2,4,8),true,(314081/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    195],⟨areaIndex (2,5,8),true,(377181/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    212,
    201],⟨areaIndex (3,4,8),true,(304723/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    197],⟨areaIndex (3,5,8),true,(320241/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[203,
    33,
    51],⟨areaIndex (4,6,8),true,(159121/500000)⟩⟩,
    .regular ⟨.polynomial 40,[199,
    20,
    52],⟨areaIndex (5,6,8),true,(45131/125000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (5,6,8),true,(45131/125000)⟩,
    ⟨areaIndex (4,6,8),true,(159121/500000)⟩,
    ⟨areaIndex (3,5,8),true,(320241/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(304723/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(377181/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(314081/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(301679/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(1497/4000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.polynomial 41,[200,
    20,
    52],⟨areaIndex (5,7,8),true,(97/250)⟩⟩,
    .regular ⟨.polynomial 0,[248,
    206,
    7],⟨areaIndex (1,4,9),false,(497817/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[245,
    202,
    8],⟨areaIndex (1,5,9),false,(601873/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    213,
    29,
    219,
    34],⟨areaIndex (0,4,9),true,(155977/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[265,
    55,
    12,
    236,
    258],⟨areaIndex (2,4,7),true,(28007/250000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    253,
    18,
    64,
    263],⟨areaIndex (1,2,8),true,(1197/8000)⟩⟩,
    .regular ⟨.polynomial 4,[267,
    36,
    13,
    238,
    226],⟨areaIndex (1,3,7),true,(26427/250000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    207,
    13,
    11,
    250],⟨areaIndex (2,8,9),true,(8009/62500)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,8,9),true,(8009/62500)⟩,
    ⟨areaIndex (1,3,7),true,(26427/250000)⟩,
    ⟨areaIndex (1,2,8),true,(1197/8000)⟩,
    ⟨areaIndex (2,4,7),true,(28007/250000)⟩,
    ⟨areaIndex (0,4,9),true,(155977/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(601873/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(497817/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(97/250)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 6,[17,
    218,
    33,
    224,
    6],⟨areaIndex (3,5,9),true,(1696/15625)⟩⟩,
    .regular ⟨.polynomial 7,[257,
    221,
    56,
    12,
    216],⟨areaIndex (1,3,8),true,(75667/500000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    215,
    258,
    226,
    227],⟨areaIndex (1,4,9),true,(9767/50000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    216,
    17,
    14,
    258],⟨areaIndex (3,8,9),true,(11877/100000)⟩⟩,
    .regular ⟨.polynomial 10,[262,
    218,
    20,
    222,
    10],⟨areaIndex (4,5,7),true,(24479/250000)⟩⟩,
    .regular ⟨.polynomial 11,[261,
    253,
    2,
    254,
    37],⟨areaIndex (1,4,6),true,(75569/500000)⟩⟩,
    .regular ⟨.polynomial 43,[258,
    254,
    39,
    255,
    38],⟨areaIndex (1,5,6),true,(16159/100000)⟩⟩,
    .regular ⟨.polynomial 12,[256,
    36,
    255,
    15,
    260],⟨areaIndex (6,8,9),true,(115713/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (6,8,9),true,(115713/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(16159/100000)⟩,
    ⟨areaIndex (1,4,6),true,(75569/500000)⟩,
    ⟨areaIndex (4,5,7),true,(24479/250000)⟩,
    ⟨areaIndex (3,8,9),true,(11877/100000)⟩,
    ⟨areaIndex (1,4,9),true,(9767/50000)⟩,
    ⟨areaIndex (1,3,8),true,(75667/500000)⟩,
    ⟨areaIndex (3,5,9),true,(1696/15625)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 13,[23,
    216,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(34261/250000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    229,
    249,
    20,
    247],⟨areaIndex (3,4,7),true,(137681/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    230,
    250,
    20,
    248],⟨areaIndex (3,5,7),true,(18087/125000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    249] ⟨areaIndex (2,6,8),true,(109519/1000000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    271] ⟨areaIndex (1,2,3),true,(11139/100000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(17431/100000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    239] ⟨areaIndex (3,4,6),true,(78161/500000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    240] ⟨areaIndex (2,3,4),true,(77139/500000)⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,4),true,(77139/500000)⟩,
    ⟨areaIndex (3,4,6),true,(78161/500000)⟩,
    ⟨areaIndex (1,7,8),true,(17431/100000)⟩,
    ⟨areaIndex (1,2,3),true,(11139/100000)⟩,
    ⟨areaIndex (2,6,8),true,(109519/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(18087/125000)⟩,
    ⟨areaIndex (3,4,7),true,(137681/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(34261/250000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    238] ⟨areaIndex (3,5,6),true,(155221/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    239] ⟨areaIndex (2,3,5),true,(162157/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[308,
    250,
    53,
    307,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(138289/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[309,
    251,
    54,
    308,
    41,
    249,
    26],⟨areaIndex (6,7,8),true,(20643/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[304,
    1,
    295,
    307,
    314,
    7,
    40],⟨areaIndex (1,2,6),true,(128413/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[305,
    2,
    296,
    308,
    312,
    22,
    36],⟨areaIndex (1,6,7),true,(67737/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[303,
    67,
    299,
    58,
    48,
    33,
    242],⟨areaIndex (3,6,8),true,(157173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[293,
    255,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(144577/1000000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (4,6,7),true,(144577/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(157173/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(67737/500000)⟩,
    ⟨areaIndex (1,2,6),true,(128413/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(20643/125000)⟩,
    ⟨areaIndex (3,6,9),true,(138289/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(162157/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(155221/1000000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[294,
    256,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(72913/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[289,
    8,
    18,
    288,
    22,
    249,
    243],⟨areaIndex (4,6,9),true,(109569/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[281,
    239,
    40,
    23,
    295,
    29,
    256],⟨areaIndex (2,7,9),true,(99431/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[278,
    35,
    276,
    20,
    14,
    9,
    266],⟨areaIndex (2,3,6),true,(26529/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[279,
    236,
    42,
    61,
    15,
    10,
    267],⟨areaIndex (2,3,9),true,(115651/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[280,
    237,
    43,
    62,
    47,
    251],⟨areaIndex (3,5,9),false,(313983/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[281,
    238,
    44,
    63,
    31,
    19,
    250],⟨areaIndex (3,7,9),true,(21967/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[276,
    6,
    279,
    9,
    289,
    26,
    249],⟨areaIndex (4,5,6),true,(93603/1000000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (4,5,6),true,(93603/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(21967/200000)⟩,
    ⟨areaIndex (3,5,9),false,(313983/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(115651/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(26529/250000)⟩,
    ⟨areaIndex (2,7,9),true,(99431/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(109569/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(72913/500000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    280,
    281,
    325,
    56,
    36],⟨areaIndex (0,4,6),true,(73037/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    281,
    282,
    325,
    56,
    67],⟨areaIndex (0,5,6),true,(161887/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[259,
    247,
    30,
    258,
    61,
    317,
    57],⟨areaIndex (0,5,9),true,(3163/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[260,
    248,
    31,
    259,
    53,
    293,
    287],⟨areaIndex (1,5,9),true,(10271/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[261,
    249,
    32,
    260,
    34,
    291],⟨areaIndex (1,8,9),false,(273261/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[262,
    250,
    33,
    261,
    19,
    273,
    49],⟨areaIndex (2,5,9),true,(39033/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[263,
    251,
    34,
    262,
    10,
    273,
    26],⟨areaIndex (2,6,9),true,(19659/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[264,
    252,
    35,
    263,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(76199/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (5,6,9),true,(76199/500000)⟩,
    ⟨areaIndex (2,6,9),true,(19659/200000)⟩,
    ⟨areaIndex (2,5,9),true,(39033/250000)⟩,
    ⟨areaIndex (1,8,9),false,(273261/500000)⟩,
    ⟨areaIndex (1,5,9),true,(10271/40000)⟩,
    ⟨areaIndex (0,5,9),true,(3163/15625)⟩,
    ⟨areaIndex (0,5,6),true,(161887/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(73037/500000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[265,
    253,
    36,
    264,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(31621/200000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    328,
    24],⟨areaIndex (0,3,5),true,(102527/250000)⟩⟩,
    .regular ⟨.polynomial 23,[329,
    318,
    19],⟨areaIndex (0,3,8),true,(343173/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[330,
    318,
    24],⟨areaIndex (0,3,9),true,(324289/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[317,
    48,
    257],⟨areaIndex (0,4,8),true,(341977/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[318,
    10,
    253],⟨areaIndex (0,5,8),true,(24277/62500)⟩⟩,
    .regular ⟨.polynomial 26,[323,
    322,
    26],⟨areaIndex (0,7,8),true,(43893/125000)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    282],⟨areaIndex (1,2,4),true,(372551/1000000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,2,4),true,(372551/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(43893/125000)⟩,
    ⟨areaIndex (0,5,8),true,(24277/62500)⟩,
    ⟨areaIndex (0,4,8),true,(341977/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324289/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(343173/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(102527/250000)⟩,
    ⟨areaIndex (5,7,9),true,(31621/200000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 28,[27,
    296,
    9],⟨areaIndex (1,2,9),true,(79927/250000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    312,
    34],⟨areaIndex (1,3,4),true,(20023/50000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    313,
    33],⟨areaIndex (1,3,5),true,(409811/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[314,
    299,
    32],⟨areaIndex (1,3,9),true,(324289/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(431189/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    301,
    28],⟨areaIndex (1,7,9),true,(3743/10000)⟩⟩,
    .regular ⟨.polynomial 34,[303,
    302,
    46],⟨areaIndex (1,8,9),true,(301713/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    288,
    268],⟨areaIndex (2,4,8),true,(9817/31250)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,4,8),true,(9817/31250)⟩,
    ⟨areaIndex (1,8,9),true,(301713/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(3743/10000)⟩,
    ⟨areaIndex (1,4,7),true,(431189/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(324289/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(409811/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(20023/50000)⟩,
    ⟨areaIndex (1,2,9),true,(79927/250000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 36,[56,
    18,
    264],⟨areaIndex (2,5,8),true,(94319/250000)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    281,
    270],⟨areaIndex (3,4,8),true,(30477/100000)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    266],⟨areaIndex (3,5,8),true,(160157/500000)⟩⟩,
    .regular ⟨.polynomial 39,[272,
    33,
    51],⟨areaIndex (4,6,8),true,(159141/500000)⟩⟩,
    .regular ⟨.polynomial 40,[268,
    20,
    52],⟨areaIndex (5,6,8),true,(361111/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[269,
    20,
    52],⟨areaIndex (5,7,8),true,(388149/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[317,
    275,
    7],⟨areaIndex (1,4,9),false,(497783/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[314,
    271,
    8],⟨areaIndex (1,5,9),false,(601839/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (1,5,9),false,(601839/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(497783/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(388149/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(361111/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(159141/500000)⟩,
    ⟨areaIndex (3,5,8),true,(160157/500000)⟩,
    ⟨areaIndex (3,4,8),true,(30477/100000)⟩,
    ⟨areaIndex (2,5,8),true,(94319/250000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.polynomial 42,[20,
    282,
    29,
    288,
    34],⟨areaIndex (0,4,9),true,(156011/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[334,
    55,
    12,
    305,
    327],⟨areaIndex (2,4,7),true,(112047/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    322,
    18,
    64,
    332],⟨areaIndex (1,2,8),true,(149643/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[336,
    36,
    13,
    307,
    295],⟨areaIndex (1,3,7),true,(26431/250000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    276,
    13,
    11,
    319],⟨areaIndex (2,8,9),true,(128187/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    287,
    33,
    293,
    6],⟨areaIndex (3,5,9),true,(108559/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[326,
    290,
    56,
    12,
    285],⟨areaIndex (1,3,8),true,(473/3125)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    284,
    327,
    295,
    296],⟨areaIndex (1,4,9),true,(195347/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (1,4,9),true,(195347/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(473/3125)⟩,
    ⟨areaIndex (3,5,9),true,(108559/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(128187/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(26431/250000)⟩,
    ⟨areaIndex (1,2,8),true,(149643/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(112047/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(156011/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.polynomial 9,[1,
    285,
    17,
    14,
    327],⟨areaIndex (3,8,9),true,(118801/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[331,
    287,
    20,
    291,
    10],⟨areaIndex (4,5,7),true,(97933/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[330,
    322,
    2,
    323,
    37],⟨areaIndex (1,4,6),true,(151141/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[327,
    323,
    39,
    324,
    38],⟨areaIndex (1,5,6),true,(80797/500000)⟩⟩,
    .regular ⟨.polynomial 12,[325,
    36,
    324,
    15,
    329],⟨areaIndex (6,8,9),true,(57867/500000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    285,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(1371/10000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    298,
    318,
    20,
    316],⟨areaIndex (3,4,7),true,(137707/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    299,
    319,
    20,
    317],⟨areaIndex (3,5,7),true,(72367/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (3,5,7),true,(72367/500000)⟩,
    ⟨areaIndex (3,4,7),true,(137707/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(1371/10000)⟩,
    ⟨areaIndex (6,8,9),true,(57867/500000)⟩,
    ⟨areaIndex (1,5,6),true,(80797/500000)⟩,
    ⟨areaIndex (1,4,6),true,(151141/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(97933/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(118801/1000000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    318] ⟨areaIndex (2,6,8),true,(54771/500000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    340] ⟨areaIndex (1,2,3),true,(55697/500000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(34867/200000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    308] ⟨areaIndex (3,4,6),true,(156341/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    309] ⟨areaIndex (2,3,4),true,(154309/1000000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    307] ⟨areaIndex (3,5,6),true,(9703/62500)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    308] ⟨areaIndex (2,3,5),true,(81099/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[377,
    319,
    53,
    376,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(138307/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (3,6,9),true,(138307/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(81099/500000)⟩,
    ⟨areaIndex (3,5,6),true,(9703/62500)⟩,
    ⟨areaIndex (2,3,4),true,(154309/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(156341/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(34867/200000)⟩,
    ⟨areaIndex (1,2,3),true,(55697/500000)⟩,
    ⟨areaIndex (2,6,8),true,(54771/500000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[378,
    320,
    54,
    377,
    41,
    318,
    26],⟨areaIndex (6,7,8),true,(10323/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[373,
    1,
    364,
    376,
    383,
    7,
    40],⟨areaIndex (1,2,6),true,(25683/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[374,
    2,
    365,
    377,
    381,
    22,
    36],⟨areaIndex (1,6,7),true,(33871/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[372,
    67,
    368,
    58,
    48,
    33,
    311],⟨areaIndex (3,6,8),true,(157193/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[362,
    324,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(144599/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[363,
    325,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(2917/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[358,
    8,
    18,
    357,
    22,
    318,
    312],⟨areaIndex (4,6,9),true,(109573/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[350,
    308,
    40,
    23,
    364,
    29,
    325],⟨areaIndex (2,7,9),true,(49719/500000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (2,7,9),true,(49719/500000)⟩,
    ⟨areaIndex (4,6,9),true,(109573/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(2917/20000)⟩,
    ⟨areaIndex (4,6,7),true,(144599/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(157193/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(33871/250000)⟩,
    ⟨areaIndex (1,2,6),true,(25683/200000)⟩,
    ⟨areaIndex (6,7,8),true,(10323/62500)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[347,
    35,
    345,
    20,
    14,
    9,
    335],⟨areaIndex (2,3,6),true,(53061/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[348,
    305,
    42,
    61,
    15,
    10,
    336],⟨areaIndex (2,3,9),true,(57833/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[349,
    306,
    43,
    62,
    47,
    320],⟨areaIndex (3,5,9),false,(156979/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[350,
    307,
    44,
    63,
    31,
    19,
    319],⟨areaIndex (3,7,9),true,(2197/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[345,
    6,
    348,
    9,
    358,
    26,
    318],⟨areaIndex (4,5,6),true,(18721/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    349,
    350,
    394,
    56,
    36],⟨areaIndex (0,4,6),true,(14609/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    350,
    351,
    394,
    56,
    67],⟨areaIndex (0,5,6),true,(80947/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[328,
    316,
    30,
    327,
    61,
    386,
    57],⟨areaIndex (0,5,9),true,(40489/200000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (0,5,9),true,(40489/200000)⟩,
    ⟨areaIndex (0,5,6),true,(80947/500000)⟩,
    ⟨areaIndex (0,4,6),true,(14609/100000)⟩,
    ⟨areaIndex (4,5,6),true,(18721/200000)⟩,
    ⟨areaIndex (3,7,9),true,(2197/20000)⟩,
    ⟨areaIndex (3,5,9),false,(156979/500000)⟩,
    ⟨areaIndex (2,3,9),true,(57833/500000)⟩,
    ⟨areaIndex (2,3,6),true,(53061/500000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[329,
    317,
    31,
    328,
    53,
    362,
    356],⟨areaIndex (1,5,9),true,(16049/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[330,
    318,
    32,
    329,
    34,
    360],⟨areaIndex (1,8,9),false,(273259/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[331,
    319,
    33,
    330,
    19,
    342,
    49],⟨areaIndex (2,5,9),true,(156157/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[332,
    320,
    34,
    331,
    10,
    342,
    26],⟨areaIndex (2,6,9),true,(983/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[333,
    321,
    35,
    332,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(30483/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[334,
    322,
    36,
    333,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(158149/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    397,
    24],⟨areaIndex (0,3,5),true,(205071/500000)⟩⟩,
    .regular ⟨.polynomial 23,[398,
    387,
    19],⟨areaIndex (0,3,8),true,(343193/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,3,8),true,(343193/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(205071/500000)⟩,
    ⟨areaIndex (5,7,9),true,(158149/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(30483/200000)⟩,
    ⟨areaIndex (2,6,9),true,(983/10000)⟩,
    ⟨areaIndex (2,5,9),true,(156157/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(273259/500000)⟩,
    ⟨areaIndex (1,5,9),true,(16049/62500)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 24,[399,
    387,
    24],⟨areaIndex (0,3,9),true,(324307/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[386,
    48,
    326],⟨areaIndex (0,4,8),true,(342011/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[387,
    10,
    322],⟨areaIndex (0,5,8),true,(77689/200000)⟩⟩,
    .regular ⟨.polynomial 26,[392,
    391,
    26],⟨areaIndex (0,7,8),true,(5487/15625)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    351],⟨areaIndex (1,2,4),true,(93139/250000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    365,
    9],⟨areaIndex (1,2,9),true,(63943/200000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    381,
    34],⟨areaIndex (1,3,4),true,(200241/500000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    382,
    33],⟨areaIndex (1,3,5),true,(204921/500000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (1,3,5),true,(204921/500000)⟩,
    ⟨areaIndex (1,3,4),true,(200241/500000)⟩,
    ⟨areaIndex (1,2,9),true,(63943/200000)⟩,
    ⟨areaIndex (1,2,4),true,(93139/250000)⟩,
    ⟨areaIndex (0,7,8),true,(5487/15625)⟩,
    ⟨areaIndex (0,5,8),true,(77689/200000)⟩,
    ⟨areaIndex (0,4,8),true,(342011/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324307/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 31,[383,
    368,
    32],⟨areaIndex (1,3,9),true,(324307/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(53903/125000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    370,
    28],⟨areaIndex (1,7,9),true,(187167/500000)⟩⟩,
    .regular ⟨.polynomial 34,[372,
    371,
    46],⟨areaIndex (1,8,9),true,(150867/500000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    357,
    337],⟨areaIndex (2,4,8),true,(314187/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    333],⟨areaIndex (2,5,8),true,(5896/15625)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    350,
    339],⟨areaIndex (3,4,8),true,(304801/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    335],⟨areaIndex (3,5,8),true,(8009/25000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (3,5,8),true,(8009/25000)⟩,
    ⟨areaIndex (3,4,8),true,(304801/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(5896/15625)⟩,
    ⟨areaIndex (2,4,8),true,(314187/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(150867/500000)⟩,
    ⟨areaIndex (1,7,9),true,(187167/500000)⟩,
    ⟨areaIndex (1,4,7),true,(53903/125000)⟩,
    ⟨areaIndex (1,3,9),true,(324307/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 39,[341,
    33,
    51],⟨areaIndex (4,6,8),true,(318307/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[337,
    20,
    52],⟨areaIndex (5,6,8),true,(361149/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[338,
    20,
    52],⟨areaIndex (5,7,8),true,(388249/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[386,
    344,
    7],⟨areaIndex (1,4,9),false,(248881/500000)⟩⟩,
    .regular ⟨.polynomial 1,[383,
    340,
    8],⟨areaIndex (1,5,9),false,(300909/500000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    351,
    29,
    357,
    34],⟨areaIndex (0,4,9),true,(156033/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[403,
    55,
    12,
    374,
    396],⟨areaIndex (2,4,7),true,(112059/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    391,
    18,
    64,
    401],⟨areaIndex (1,2,8),true,(74829/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (1,2,8),true,(74829/500000)⟩,
    ⟨areaIndex (2,4,7),true,(112059/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(156033/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(300909/500000)⟩,
    ⟨areaIndex (1,4,9),false,(248881/500000)⟩,
    ⟨areaIndex (5,7,8),true,(388249/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(361149/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(318307/1000000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.polynomial 4,[405,
    36,
    13,
    376,
    364],⟨areaIndex (1,3,7),true,(52867/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    345,
    13,
    11,
    388],⟨areaIndex (2,8,9),true,(128217/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    356,
    33,
    362,
    6],⟨areaIndex (3,5,9),true,(13571/125000)⟩⟩,
    .regular ⟨.polynomial 7,[395,
    359,
    56,
    12,
    354],⟨areaIndex (1,3,8),true,(151377/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    353,
    396,
    364,
    365],⟨areaIndex (1,4,9),true,(195351/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    354,
    17,
    14,
    396],⟨areaIndex (3,8,9),true,(5941/50000)⟩⟩,
    .regular ⟨.polynomial 10,[400,
    356,
    20,
    360,
    10],⟨areaIndex (4,5,7),true,(12243/125000)⟩⟩,
    .regular ⟨.polynomial 11,[399,
    391,
    2,
    392,
    37],⟨areaIndex (1,4,6),true,(151143/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (1,4,6),true,(151143/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(12243/125000)⟩,
    ⟨areaIndex (3,8,9),true,(5941/50000)⟩,
    ⟨areaIndex (1,4,9),true,(195351/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(151377/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(13571/125000)⟩,
    ⟨areaIndex (2,8,9),true,(128217/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(52867/500000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.polynomial 43,[396,
    392,
    39,
    393,
    38],⟨areaIndex (1,5,6),true,(161597/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[394,
    36,
    393,
    15,
    398],⟨areaIndex (6,8,9),true,(57873/500000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    354,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(137137/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    367,
    387,
    20,
    385],⟨areaIndex (3,4,7),true,(68863/500000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    368,
    388,
    20,
    386],⟨areaIndex (3,5,7),true,(3619/25000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    387] ⟨areaIndex (2,6,8),true,(27389/250000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    409] ⟨areaIndex (1,2,3),true,(27849/250000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(174353/1000000)⟩]
def state44 : List Endpoint := [⟨areaIndex (1,7,8),true,(174353/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(27849/250000)⟩,
    ⟨areaIndex (2,6,8),true,(27389/250000)⟩,
    ⟨areaIndex (3,5,7),true,(3619/25000)⟩,
    ⟨areaIndex (3,4,7),true,(68863/500000)⟩,
    ⟨areaIndex (7,8,9),true,(137137/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(57873/500000)⟩,
    ⟨areaIndex (1,5,6),true,(161597/1000000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    377] ⟨areaIndex (3,4,6),true,(78177/500000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    378] ⟨areaIndex (2,3,4),true,(15433/100000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    376] ⟨areaIndex (3,5,6),true,(31053/200000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    377] ⟨areaIndex (2,3,5),true,(162227/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[446,
    388,
    53,
    445,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(138319/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[447,
    389,
    54,
    446,
    41,
    387,
    26],⟨areaIndex (6,7,8),true,(2581/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[442,
    1,
    433,
    445,
    452,
    7,
    40],⟨areaIndex (1,2,6),true,(4013/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[443,
    2,
    434,
    446,
    450,
    22,
    36],⟨areaIndex (1,6,7),true,(13549/100000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (1,6,7),true,(13549/100000)⟩,
    ⟨areaIndex (1,2,6),true,(4013/31250)⟩,
    ⟨areaIndex (6,7,8),true,(2581/15625)⟩,
    ⟨areaIndex (3,6,9),true,(138319/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(162227/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(31053/200000)⟩,
    ⟨areaIndex (2,3,4),true,(15433/100000)⟩,
    ⟨areaIndex (3,4,6),true,(78177/500000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[441,
    67,
    437,
    58,
    48,
    33,
    380],⟨areaIndex (3,6,8),true,(78603/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[431,
    393,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(72307/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[432,
    394,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(145867/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[427,
    8,
    18,
    426,
    22,
    387,
    381],⟨areaIndex (4,6,9),true,(4383/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[419,
    377,
    40,
    23,
    433,
    29,
    394],⟨areaIndex (2,7,9),true,(99443/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[416,
    35,
    414,
    20,
    14,
    9,
    404],⟨areaIndex (2,3,6),true,(106127/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[417,
    374,
    42,
    61,
    15,
    10,
    405],⟨areaIndex (2,3,9),true,(115677/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[418,
    375,
    43,
    62,
    47,
    389],⟨areaIndex (3,5,9),false,(313943/1000000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,5,9),false,(313943/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(115677/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(106127/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(99443/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(4383/40000)⟩,
    ⟨areaIndex (6,7,9),true,(145867/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(72307/500000)⟩,
    ⟨areaIndex (3,6,8),true,(78603/500000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[419,
    376,
    44,
    63,
    31,
    19,
    388],⟨areaIndex (3,7,9),true,(5493/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[414,
    6,
    417,
    9,
    427,
    26,
    387],⟨areaIndex (4,5,6),true,(46803/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    418,
    419,
    463,
    56,
    36],⟨areaIndex (0,4,6),true,(146099/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    419,
    420,
    463,
    56,
    67],⟨areaIndex (0,5,6),true,(161899/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[397,
    385,
    30,
    396,
    61,
    455,
    57],⟨areaIndex (0,5,9),true,(101227/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[398,
    386,
    31,
    397,
    53,
    431,
    425],⟨areaIndex (1,5,9),true,(25679/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[399,
    387,
    32,
    398,
    34,
    429],⟨areaIndex (1,8,9),false,(109303/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[400,
    388,
    33,
    399,
    19,
    411,
    49],⟨areaIndex (2,5,9),true,(78087/500000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (2,5,9),true,(78087/500000)⟩,
    ⟨areaIndex (1,8,9),false,(109303/200000)⟩,
    ⟨areaIndex (1,5,9),true,(25679/100000)⟩,
    ⟨areaIndex (0,5,9),true,(101227/500000)⟩,
    ⟨areaIndex (0,5,6),true,(161899/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(146099/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(46803/500000)⟩,
    ⟨areaIndex (3,7,9),true,(5493/50000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[401,
    389,
    34,
    400,
    10,
    411,
    26],⟨areaIndex (2,6,9),true,(98303/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[402,
    390,
    35,
    401,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(76213/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[403,
    391,
    36,
    402,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(158179/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    466,
    24],⟨areaIndex (0,3,5),true,(102541/250000)⟩⟩,
    .regular ⟨.polynomial 23,[467,
    456,
    19],⟨areaIndex (0,3,8),true,(171603/500000)⟩⟩,
    .regular ⟨.polynomial 24,[468,
    456,
    24],⟨areaIndex (0,3,9),true,(324319/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[455,
    48,
    395],⟨areaIndex (0,4,8),true,(342033/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[456,
    10,
    391],⟨areaIndex (0,5,8),true,(194227/500000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (0,5,8),true,(194227/500000)⟩,
    ⟨areaIndex (0,4,8),true,(342033/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324319/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(171603/500000)⟩,
    ⟨areaIndex (0,3,5),true,(102541/250000)⟩,
    ⟨areaIndex (5,7,9),true,(158179/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(76213/500000)⟩,
    ⟨areaIndex (2,6,9),true,(98303/1000000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 26,[461,
    460,
    26],⟨areaIndex (0,7,8),true,(21949/62500)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    420],⟨areaIndex (1,2,4),true,(372559/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    434,
    9],⟨areaIndex (1,2,9),true,(319719/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[43,
    450,
    34],⟨areaIndex (1,3,4),true,(400497/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    451,
    33],⟨areaIndex (1,3,5),true,(204931/500000)⟩⟩,
    .regular ⟨.polynomial 31,[452,
    437,
    32],⟨areaIndex (1,3,9),true,(324319/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(431247/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    439,
    28],⟨areaIndex (1,7,9),true,(374357/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (1,7,9),true,(374357/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(431247/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(324319/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(204931/500000)⟩,
    ⟨areaIndex (1,3,4),true,(400497/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(319719/1000000)⟩,
    ⟨areaIndex (1,2,4),true,(372559/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(21949/62500)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 34,[441,
    440,
    46],⟨areaIndex (1,8,9),true,(150873/500000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    426,
    406],⟨areaIndex (2,4,8),true,(314217/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    402],⟨areaIndex (2,5,8),true,(377391/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[53,
    419,
    408],⟨areaIndex (3,4,8),true,(15241/50000)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    404],⟨areaIndex (3,5,8),true,(80097/250000)⟩⟩,
    .regular ⟨.polynomial 39,[410,
    33,
    51],⟨areaIndex (4,6,8),true,(318321/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[406,
    20,
    52],⟨areaIndex (5,6,8),true,(90293/250000)⟩⟩,
    .regular ⟨.polynomial 41,[407,
    20,
    52],⟨areaIndex (5,7,8),true,(97079/250000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (5,7,8),true,(97079/250000)⟩,
    ⟨areaIndex (5,6,8),true,(90293/250000)⟩,
    ⟨areaIndex (4,6,8),true,(318321/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(80097/250000)⟩,
    ⟨areaIndex (3,4,8),true,(15241/50000)⟩,
    ⟨areaIndex (2,5,8),true,(377391/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(314217/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(150873/500000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.polynomial 0,[455,
    413,
    7],⟨areaIndex (1,4,9),false,(1991/4000)⟩⟩,
    .regular ⟨.polynomial 1,[452,
    409,
    8],⟨areaIndex (1,5,9),false,(300903/500000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    420,
    29,
    426,
    34],⟨areaIndex (0,4,9),true,(156047/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[472,
    55,
    12,
    443,
    465],⟨areaIndex (2,4,7),true,(112067/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    460,
    18,
    64,
    470],⟨areaIndex (1,2,8),true,(149667/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[474,
    36,
    13,
    445,
    433],⟨areaIndex (1,3,7),true,(105741/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    414,
    13,
    11,
    457],⟨areaIndex (2,8,9),true,(128237/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    425,
    33,
    431,
    6],⟨areaIndex (3,5,9),true,(54287/500000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (3,5,9),true,(54287/500000)⟩,
    ⟨areaIndex (2,8,9),true,(128237/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(105741/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149667/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(112067/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(156047/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(300903/500000)⟩,
    ⟨areaIndex (1,4,9),false,(1991/4000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 7,[464,
    428,
    56,
    12,
    423],⟨areaIndex (1,3,8),true,(37847/250000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    422,
    465,
    433,
    434],⟨areaIndex (1,4,9),true,(97677/500000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    423,
    17,
    14,
    465],⟨areaIndex (3,8,9),true,(7427/62500)⟩⟩,
    .regular ⟨.polynomial 10,[469,
    425,
    20,
    429,
    10],⟨areaIndex (4,5,7),true,(1959/20000)⟩⟩,
    .regular ⟨.polynomial 11,[468,
    460,
    2,
    461,
    37],⟨areaIndex (1,4,6),true,(18893/125000)⟩⟩,
    .regular ⟨.polynomial 43,[465,
    461,
    39,
    462,
    38],⟨areaIndex (1,5,6),true,(161599/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[463,
    36,
    462,
    15,
    467],⟨areaIndex (6,8,9),true,(57877/500000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    423,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(68581/500000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (7,8,9),true,(68581/500000)⟩,
    ⟨areaIndex (6,8,9),true,(57877/500000)⟩,
    ⟨areaIndex (1,5,6),true,(161599/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(18893/125000)⟩,
    ⟨areaIndex (4,5,7),true,(1959/20000)⟩,
    ⟨areaIndex (3,8,9),true,(7427/62500)⟩,
    ⟨areaIndex (1,4,9),true,(97677/500000)⟩,
    ⟨areaIndex (1,3,8),true,(37847/250000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.regular ⟨.polynomial 14,[62,
    436,
    456,
    20,
    454],⟨areaIndex (3,4,7),true,(68869/500000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    437,
    457,
    20,
    455],⟨areaIndex (3,5,7),true,(144777/1000000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    456] ⟨areaIndex (2,6,8),true,(21913/200000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    478] ⟨areaIndex (1,2,3),true,(111397/1000000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(34873/200000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    446] ⟨areaIndex (3,4,6),true,(156361/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    447] ⟨areaIndex (2,3,4),true,(30869/200000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    445] ⟨areaIndex (3,5,6),true,(6211/40000)⟩]
def state53 : List Endpoint := [⟨areaIndex (3,5,6),true,(6211/40000)⟩,
    ⟨areaIndex (2,3,4),true,(30869/200000)⟩,
    ⟨areaIndex (3,4,6),true,(156361/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(34873/200000)⟩,
    ⟨areaIndex (1,2,3),true,(111397/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(21913/200000)⟩,
    ⟨areaIndex (3,5,7),true,(144777/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(68869/500000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    446] ⟨areaIndex (2,3,5),true,(162247/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[515,
    457,
    53,
    514,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(138327/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[516,
    458,
    54,
    515,
    41,
    456,
    26],⟨areaIndex (6,7,8),true,(33039/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[511,
    1,
    502,
    514,
    521,
    7,
    40],⟨areaIndex (1,2,6),true,(128417/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[512,
    2,
    503,
    515,
    519,
    22,
    36],⟨areaIndex (1,6,7),true,(27099/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[510,
    67,
    506,
    58,
    48,
    33,
    449],⟨areaIndex (3,6,8),true,(31443/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[500,
    462,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(72311/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[501,
    463,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(145879/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (6,7,9),true,(145879/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(72311/500000)⟩,
    ⟨areaIndex (3,6,8),true,(31443/200000)⟩,
    ⟨areaIndex (1,6,7),true,(27099/200000)⟩,
    ⟨areaIndex (1,2,6),true,(128417/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(33039/200000)⟩,
    ⟨areaIndex (3,6,9),true,(138327/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(162247/1000000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[496,
    8,
    18,
    495,
    22,
    456,
    450],⟨areaIndex (4,6,9),true,(109577/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[488,
    446,
    40,
    23,
    502,
    29,
    463],⟨areaIndex (2,7,9),true,(49723/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[485,
    35,
    483,
    20,
    14,
    9,
    473],⟨areaIndex (2,3,6),true,(106129/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[486,
    443,
    42,
    61,
    15,
    10,
    474],⟨areaIndex (2,3,9),true,(28921/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[487,
    444,
    43,
    62,
    47,
    458],⟨areaIndex (3,5,9),false,(156967/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[488,
    445,
    44,
    63,
    31,
    19,
    457],⟨areaIndex (3,7,9),true,(54933/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[483,
    6,
    486,
    9,
    496,
    26,
    456],⟨areaIndex (4,5,6),true,(93607/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[64,
    24,
    487,
    488,
    532,
    56,
    36],⟨areaIndex (0,4,6),true,(73053/500000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (0,4,6),true,(73053/500000)⟩,
    ⟨areaIndex (4,5,6),true,(93607/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(54933/500000)⟩,
    ⟨areaIndex (3,5,9),false,(156967/500000)⟩,
    ⟨areaIndex (2,3,9),true,(28921/250000)⟩,
    ⟨areaIndex (2,3,6),true,(106129/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(49723/500000)⟩,
    ⟨areaIndex (4,6,9),true,(109577/1000000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[65,
    25,
    488,
    489,
    532,
    56,
    67],⟨areaIndex (0,5,6),true,(80951/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[466,
    454,
    30,
    465,
    61,
    524,
    57],⟨areaIndex (0,5,9),true,(202459/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[467,
    455,
    31,
    466,
    53,
    500,
    494],⟨areaIndex (1,5,9),true,(128397/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[468,
    456,
    32,
    467,
    34,
    498],⟨areaIndex (1,8,9),false,(546513/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[469,
    457,
    33,
    468,
    19,
    480,
    49],⟨areaIndex (2,5,9),true,(78093/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[470,
    458,
    34,
    469,
    10,
    480,
    26],⟨areaIndex (2,6,9),true,(19661/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[471,
    459,
    35,
    470,
    22,
    7,
    47],⟨areaIndex (5,6,9),true,(9527/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[472,
    460,
    36,
    471,
    29,
    35,
    47],⟨areaIndex (5,7,9),true,(79099/500000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (5,7,9),true,(79099/500000)⟩,
    ⟨areaIndex (5,6,9),true,(9527/62500)⟩,
    ⟨areaIndex (2,6,9),true,(19661/200000)⟩,
    ⟨areaIndex (2,5,9),true,(78093/500000)⟩,
    ⟨areaIndex (1,8,9),false,(546513/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(128397/500000)⟩,
    ⟨areaIndex (0,5,9),true,(202459/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(80951/500000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 22,[7,
    535,
    24],⟨areaIndex (0,3,5),true,(410177/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[536,
    525,
    19],⟨areaIndex (0,3,8),true,(68643/200000)⟩⟩,
    .regular ⟨.polynomial 24,[537,
    525,
    24],⟨areaIndex (0,3,9),true,(324327/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[524,
    48,
    464],⟨areaIndex (0,4,8),true,(342047/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[525,
    10,
    460],⟨areaIndex (0,5,8),true,(388459/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[530,
    529,
    26],⟨areaIndex (0,7,8),true,(70239/200000)⟩⟩,
    .regular ⟨.polynomial 27,[41,
    26,
    489],⟨areaIndex (1,2,4),true,(372561/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[27,
    503,
    9],⟨areaIndex (1,2,9),true,(159861/500000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (1,2,9),true,(159861/500000)⟩,
    ⟨areaIndex (1,2,4),true,(372561/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(70239/200000)⟩,
    ⟨areaIndex (0,5,8),true,(388459/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(342047/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324327/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(68643/200000)⟩,
    ⟨areaIndex (0,3,5),true,(410177/1000000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 29,[43,
    519,
    34],⟨areaIndex (1,3,4),true,(80101/200000)⟩⟩,
    .regular ⟨.polynomial 30,[43,
    520,
    33],⟨areaIndex (1,3,5),true,(204937/500000)⟩⟩,
    .regular ⟨.polynomial 31,[521,
    506,
    32],⟨areaIndex (1,3,9),true,(324327/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[46,
    30,
    28],⟨areaIndex (1,4,7),true,(431261/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[31,
    508,
    28],⟨areaIndex (1,7,9),true,(187187/500000)⟩⟩,
    .regular ⟨.polynomial 34,[510,
    509,
    46],⟨areaIndex (1,8,9),true,(150877/500000)⟩⟩,
    .regular ⟨.polynomial 35,[55,
    495,
    475],⟨areaIndex (2,4,8),true,(314237/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[56,
    18,
    471],⟨areaIndex (2,5,8),true,(377423/1000000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,5,8),true,(377423/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(314237/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(150877/500000)⟩,
    ⟨areaIndex (1,7,9),true,(187187/500000)⟩,
    ⟨areaIndex (1,4,7),true,(431261/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(324327/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(204937/500000)⟩,
    ⟨areaIndex (1,3,4),true,(80101/200000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 37,[53,
    488,
    477],⟨areaIndex (3,4,8),true,(4763/15625)⟩⟩,
    .regular ⟨.polynomial 38,[54,
    57,
    473],⟨areaIndex (3,5,8),true,(160203/500000)⟩⟩,
    .regular ⟨.polynomial 39,[479,
    33,
    51],⟨areaIndex (4,6,8),true,(318331/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[475,
    20,
    52],⟨areaIndex (5,6,8),true,(180593/500000)⟩⟩,
    .regular ⟨.polynomial 41,[476,
    20,
    52],⟨areaIndex (5,7,8),true,(9709/25000)⟩⟩,
    .regular ⟨.polynomial 0,[524,
    482,
    7],⟨areaIndex (1,4,9),false,(248871/500000)⟩⟩,
    .regular ⟨.polynomial 1,[521,
    478,
    8],⟨areaIndex (1,5,9),false,(300899/500000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    489,
    29,
    495,
    34],⟨areaIndex (0,4,9),true,(31211/200000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (0,4,9),true,(31211/200000)⟩,
    ⟨areaIndex (1,5,9),false,(300899/500000)⟩,
    ⟨areaIndex (1,4,9),false,(248871/500000)⟩,
    ⟨areaIndex (5,7,8),true,(9709/25000)⟩,
    ⟨areaIndex (5,6,8),true,(180593/500000)⟩,
    ⟨areaIndex (4,6,8),true,(318331/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(160203/500000)⟩,
    ⟨areaIndex (3,4,8),true,(4763/15625)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.polynomial 2,[541,
    55,
    12,
    512,
    534],⟨areaIndex (2,4,7),true,(112073/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[53,
    529,
    18,
    64,
    539],⟨areaIndex (1,2,8),true,(149673/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[543,
    36,
    13,
    514,
    502],⟨areaIndex (1,3,7),true,(105747/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    483,
    13,
    11,
    526],⟨areaIndex (2,8,9),true,(513/4000)⟩⟩,
    .regular ⟨.polynomial 6,[17,
    494,
    33,
    500,
    6],⟨areaIndex (3,5,9),true,(54289/500000)⟩⟩,
    .regular ⟨.polynomial 7,[533,
    497,
    56,
    12,
    492],⟨areaIndex (1,3,8),true,(30279/200000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    491,
    534,
    502,
    503],⟨areaIndex (1,4,9),true,(39071/200000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    492,
    17,
    14,
    534],⟨areaIndex (3,8,9),true,(118839/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (3,8,9),true,(118839/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(39071/200000)⟩,
    ⟨areaIndex (1,3,8),true,(30279/200000)⟩,
    ⟨areaIndex (3,5,9),true,(54289/500000)⟩,
    ⟨areaIndex (2,8,9),true,(513/4000)⟩,
    ⟨areaIndex (1,3,7),true,(105747/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(149673/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(112073/1000000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 10,[538,
    494,
    20,
    498,
    10],⟨areaIndex (4,5,7),true,(48977/500000)⟩⟩,
    .regular ⟨.polynomial 11,[537,
    529,
    2,
    530,
    37],⟨areaIndex (1,4,6),true,(30229/200000)⟩⟩,
    .regular ⟨.polynomial 43,[534,
    530,
    39,
    531,
    38],⟨areaIndex (1,5,6),true,(101/625)⟩⟩,
    .regular ⟨.polynomial 12,[532,
    36,
    531,
    15,
    536],⟨areaIndex (6,8,9),true,(57879/500000)⟩⟩,
    .regular ⟨.polynomial 13,[23,
    492,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(68589/500000)⟩⟩,
    .regular ⟨.polynomial 14,[62,
    505,
    525,
    20,
    523],⟨areaIndex (3,4,7),true,(68873/500000)⟩⟩,
    .regular ⟨.polynomial 15,[61,
    506,
    526,
    20,
    524],⟨areaIndex (3,5,7),true,(144789/1000000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [57,
    525] ⟨areaIndex (2,6,8),true,(109571/1000000)⟩]
def state61 : List Endpoint := [⟨areaIndex (2,6,8),true,(109571/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(144789/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(68873/500000)⟩,
    ⟨areaIndex (7,8,9),true,(68589/500000)⟩,
    ⟨areaIndex (6,8,9),true,(57879/500000)⟩,
    ⟨areaIndex (1,5,6),true,(101/625)⟩,
    ⟨areaIndex (1,4,6),true,(30229/200000)⟩,
    ⟨areaIndex (4,5,7),true,(48977/500000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    547] ⟨areaIndex (1,2,3),true,(55699/500000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(174373/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    515] ⟨areaIndex (3,4,6),true,(78183/500000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    516] ⟨areaIndex (2,3,4),true,(30871/200000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    514] ⟨areaIndex (3,5,6),true,(155281/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    515] ⟨areaIndex (2,3,5),true,(162261/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[584,
    526,
    53,
    583,
    43,
    58,
    17],⟨areaIndex (3,6,9),true,(34583/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[585,
    527,
    54,
    584,
    41,
    525,
    26],⟨areaIndex (6,7,8),true,(82601/500000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (6,7,8),true,(82601/500000)⟩,
    ⟨areaIndex (3,6,9),true,(34583/250000)⟩,
    ⟨areaIndex (2,3,5),true,(162261/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(155281/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(30871/200000)⟩,
    ⟨areaIndex (3,4,6),true,(78183/500000)⟩,
    ⟨areaIndex (1,7,8),true,(174373/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(55699/500000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[580,
    1,
    571,
    583,
    590,
    7,
    40],⟨areaIndex (1,2,6),true,(64209/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[581,
    2,
    572,
    584,
    588,
    22,
    36],⟨areaIndex (1,6,7),true,(67749/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[579,
    67,
    575,
    58,
    48,
    33,
    518],⟨areaIndex (3,6,8),true,(7861/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[569,
    531,
    16,
    2,
    39,
    26,
    18],⟨areaIndex (4,6,7),true,(36157/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[570,
    532,
    17,
    3,
    39,
    66,
    52],⟨areaIndex (6,7,9),true,(145887/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[565,
    8,
    18,
    564,
    22,
    525,
    519],⟨areaIndex (4,6,9),true,(54789/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[557,
    515,
    40,
    23,
    571,
    29,
    532],⟨areaIndex (2,7,9),true,(12431/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[554,
    35,
    552,
    20,
    14,
    9,
    542],⟨areaIndex (2,3,6),true,(106131/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,3,6),true,(106131/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(12431/125000)⟩,
    ⟨areaIndex (4,6,9),true,(54789/500000)⟩,
    ⟨areaIndex (6,7,9),true,(145887/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(36157/250000)⟩,
    ⟨areaIndex (3,6,8),true,(7861/50000)⟩,
    ⟨areaIndex (1,6,7),true,(67749/500000)⟩,
    ⟨areaIndex (1,2,6),true,(64209/500000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[555,
    512,
    42,
    61,
    15,
    10,
    543],⟨areaIndex (2,3,9),true,(115689/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[556,
    513,
    43,
    62,
    47,
    527],⟨areaIndex (3,5,9),false,(39241/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[557,
    514,
    44,
    63,
    31,
    19,
    526],⟨areaIndex (3,7,9),true,(109871/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[63,
    23,
    555,
    556,
    600,
    55,
    35],⟨areaIndex (0,4,6),true,(14611/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[64,
    24,
    556,
    557,
    600,
    55,
    66],⟨areaIndex (0,5,6),true,(10119/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[534,
    522,
    29,
    533,
    60,
    592,
    56],⟨areaIndex (0,5,9),true,(202463/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[535,
    523,
    30,
    534,
    52,
    568,
    562],⟨areaIndex (1,5,9),true,(64199/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[536,
    524,
    31,
    535,
    33,
    566],⟨areaIndex (1,8,9),false,(546511/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (1,8,9),false,(546511/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(64199/250000)⟩,
    ⟨areaIndex (0,5,9),true,(202463/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(10119/62500)⟩,
    ⟨areaIndex (0,4,6),true,(14611/100000)⟩,
    ⟨areaIndex (3,7,9),true,(109871/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(39241/125000)⟩,
    ⟨areaIndex (2,3,9),true,(115689/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[537,
    525,
    32,
    536,
    18,
    548,
    48],⟨areaIndex (2,5,9),true,(78097/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[538,
    526,
    33,
    537,
    9,
    548,
    25],⟨areaIndex (2,6,9),true,(98307/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[539,
    527,
    34,
    538,
    21,
    75,
    46],⟨areaIndex (5,6,9),true,(38109/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[540,
    528,
    35,
    539,
    28,
    34,
    46],⟨areaIndex (5,7,9),true,(15821/100000)⟩⟩,
    .regular ⟨.polynomial 22,[7,
    603,
    23],⟨areaIndex (0,3,5),true,(82037/200000)⟩⟩,
    .regular ⟨.polynomial 23,[604,
    593,
    18],⟨areaIndex (0,3,8),true,(17161/50000)⟩⟩,
    .regular ⟨.polynomial 24,[605,
    593,
    23],⟨areaIndex (0,3,9),true,(81083/250000)⟩⟩,
    .regular ⟨.polynomial 45,[592,
    47,
    532],⟨areaIndex (0,4,8),true,(68411/200000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (0,4,8),true,(68411/200000)⟩,
    ⟨areaIndex (0,3,9),true,(81083/250000)⟩,
    ⟨areaIndex (0,3,8),true,(17161/50000)⟩,
    ⟨areaIndex (0,3,5),true,(82037/200000)⟩,
    ⟨areaIndex (5,7,9),true,(15821/100000)⟩,
    ⟨areaIndex (5,6,9),true,(38109/250000)⟩,
    ⟨areaIndex (2,6,9),true,(98307/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(78097/500000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.polynomial 25,[593,
    10,
    528],⟨areaIndex (0,5,8),true,(388463/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[598,
    597,
    25],⟨areaIndex (0,7,8),true,(175601/500000)⟩⟩,
    .regular ⟨.polynomial 27,[40,
    25,
    557],⟨areaIndex (1,2,4),true,(372563/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[26,
    571,
    9],⟨areaIndex (1,2,9),true,(12789/40000)⟩⟩,
    .regular ⟨.polynomial 29,[42,
    587,
    33],⟨areaIndex (1,3,4),true,(400511/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[42,
    588,
    32],⟨areaIndex (1,3,5),true,(409881/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[589,
    574,
    31],⟨areaIndex (1,3,9),true,(81083/250000)⟩⟩,
    .regular ⟨.polynomial 32,[45,
    29,
    27],⟨areaIndex (1,4,7),true,(431271/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (1,4,7),true,(431271/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(81083/250000)⟩,
    ⟨areaIndex (1,3,5),true,(409881/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(400511/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(12789/40000)⟩,
    ⟨areaIndex (1,2,4),true,(372563/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(175601/500000)⟩,
    ⟨areaIndex (0,5,8),true,(388463/1000000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 33,[30,
    576,
    27],⟨areaIndex (1,7,9),true,(74877/200000)⟩⟩,
    .regular ⟨.polynomial 34,[578,
    577,
    45],⟨areaIndex (1,8,9),true,(150879/500000)⟩⟩,
    .regular ⟨.polynomial 35,[54,
    563,
    543],⟨areaIndex (2,4,8),true,(1257/4000)⟩⟩,
    .regular ⟨.polynomial 36,[55,
    18,
    539],⟨areaIndex (2,5,8),true,(94361/250000)⟩⟩,
    .regular ⟨.polynomial 37,[52,
    556,
    545],⟨areaIndex (3,4,8),true,(304839/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[53,
    56,
    541],⟨areaIndex (3,5,8),true,(320417/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[547,
    32,
    50],⟨areaIndex (4,6,8),true,(4974/15625)⟩⟩,
    .regular ⟨.polynomial 40,[543,
    20,
    51],⟨areaIndex (5,6,8),true,(180597/500000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (5,6,8),true,(180597/500000)⟩,
    ⟨areaIndex (4,6,8),true,(4974/15625)⟩,
    ⟨areaIndex (3,5,8),true,(320417/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(304839/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(94361/250000)⟩,
    ⟨areaIndex (2,4,8),true,(1257/4000)⟩,
    ⟨areaIndex (1,8,9),true,(150879/500000)⟩,
    ⟨areaIndex (1,7,9),true,(74877/200000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.polynomial 41,[544,
    20,
    51],⟨areaIndex (5,7,8),true,(97097/250000)⟩⟩,
    .regular ⟨.polynomial 0,[592,
    550,
    7],⟨areaIndex (1,4,9),false,(248869/500000)⟩⟩,
    .regular ⟨.polynomial 1,[589,
    546,
    8],⟨areaIndex (1,5,9),false,(300897/500000)⟩⟩,
    .regular ⟨.polynomial 42,[20,
    557,
    29,
    563,
    33],⟨areaIndex (0,4,9),true,(156061/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[609,
    54,
    12,
    580,
    602],⟨areaIndex (2,4,7),true,(28019/250000)⟩⟩,
    .regular ⟨.polynomial 3,[52,
    597,
    18,
    63,
    607],⟨areaIndex (1,2,8),true,(149677/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[611,
    35,
    13,
    582,
    570],⟨areaIndex (1,3,7),true,(423/4000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    551,
    13,
    11,
    594],⟨areaIndex (2,8,9),true,(128259/1000000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (2,8,9),true,(128259/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(423/4000)⟩,
    ⟨areaIndex (1,2,8),true,(149677/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(28019/250000)⟩,
    ⟨areaIndex (0,4,9),true,(156061/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(300897/500000)⟩,
    ⟨areaIndex (1,4,9),false,(248869/500000)⟩,
    ⟨areaIndex (5,7,8),true,(97097/250000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.polynomial 6,[17,
    562,
    33,
    568,
    6],⟨areaIndex (3,5,9),true,(108581/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[601,
    565,
    55,
    12,
    560],⟨areaIndex (1,3,8),true,(757/5000)⟩⟩,
    .regular ⟨.polynomial 8,[21,
    559,
    602,
    570,
    571],⟨areaIndex (1,4,9),true,(48839/250000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    560,
    17,
    14,
    602],⟨areaIndex (3,8,9),true,(29711/250000)⟩⟩,
    .regular ⟨.polynomial 10,[606,
    562,
    20,
    566,
    10],⟨areaIndex (4,5,7),true,(97957/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[605,
    597,
    2,
    598,
    37],⟨areaIndex (1,4,6),true,(75573/500000)⟩⟩,
    .regular ⟨.polynomial 43,[602,
    598,
    39,
    599,
    38],⟨areaIndex (1,5,6),true,(161601/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[600,
    36,
    599,
    15,
    604],⟨areaIndex (6,8,9),true,(115761/1000000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (6,8,9),true,(115761/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(161601/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(75573/500000)⟩,
    ⟨areaIndex (4,5,7),true,(97957/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(29711/250000)⟩,
    ⟨areaIndex (1,4,9),true,(48839/250000)⟩,
    ⟨areaIndex (1,3,8),true,(757/5000)⟩,
    ⟨areaIndex (3,5,9),true,(108581/1000000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.polynomial 13,[23,
    560,
    22,
    36,
    13],⟨areaIndex (7,8,9),true,(34297/250000)⟩⟩,
    .regular ⟨.polynomial 14,[61,
    573,
    593,
    20,
    591],⟨areaIndex (3,4,7),true,(137751/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[60,
    574,
    594,
    20,
    592],⟨areaIndex (3,5,7),true,(36199/250000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [56,
    593] ⟨areaIndex (2,6,8),true,(4383/40000)⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [32,
    615] ⟨areaIndex (1,2,3),true,(111399/1000000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [28,
    45] ⟨areaIndex (1,7,8),true,(174379/1000000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [23,
    583] ⟨areaIndex (3,4,6),true,(9773/62500)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [28,
    584] ⟨areaIndex (2,3,4),true,(154361/1000000)⟩]
def state70 : List Endpoint := [⟨areaIndex (2,3,4),true,(154361/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(9773/62500)⟩,
    ⟨areaIndex (1,7,8),true,(174379/1000000)⟩,
    ⟨areaIndex (1,2,3),true,(111399/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(4383/40000)⟩,
    ⟨areaIndex (3,5,7),true,(36199/250000)⟩,
    ⟨areaIndex (3,4,7),true,(137751/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(34297/250000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [24,
    582] ⟨areaIndex (3,5,6),true,(38821/250000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [29,
    583] ⟨areaIndex (2,3,5),true,(16227/100000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[652,
    594,
    53,
    651,
    43,
    57,
    17],⟨areaIndex (3,6,9),true,(4323/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[653,
    595,
    54,
    652,
    41,
    593,
    26],⟨areaIndex (6,7,8),true,(82603/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[648,
    1,
    639,
    651,
    655,
    21,
    35],⟨areaIndex (1,6,7),true,(271/2000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[646,
    65,
    642,
    57,
    47,
    32,
    585],⟨areaIndex (3,6,8),true,(157223/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[636,
    598,
    15,
    69,
    38,
    25,
    17],⟨areaIndex (4,6,7),true,(18079/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[637,
    599,
    16,
    70,
    38,
    64,
    51],⟨areaIndex (6,7,9),true,(36473/250000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (6,7,9),true,(36473/250000)⟩,
    ⟨areaIndex (4,6,7),true,(18079/125000)⟩,
    ⟨areaIndex (3,6,8),true,(157223/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(271/2000)⟩,
    ⟨areaIndex (6,7,8),true,(82603/500000)⟩,
    ⟨areaIndex (3,6,9),true,(4323/31250)⟩,
    ⟨areaIndex (2,3,5),true,(16227/100000)⟩,
    ⟨areaIndex (3,5,6),true,(38821/250000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[623,
    581,
    38,
    21,
    637,
    27,
    598],⟨areaIndex (2,7,9),true,(99449/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[620,
    33,
    618,
    18,
    12,
    7,
    608],⟨areaIndex (2,3,6),true,(106133/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[621,
    578,
    40,
    59,
    13,
    8,
    609],⟨areaIndex (2,3,9),true,(28923/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[622,
    579,
    41,
    60,
    45,
    593],⟨areaIndex (3,5,9),false,(12557/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[623,
    580,
    42,
    61,
    29,
    17,
    592],⟨areaIndex (3,7,9),true,(109873/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,7,9),6,4,5,false⟩,[618,
    5,
    621,
    8,
    631,
    24,
    591],⟨areaIndex (4,5,6),true,(11701/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[62,
    22,
    622,
    623,
    667,
    54,
    34],⟨areaIndex (0,4,6),true,(2283/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[63,
    23,
    623,
    624,
    667,
    54,
    65],⟨areaIndex (0,5,6),true,(80953/500000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (0,5,6),true,(80953/500000)⟩,
    ⟨areaIndex (0,4,6),true,(2283/15625)⟩,
    ⟨areaIndex (4,5,6),true,(11701/125000)⟩,
    ⟨areaIndex (3,7,9),true,(109873/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(12557/40000)⟩,
    ⟨areaIndex (2,3,9),true,(28923/250000)⟩,
    ⟨areaIndex (2,3,6),true,(106133/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(99449/1000000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[601,
    589,
    28,
    600,
    59,
    659,
    55],⟨areaIndex (0,5,9),true,(40493/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[602,
    590,
    29,
    601,
    51,
    635,
    629],⟨areaIndex (1,5,9),true,(256797/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[603,
    591,
    30,
    602,
    16,
    614,
    46],⟨areaIndex (2,5,9),true,(781/5000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[604,
    592,
    31,
    603,
    9,
    614,
    23],⟨areaIndex (2,6,9),true,(24577/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[605,
    593,
    32,
    604,
    19,
    6,
    44],⟨areaIndex (5,6,9),true,(152439/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[606,
    594,
    33,
    605,
    26,
    32,
    44],⟨areaIndex (5,7,9),true,(79109/500000)⟩⟩,
    .regular ⟨.polynomial 22,[6,
    669,
    21],⟨areaIndex (0,3,5),true,(41019/100000)⟩⟩,
    .regular ⟨.polynomial 23,[670,
    659,
    17],⟨areaIndex (0,3,8),true,(343223/1000000)⟩⟩]
def state73 : List Endpoint := [⟨areaIndex (0,3,8),true,(343223/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(41019/100000)⟩,
    ⟨areaIndex (5,7,9),true,(79109/500000)⟩,
    ⟨areaIndex (5,6,9),true,(152439/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(24577/250000)⟩,
    ⟨areaIndex (2,5,9),true,(781/5000)⟩,
    ⟨areaIndex (1,5,9),true,(256797/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(40493/200000)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.polynomial 24,[671,
    659,
    21],⟨areaIndex (0,3,9),true,(20271/62500)⟩⟩,
    .regular ⟨.polynomial 45,[658,
    45,
    598],⟨areaIndex (0,4,8),true,(342061/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[659,
    9,
    594],⟨areaIndex (0,5,8),true,(77693/200000)⟩⟩,
    .regular ⟨.polynomial 26,[664,
    663,
    23],⟨areaIndex (0,7,8),true,(175603/500000)⟩⟩,
    .regular ⟨.polynomial 27,[38,
    91,
    623],⟨areaIndex (1,2,4),true,(93141/250000)⟩⟩,
    .regular ⟨.polynomial 28,[92,
    637,
    9],⟨areaIndex (1,2,9),true,(159863/500000)⟩⟩,
    .regular ⟨.polynomial 29,[40,
    653,
    31],⟨areaIndex (1,3,4),true,(200257/500000)⟩⟩,
    .regular ⟨.polynomial 30,[40,
    654,
    30],⟨areaIndex (1,3,5),true,(81977/200000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (1,3,5),true,(81977/200000)⟩,
    ⟨areaIndex (1,3,4),true,(200257/500000)⟩,
    ⟨areaIndex (1,2,9),true,(159863/500000)⟩,
    ⟨areaIndex (1,2,4),true,(93141/250000)⟩,
    ⟨areaIndex (0,7,8),true,(175603/500000)⟩,
    ⟨areaIndex (0,5,8),true,(77693/200000)⟩,
    ⟨areaIndex (0,4,8),true,(342061/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(20271/62500)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step := [.regular ⟨.polynomial 31,[655,
    640,
    29],⟨areaIndex (1,3,9),true,(20271/62500)⟩⟩,
    .regular ⟨.polynomial 32,[43,
    28,
    26],⟨areaIndex (1,4,7),true,(215639/500000)⟩⟩,
    .regular ⟨.polynomial 33,[29,
    642,
    26],⟨areaIndex (1,7,9),true,(46799/125000)⟩⟩,
    .regular ⟨.polynomial 34,[644,
    643,
    43],⟨areaIndex (1,8,9),true,(301761/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[52,
    629,
    609],⟨areaIndex (2,4,8),true,(314259/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[53,
    18,
    605],⟨areaIndex (2,5,8),true,(377459/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[50,
    622,
    611],⟨areaIndex (3,4,8),true,(76211/250000)⟩⟩,
    .regular ⟨.polynomial 38,[51,
    54,
    607],⟨areaIndex (3,5,8),true,(12817/40000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (3,5,8),true,(12817/40000)⟩,
    ⟨areaIndex (3,4,8),true,(76211/250000)⟩,
    ⟨areaIndex (2,5,8),true,(377459/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(314259/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(301761/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(46799/125000)⟩,
    ⟨areaIndex (1,4,7),true,(215639/500000)⟩,
    ⟨areaIndex (1,3,9),true,(20271/62500)⟩] ++ state74
theorem checked75 : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step := [.regular ⟨.polynomial 40,[608,
    19,
    48],⟨areaIndex (5,6,8),true,(903/2500)⟩⟩,
    .regular ⟨.polynomial 41,[609,
    19,
    48],⟨areaIndex (5,7,8),true,(194203/500000)⟩⟩,
    .regular ⟨.polynomial 0,[657,
    615,
    6],⟨areaIndex (1,4,9),false,(99547/200000)⟩⟩,
    .regular ⟨.polynomial 1,[654,
    611,
    7],⟨areaIndex (1,5,9),false,(601791/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[19,
    622,
    27,
    628,
    32],⟨areaIndex (0,4,9),true,(4877/31250)⟩⟩,
    .regular ⟨.polynomial 2,[674,
    51,
    11,
    645,
    667],⟨areaIndex (2,4,7),true,(56039/500000)⟩⟩,
    .regular ⟨.polynomial 3,[49,
    662,
    17,
    60,
    672],⟨areaIndex (1,2,8),true,(1871/12500)⟩⟩,
    .regular ⟨.polynomial 4,[676,
    34,
    12,
    647,
    635],⟨areaIndex (1,3,7),true,(13219/125000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (1,3,7),true,(13219/125000)⟩,
    ⟨areaIndex (1,2,8),true,(1871/12500)⟩,
    ⟨areaIndex (2,4,7),true,(56039/500000)⟩,
    ⟨areaIndex (0,4,9),true,(4877/31250)⟩,
    ⟨areaIndex (1,5,9),false,(601791/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(99547/200000)⟩,
    ⟨areaIndex (5,7,8),true,(194203/500000)⟩,
    ⟨areaIndex (5,6,8),true,(903/2500)⟩] ++ state75
theorem checked76 : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step := [.regular ⟨.polynomial 5,[1,
    616,
    12,
    10,
    659],⟨areaIndex (2,8,9),true,(16033/125000)⟩⟩,
    .regular ⟨.polynomial 6,[16,
    627,
    31,
    633,
    6],⟨areaIndex (3,5,9),true,(54291/500000)⟩⟩,
    .regular ⟨.polynomial 7,[666,
    630,
    52,
    11,
    625],⟨areaIndex (1,3,8),true,(37851/250000)⟩⟩,
    .regular ⟨.polynomial 8,[20,
    624,
    667,
    635,
    636],⟨areaIndex (1,4,9),true,(195357/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[1,
    625,
    16,
    13,
    667],⟨areaIndex (3,8,9),true,(118847/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[671,
    627,
    19,
    631,
    10],⟨areaIndex (4,5,7),true,(97959/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[663,
    33,
    662,
    13,
    667],⟨areaIndex (6,8,9),true,(115763/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[20,
    623,
    19,
    33,
    11],⟨areaIndex (7,8,9),true,(68597/500000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (7,8,9),true,(68597/500000)⟩,
    ⟨areaIndex (6,8,9),true,(115763/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(97959/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(118847/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(195357/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(37851/250000)⟩,
    ⟨areaIndex (3,5,9),true,(54291/500000)⟩,
    ⟨areaIndex (2,8,9),true,(16033/125000)⟩] ++ state76
theorem checked77 : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step := [.regular ⟨.polynomial 14,[56,
    636,
    656,
    17,
    654],⟨areaIndex (3,4,7),true,(27551/200000)⟩⟩,
    .regular ⟨.polynomial 15,[55,
    637,
    657,
    17,
    655],⟨areaIndex (3,5,7),true,(144801/1000000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [28,
    677] ⟨areaIndex (1,2,3),true,(557/5000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [24,
    107] ⟨areaIndex (1,7,8),true,(87191/500000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [23,
    645] ⟨areaIndex (2,3,4),true,(30873/200000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [20,
    643] ⟨areaIndex (3,5,6),true,(155287/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [24,
    644] ⟨areaIndex (2,3,5),true,(162277/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[713,
    655,
    47,
    712,
    38,
    52,
    13],⟨areaIndex (3,6,9),true,(69169/500000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (3,6,9),true,(69169/500000)⟩,
    ⟨areaIndex (2,3,5),true,(162277/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(155287/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(30873/200000)⟩,
    ⟨areaIndex (1,7,8),true,(87191/500000)⟩,
    ⟨areaIndex (1,2,3),true,(557/5000)⟩,
    ⟨areaIndex (3,5,7),true,(144801/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(27551/200000)⟩] ++ state77
theorem checked78 : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[714,
    656,
    48,
    713,
    36,
    654,
    22],⟨areaIndex (6,7,8),true,(165209/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[709,
    1,
    700,
    712,
    716,
    17,
    30],⟨areaIndex (1,6,7),true,(135501/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[707,
    59,
    703,
    51,
    42,
    27,
    646],⟨areaIndex (3,6,8),true,(6289/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[697,
    659,
    76,
    130,
    33,
    21,
    13],⟨areaIndex (4,6,7),true,(28927/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[698,
    660,
    77,
    131,
    33,
    59,
    46],⟨areaIndex (6,7,9),true,(29179/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,5),6,4,9,true⟩,[693,
    7,
    78,
    692,
    17,
    653,
    647],⟨areaIndex (4,6,9),true,(109579/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[685,
    643,
    34,
    18,
    699,
    24,
    660],⟨areaIndex (2,7,9),true,(1989/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,3,false⟩,[682,
    30,
    680,
    80,
    12,
    8,
    670],⟨areaIndex (2,3,6),true,(53067/500000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (2,3,6),true,(53067/500000)⟩,
    ⟨areaIndex (2,7,9),true,(1989/20000)⟩,
    ⟨areaIndex (4,6,9),true,(109579/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(29179/200000)⟩,
    ⟨areaIndex (4,6,7),true,(28927/200000)⟩,
    ⟨areaIndex (3,6,8),true,(6289/40000)⟩,
    ⟨areaIndex (1,6,7),true,(135501/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(165209/1000000)⟩] ++ state78
theorem checked79 : replayFast facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[683,
    640,
    36,
    54,
    13,
    9,
    671],⟨areaIndex (2,3,9),true,(57847/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[684,
    641,
    37,
    55,
    41,
    655],⟨areaIndex (3,5,9),false,(313923/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[685,
    642,
    38,
    56,
    26,
    16,
    654],⟨areaIndex (3,7,9),true,(879/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[123,
    20,
    683,
    684,
    728,
    49,
    30],⟨areaIndex (0,4,6),true,(73057/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[124,
    21,
    684,
    685,
    728,
    49,
    59],⟨areaIndex (0,5,6),true,(161907/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[662,
    650,
    24,
    661,
    54,
    720,
    50],⟨areaIndex (0,5,9),true,(101233/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[663,
    651,
    25,
    662,
    46,
    696,
    690],⟨areaIndex (1,5,9),true,(128399/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[664,
    652,
    26,
    663,
    28,
    694],⟨areaIndex (1,8,9),false,(54651/100000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (1,8,9),false,(54651/100000)⟩,
    ⟨areaIndex (1,5,9),true,(128399/500000)⟩,
    ⟨areaIndex (0,5,9),true,(101233/500000)⟩,
    ⟨areaIndex (0,5,6),true,(161907/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(73057/500000)⟩,
    ⟨areaIndex (3,7,9),true,(879/8000)⟩,
    ⟨areaIndex (3,5,9),false,(313923/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(57847/500000)⟩] ++ state79
theorem checked80 : replayFast facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[665,
    653,
    27,
    664,
    17,
    676,
    42],⟨areaIndex (2,5,9),true,(156203/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[666,
    654,
    28,
    665,
    19,
    67,
    40],⟨areaIndex (5,6,9),true,(3811/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[667,
    655,
    29,
    666,
    24,
    28,
    40],⟨areaIndex (5,7,9),true,(9889/62500)⟩⟩,
    .regular ⟨.polynomial 22,[6,
    730,
    21],⟨areaIndex (0,3,5),true,(205097/500000)⟩⟩,
    .regular ⟨.polynomial 23,[731,
    720,
    17],⟨areaIndex (0,3,8),true,(13729/40000)⟩⟩,
    .regular ⟨.polynomial 24,[732,
    720,
    21],⟨areaIndex (0,3,9),true,(162169/500000)⟩⟩,
    .regular ⟨.polynomial 45,[719,
    41,
    659],⟨areaIndex (0,4,8),true,(21379/62500)⟩⟩,
    .regular ⟨.polynomial 25,[720,
    9,
    655],⟨areaIndex (0,5,8),true,(194233/500000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (0,5,8),true,(194233/500000)⟩,
    ⟨areaIndex (0,4,8),true,(21379/62500)⟩,
    ⟨areaIndex (0,3,9),true,(162169/500000)⟩,
    ⟨areaIndex (0,3,8),true,(13729/40000)⟩,
    ⟨areaIndex (0,3,5),true,(205097/500000)⟩,
    ⟨areaIndex (5,7,9),true,(9889/62500)⟩,
    ⟨areaIndex (5,6,9),true,(3811/25000)⟩,
    ⟨areaIndex (2,5,9),true,(156203/1000000)⟩] ++ state80
theorem checked81 : replayFast facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step := [.regular ⟨.polynomial 26,[725,
    724,
    23],⟨areaIndex (0,7,8),true,(351209/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[98,
    712,
    27],⟨areaIndex (1,3,5),true,(12809/31250)⟩⟩,
    .regular ⟨.polynomial 31,[713,
    698,
    26],⟨areaIndex (1,3,9),true,(162169/500000)⟩⟩,
    .regular ⟨.polynomial 32,[101,
    25,
    23],⟨areaIndex (1,4,7),true,(215641/500000)⟩⟩,
    .regular ⟨.polynomial 33,[26,
    700,
    23],⟨areaIndex (1,7,9),true,(93599/250000)⟩⟩,
    .regular ⟨.polynomial 34,[702,
    701,
    38],⟨areaIndex (1,8,9),true,(301763/1000000)⟩⟩,
    .regular ⟨.polynomial 36,[45,
    13,
    662],⟨areaIndex (2,5,8),true,(377467/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[42,
    679,
    668],⟨areaIndex (3,4,8),true,(304847/1000000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (3,4,8),true,(304847/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(377467/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(301763/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(93599/250000)⟩,
    ⟨areaIndex (1,4,7),true,(215641/500000)⟩,
    ⟨areaIndex (1,3,9),true,(162169/500000)⟩,
    ⟨areaIndex (1,3,5),true,(12809/31250)⟩,
    ⟨areaIndex (0,7,8),true,(351209/1000000)⟩] ++ state81
theorem checked82 : replayFast facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step := [.regular ⟨.polynomial 38,[43,
    46,
    664],⟨areaIndex (3,5,8),true,(320429/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[665,
    15,
    42],⟨areaIndex (5,6,8),true,(361203/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[666,
    15,
    42],⟨areaIndex (5,7,8),true,(194209/500000)⟩⟩,
    .regular ⟨.polynomial 0,[714,
    672,
    5],⟨areaIndex (1,4,9),false,(497733/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[711,
    668,
    6],⟨areaIndex (1,5,9),false,(601789/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[15,
    679,
    23,
    685,
    27],⟨areaIndex (0,4,9),true,(78033/500000)⟩⟩,
    .regular ⟨.polynomial 2,[731,
    45,
    10,
    702,
    724],⟨areaIndex (2,4,7),true,(1401/12500)⟩⟩,
    .regular ⟨.polynomial 3,[44,
    719,
    74,
    52,
    729],⟨areaIndex (1,2,8),true,(74841/500000)⟩⟩]
def state83 : List Endpoint := [⟨areaIndex (1,2,8),true,(74841/500000)⟩,
    ⟨areaIndex (2,4,7),true,(1401/12500)⟩,
    ⟨areaIndex (0,4,9),true,(78033/500000)⟩,
    ⟨areaIndex (1,5,9),false,(601789/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(497733/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(194209/500000)⟩,
    ⟨areaIndex (5,6,8),true,(361203/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(320429/1000000)⟩] ++ state82
theorem checked83 : replayFast facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step := [.regular ⟨.polynomial 4,[733,
    29,
    11,
    704,
    692],⟨areaIndex (1,3,7),true,(105753/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    673,
    11,
    10,
    716],⟨areaIndex (2,8,9),true,(32067/250000)⟩⟩,
    .regular ⟨.polynomial 6,[15,
    684,
    27,
    690,
    6],⟨areaIndex (3,5,9),true,(108583/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[723,
    687,
    47,
    11,
    682],⟨areaIndex (1,3,8),true,(75703/500000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    681,
    14,
    12,
    723],⟨areaIndex (3,8,9),true,(118849/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[727,
    683,
    17,
    687,
    9],⟨areaIndex (4,5,7),true,(2449/25000)⟩⟩,
    .regular ⟨.polynomial 43,[722,
    718,
    31,
    719,
    30],⟨areaIndex (1,5,6),true,(80801/500000)⟩⟩,
    .regular ⟨.polynomial 12,[720,
    29,
    719,
    13,
    724],⟨areaIndex (6,8,9),true,(28941/250000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (6,8,9),true,(28941/250000)⟩,
    ⟨areaIndex (1,5,6),true,(80801/500000)⟩,
    ⟨areaIndex (4,5,7),true,(2449/25000)⟩,
    ⟨areaIndex (3,8,9),true,(118849/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(75703/500000)⟩,
    ⟨areaIndex (3,5,9),true,(108583/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(32067/250000)⟩,
    ⟨areaIndex (1,3,7),true,(105753/1000000)⟩] ++ state83
theorem checked84 : replayFast facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step := [.regular ⟨.polynomial 13,[19,
    680,
    18,
    29,
    11],⟨areaIndex (7,8,9),true,(137199/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[52,
    693,
    713,
    17,
    711],⟨areaIndex (3,4,7),true,(137757/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[51,
    694,
    714,
    17,
    712],⟨areaIndex (3,5,7),true,(28961/200000)⟩⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [22,
    35] ⟨areaIndex (1,7,8),true,(34877/200000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [18,
    698] ⟨areaIndex (3,5,6),true,(19411/125000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [22,
    699] ⟨areaIndex (2,3,5),true,(4057/25000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[768,
    710,
    41,
    767,
    32,
    45,
    11],⟨areaIndex (3,6,9),true,(138339/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[769,
    711,
    42,
    768,
    30,
    709,
    20],⟨areaIndex (6,7,8),true,(165211/1000000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (6,7,8),true,(165211/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(138339/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(4057/25000)⟩,
    ⟨areaIndex (3,5,6),true,(19411/125000)⟩,
    ⟨areaIndex (1,7,8),true,(34877/200000)⟩,
    ⟨areaIndex (3,5,7),true,(28961/200000)⟩,
    ⟨areaIndex (3,4,7),true,(137757/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(137199/1000000)⟩] ++ state84
theorem checked85 : replayFast facts clauses state84 steps85 = some state85 := by decide +kernel

def steps86 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[764,
    1,
    755,
    767,
    771,
    15,
    27],⟨areaIndex (1,6,7),true,(67751/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[762,
    53,
    758,
    45,
    36,
    25,
    701],⟨areaIndex (3,6,8),true,(157227/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[752,
    714,
    11,
    185,
    30,
    19,
    12],⟨areaIndex (4,6,7),true,(36159/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[753,
    715,
    12,
    186,
    30,
    52,
    40],⟨areaIndex (6,7,9),true,(145897/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[739,
    697,
    30,
    72,
    753,
    21,
    714],⟨areaIndex (2,7,9),true,(99451/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[736,
    693,
    31,
    46,
    66,
    7,
    724],⟨areaIndex (2,3,9),true,(23139/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[737,
    694,
    32,
    47,
    36,
    708],⟨areaIndex (3,5,9),false,(156961/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[738,
    695,
    33,
    48,
    22,
    12,
    707],⟨areaIndex (3,7,9),true,(109877/1000000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (3,7,9),true,(109877/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(156961/500000)⟩,
    ⟨areaIndex (2,3,9),true,(23139/200000)⟩,
    ⟨areaIndex (2,7,9),true,(99451/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(145897/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(36159/250000)⟩,
    ⟨areaIndex (3,6,8),true,(157227/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(67751/500000)⟩] ++ state85
theorem checked86 : replayFast facts clauses state85 steps86 = some state86 := by decide +kernel

def steps87 : List Step := [.regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[48,
    16,
    736,
    737,
    781,
    41,
    26],⟨areaIndex (0,4,6),true,(29223/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[714,
    702,
    20,
    713,
    45,
    772,
    41],⟨areaIndex (0,5,9),true,(202467/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[715,
    703,
    21,
    714,
    12,
    726,
    35],⟨areaIndex (2,5,9),true,(31241/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[716,
    704,
    22,
    715,
    14,
    117,
    33],⟨areaIndex (5,6,9),true,(152441/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[717,
    705,
    23,
    716,
    17,
    22,
    33],⟨areaIndex (5,7,9),true,(158227/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[780,
    769,
    11],⟨areaIndex (0,3,8),true,(343227/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[781,
    769,
    15],⟨areaIndex (0,3,9),true,(324339/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[768,
    5,
    703],⟨areaIndex (0,5,8),true,(388467/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (0,5,8),true,(388467/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324339/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(343227/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(158227/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(152441/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(31241/200000)⟩,
    ⟨areaIndex (0,5,9),true,(202467/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(29223/200000)⟩] ++ state86
theorem checked87 : replayFast facts clauses state86 steps87 = some state87 := by decide +kernel

def steps88 : List Step := [.regular ⟨.polynomial 26,[773,
    772,
    16],⟨areaIndex (0,7,8),true,(351211/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[26,
    760,
    20],⟨areaIndex (1,3,5),true,(40989/100000)⟩⟩,
    .regular ⟨.polynomial 31,[761,
    746,
    19],⟨areaIndex (1,3,9),true,(324339/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[149,
    18,
    16],⟨areaIndex (1,4,7),true,(107821/250000)⟩⟩,
    .regular ⟨.polynomial 33,[19,
    748,
    16],⟨areaIndex (1,7,9),true,(374399/1000000)⟩⟩,
    .regular ⟨.polynomial 34,[750,
    749,
    29],⟨areaIndex (1,8,9),true,(75441/250000)⟩⟩,
    .regular ⟨.polynomial 35,[36,
    735,
    715],⟨areaIndex (2,4,8),true,(78567/250000)⟩⟩,
    .regular ⟨.polynomial 36,[37,
    12,
    711],⟨areaIndex (2,5,8),true,(377473/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (2,5,8),true,(377473/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(78567/250000)⟩,
    ⟨areaIndex (1,8,9),true,(75441/250000)⟩,
    ⟨areaIndex (1,7,9),true,(374399/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(107821/250000)⟩,
    ⟨areaIndex (1,3,9),true,(324339/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(40989/100000)⟩,
    ⟨areaIndex (0,7,8),true,(351211/1000000)⟩] ++ state87
theorem checked88 : replayFast facts clauses state87 steps88 = some state88 := by decide +kernel

def steps89 : List Step := [.regular ⟨.polynomial 37,[35,
    728,
    717],⟨areaIndex (3,4,8),true,(304849/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[36,
    38,
    713],⟨areaIndex (3,5,8),true,(20027/62500)⟩⟩,
    .regular ⟨.polynomial 40,[714,
    14,
    34],⟨areaIndex (5,6,8),true,(72241/200000)⟩⟩,
    .regular ⟨.polynomial 41,[715,
    14,
    34],⟨areaIndex (5,7,8),true,(194213/500000)⟩⟩,
    .regular ⟨.polynomial 0,[763,
    721,
    6],⟨areaIndex (1,4,9),false,(124433/250000)⟩⟩,
    .regular ⟨.polynomial 1,[760,
    717,
    7],⟨areaIndex (1,5,9),false,(150447/250000)⟩⟩,
    .regular ⟨.polynomial 42,[15,
    728,
    20,
    734,
    23],⟨areaIndex (0,4,9),true,(156067/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[780,
    37,
    11,
    751,
    773],⟨areaIndex (2,4,7),true,(112081/1000000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (2,4,7),true,(112081/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(156067/1000000)⟩,
    ⟨areaIndex (1,5,9),false,(150447/250000)⟩,
    ⟨areaIndex (1,4,9),false,(124433/250000)⟩,
    ⟨areaIndex (5,7,8),true,(194213/500000)⟩,
    ⟨areaIndex (5,6,8),true,(72241/200000)⟩,
    ⟨areaIndex (3,5,8),true,(20027/62500)⟩,
    ⟨areaIndex (3,4,8),true,(304849/1000000)⟩] ++ state88
theorem checked89 : replayFast facts clauses state88 steps89 = some state89 := by decide +kernel

def steps90 : List Step := [.regular ⟨.polynomial 3,[93,
    768,
    123,
    44,
    778],⟨areaIndex (1,2,8),true,(149683/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[782,
    25,
    12,
    753,
    741],⟨areaIndex (1,3,7),true,(52877/500000)⟩⟩,
    .regular ⟨.polynomial 5,[1,
    722,
    12,
    10,
    765],⟨areaIndex (2,8,9),true,(12827/100000)⟩⟩,
    .regular ⟨.polynomial 6,[16,
    733,
    76,
    739,
    6],⟨areaIndex (3,5,9),true,(13573/125000)⟩⟩,
    .regular ⟨.polynomial 7,[772,
    736,
    40,
    11,
    731],⟨areaIndex (1,3,8),true,(151407/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[0,
    730,
    15,
    12,
    772],⟨areaIndex (3,8,9),true,(2377/20000)⟩⟩,
    .regular ⟨.polynomial 10,[776,
    732,
    18,
    736,
    9],⟨areaIndex (4,5,7),true,(97961/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[768,
    27,
    767,
    12,
    772],⟨areaIndex (6,8,9),true,(23153/200000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (6,8,9),true,(23153/200000)⟩,
    ⟨areaIndex (4,5,7),true,(97961/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(2377/20000)⟩,
    ⟨areaIndex (1,3,8),true,(151407/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(13573/125000)⟩,
    ⟨areaIndex (2,8,9),true,(12827/100000)⟩,
    ⟨areaIndex (1,3,7),true,(52877/500000)⟩,
    ⟨areaIndex (1,2,8),true,(149683/1000000)⟩] ++ state89
theorem checked90 : replayFast facts clauses state89 steps90 = some state90 := by decide +kernel

def steps91 : List Step := [.regular ⟨.polynomial 13,[19,
    728,
    18,
    27,
    10],⟨areaIndex (7,8,9),true,(137201/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[43,
    741,
    761,
    15,
    759],⟨areaIndex (3,5,7),true,(72403/500000)⟩⟩,
    .support 16 ⟨areaIndex (3,6,8),areaIndex (2,3,8),areaIndex (2,6,8),(1023/1000)⟩ [40,
    760] ⟨areaIndex (2,6,8),true,(5479/50000)⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [22,
    83] ⟨areaIndex (1,7,8),true,(87193/500000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [21,
    749] ⟨areaIndex (2,3,4),true,(15437/100000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [18,
    747] ⟨areaIndex (3,5,6),true,(155289/1000000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [22,
    748] ⟨areaIndex (2,3,5),true,(162283/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[817,
    759,
    90,
    816,
    32,
    41,
    11],⟨areaIndex (3,6,9),true,(6917/50000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (3,6,9),true,(6917/50000)⟩,
    ⟨areaIndex (2,3,5),true,(162283/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(155289/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(15437/100000)⟩,
    ⟨areaIndex (1,7,8),true,(87193/500000)⟩,
    ⟨areaIndex (2,6,8),true,(5479/50000)⟩,
    ⟨areaIndex (3,5,7),true,(72403/500000)⟩,
    ⟨areaIndex (7,8,9),true,(137201/1000000)⟩] ++ state90
theorem checked91 : replayFast facts clauses state90 steps91 = some state91 := by decide +kernel

def steps92 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[818,
    760,
    91,
    817,
    31,
    758,
    20],⟨areaIndex (6,7,8),true,(165213/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[813,
    1,
    804,
    816,
    820,
    15,
    28],⟨areaIndex (1,6,7),true,(135503/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[800,
    762,
    59,
    233,
    30,
    18,
    11],⟨areaIndex (4,6,7),true,(144637/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[801,
    763,
    60,
    234,
    30,
    46,
    38],⟨areaIndex (6,7,9),true,(145899/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[783,
    740,
    30,
    93,
    34,
    754],⟨areaIndex (3,5,9),false,(313921/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[758,
    746,
    15,
    757,
    35,
    791,
    785],⟨areaIndex (1,5,9),true,(256799/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,8,true⟩,[759,
    747,
    16,
    758,
    17,
    789],⟨areaIndex (1,8,9),false,(546509/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[760,
    748,
    17,
    759,
    8,
    771,
    31],⟨areaIndex (2,5,9),true,(156207/1000000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (2,5,9),true,(156207/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(546509/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(256799/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(313921/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(145899/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(144637/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(135503/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(165213/1000000)⟩] ++ state91
theorem checked92 : replayFast facts clauses state91 steps92 = some state92 := by decide +kernel

def steps93 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[761,
    749,
    18,
    760,
    104,
    771,
    13],⟨areaIndex (2,6,9),true,(98309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[762,
    750,
    19,
    761,
    15,
    18,
    29],⟨areaIndex (5,7,9),true,(15823/100000)⟩⟩,
    .regular ⟨.polynomial 24,[825,
    813,
    10],⟨areaIndex (0,3,9),true,(16217/50000)⟩⟩,
    .regular ⟨.polynomial 45,[812,
    28,
    752],⟨areaIndex (0,4,8),true,(342067/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[817,
    816,
    11],⟨areaIndex (0,7,8),true,(351213/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[244,
    789,
    4],⟨areaIndex (1,2,9),true,(319727/1000000)⟩⟩,
    .regular ⟨.polynomial 30,[71,
    805,
    16],⟨areaIndex (1,3,5),true,(409891/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[193,
    13,
    12],⟨areaIndex (1,4,7),true,(215643/500000)⟩⟩]
def state93 : List Endpoint := [⟨areaIndex (1,4,7),true,(215643/500000)⟩,
    ⟨areaIndex (1,3,5),true,(409891/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(319727/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(351213/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(342067/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(16217/50000)⟩,
    ⟨areaIndex (5,7,9),true,(15823/100000)⟩,
    ⟨areaIndex (2,6,9),true,(98309/1000000)⟩] ++ state92
theorem checked93 : replayFast facts clauses state92 steps93 = some state93 := by decide +kernel

def steps94 : List Step := [.regular ⟨.polynomial 33,[14,
    792,
    12],⟨areaIndex (1,7,9),true,(187201/500000)⟩⟩,
    .regular ⟨.polynomial 34,[794,
    793,
    25],⟨areaIndex (1,8,9),true,(60353/200000)⟩⟩,
    .regular ⟨.polynomial 36,[31,
    10,
    754],⟨areaIndex (2,5,8),true,(377477/1000000)⟩⟩,
    .regular ⟨.polynomial 37,[29,
    771,
    760],⟨areaIndex (3,4,8),true,(6097/20000)⟩⟩,
    .regular ⟨.polynomial 38,[30,
    32,
    756],⟨areaIndex (3,5,8),true,(160217/500000)⟩⟩,
    .regular ⟨.polynomial 39,[762,
    119,
    29],⟨areaIndex (4,6,8),true,(39793/125000)⟩⟩,
    .regular ⟨.polynomial 40,[758,
    58,
    30],⟨areaIndex (5,6,8),true,(180603/500000)⟩⟩,
    .regular ⟨.polynomial 41,[759,
    13,
    30],⟨areaIndex (5,7,8),true,(388431/1000000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (5,7,8),true,(388431/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(180603/500000)⟩,
    ⟨areaIndex (4,6,8),true,(39793/125000)⟩,
    ⟨areaIndex (3,5,8),true,(160217/500000)⟩,
    ⟨areaIndex (3,4,8),true,(6097/20000)⟩,
    ⟨areaIndex (2,5,8),true,(377477/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(60353/200000)⟩,
    ⟨areaIndex (1,7,9),true,(187201/500000)⟩] ++ state93
theorem checked94 : replayFast facts clauses state93 steps94 = some state94 := by decide +kernel

def steps95 : List Step := [.regular ⟨.polynomial 0,[807,
    765,
    6],⟨areaIndex (1,4,9),false,(497731/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[804,
    761,
    7],⟨areaIndex (1,5,9),false,(601787/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[15,
    772,
    64,
    778,
    21],⟨areaIndex (0,4,9),true,(39017/250000)⟩⟩,
    .regular ⟨.polynomial 4,[824,
    67,
    10,
    795,
    783],⟨areaIndex (1,3,7),true,(21151/200000)⟩⟩,
    .regular ⟨.polynomial 5,[43,
    764,
    10,
    9,
    807],⟨areaIndex (2,8,9),true,(8017/62500)⟩⟩,
    .regular ⟨.polynomial 7,[813,
    777,
    33,
    9,
    772],⟨areaIndex (1,3,8),true,(9463/62500)⟩⟩,
    .regular ⟨.polynomial 11,[814,
    806,
    146,
    807,
    23],⟨areaIndex (1,4,6),true,(151147/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[14,
    767,
    13,
    21,
    5],⟨areaIndex (7,8,9),true,(34301/250000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (7,8,9),true,(34301/250000)⟩,
    ⟨areaIndex (1,4,6),true,(151147/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(9463/62500)⟩,
    ⟨areaIndex (2,8,9),true,(8017/62500)⟩,
    ⟨areaIndex (1,3,7),true,(21151/200000)⟩,
    ⟨areaIndex (0,4,9),true,(39017/250000)⟩,
    ⟨areaIndex (1,5,9),false,(601787/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(497731/1000000)⟩] ++ state94
theorem checked95 : replayFast facts clauses state94 steps95 = some state95 := by decide +kernel

def steps96 : List Step := [.regular ⟨.polynomial 14,[35,
    780,
    800,
    12,
    798],⟨areaIndex (3,4,7),true,(137759/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[34,
    781,
    801,
    12,
    799],⟨areaIndex (3,5,7),true,(18101/125000)⟩⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [17,
    27] ⟨areaIndex (1,7,8),true,(43597/250000)⟩,
    .support 18 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [13,
    788] ⟨areaIndex (3,4,6),true,(39093/250000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [17,
    786] ⟨areaIndex (2,3,5),true,(40571/250000)⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[849,
    37,
    840,
    852,
    859,
    146,
    23],⟨areaIndex (1,2,6),true,(128419/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[847,
    35,
    843,
    77,
    72,
    18,
    786],⟨areaIndex (3,6,8),true,(39307/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[837,
    799,
    96,
    1,
    23,
    55,
    48],⟨areaIndex (4,6,7),true,(72319/500000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (4,6,7),true,(72319/500000)⟩,
    ⟨areaIndex (3,6,8),true,(39307/250000)⟩,
    ⟨areaIndex (1,2,6),true,(128419/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(40571/250000)⟩,
    ⟨areaIndex (3,4,6),true,(39093/250000)⟩,
    ⟨areaIndex (1,7,8),true,(43597/250000)⟩,
    ⟨areaIndex (3,5,7),true,(18101/125000)⟩,
    ⟨areaIndex (3,4,7),true,(137759/1000000)⟩] ++ state95
theorem checked96 : replayFast facts clauses state95 steps96 = some state96 := by decide +kernel

def steps97 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[838,
    800,
    97,
    2,
    23,
    83,
    30],⟨areaIndex (6,7,9),true,(1459/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,5,false⟩,[820,
    777,
    23,
    35,
    26,
    791],⟨areaIndex (3,5,9),false,(981/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),9,3,7,true⟩,[821,
    778,
    24,
    36,
    14,
    8,
    790],⟨areaIndex (3,7,9),true,(54939/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,4,true⟩,[36,
    51,
    819,
    820,
    864,
    31,
    16],⟨areaIndex (0,4,6),true,(36529/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,9),6,0,5,true⟩,[37,
    52,
    820,
    821,
    864,
    76,
    82],⟨areaIndex (0,5,6),true,(40477/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[798,
    786,
    55,
    797,
    8,
    809,
    26],⟨areaIndex (2,5,9),true,(9763/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[799,
    787,
    56,
    798,
    48,
    200,
    23],⟨areaIndex (5,6,9),true,(76221/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[800,
    788,
    57,
    799,
    13,
    56,
    23],⟨areaIndex (5,7,9),true,(158231/1000000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (5,7,9),true,(158231/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(76221/500000)⟩,
    ⟨areaIndex (2,5,9),true,(9763/62500)⟩,
    ⟨areaIndex (0,5,6),true,(40477/250000)⟩,
    ⟨areaIndex (0,4,6),true,(36529/250000)⟩,
    ⟨areaIndex (3,7,9),true,(54939/500000)⟩,
    ⟨areaIndex (3,5,9),false,(981/3125)⟩,
    ⟨areaIndex (6,7,9),true,(1459/10000)⟩] ++ state96
theorem checked97 : replayFast facts clauses state96 steps97 = some state97 := by decide +kernel

def steps98 : List Step := [.regular ⟨.polynomial 22,[3,
    863,
    50],⟨areaIndex (0,3,5),true,(410197/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[864,
    853,
    10],⟨areaIndex (0,3,8),true,(85807/250000)⟩⟩,
    .regular ⟨.polynomial 27,[19,
    12,
    813],⟨areaIndex (1,2,4),true,(186283/500000)⟩⟩,
    .regular ⟨.polynomial 28,[13,
    827,
    42],⟨areaIndex (1,2,9),true,(19983/62500)⟩⟩,
    .regular ⟨.polynomial 29,[21,
    843,
    16],⟨areaIndex (1,3,4),true,(400519/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[22,
    51,
    13],⟨areaIndex (1,4,7),true,(53911/125000)⟩⟩,
    .regular ⟨.polynomial 33,[52,
    830,
    13],⟨areaIndex (1,7,9),true,(374403/1000000)⟩⟩,
    .regular ⟨.polynomial 35,[26,
    816,
    796],⟨areaIndex (2,4,8),true,(9821/31250)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (2,4,8),true,(9821/31250)⟩,
    ⟨areaIndex (1,7,9),true,(374403/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(53911/125000)⟩,
    ⟨areaIndex (1,3,4),true,(400519/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(19983/62500)⟩,
    ⟨areaIndex (1,2,4),true,(186283/500000)⟩,
    ⟨areaIndex (0,3,8),true,(85807/250000)⟩,
    ⟨areaIndex (0,3,5),true,(410197/1000000)⟩] ++ state97
theorem checked98 : replayFast facts clauses state97 steps98 = some state98 := by decide +kernel

def steps99 : List Step := [.regular ⟨.polynomial 36,[27,
    10,
    792],⟨areaIndex (2,5,8),true,(9437/25000)⟩⟩,
    .regular ⟨.polynomial 40,[793,
    10,
    65],⟨areaIndex (5,6,8),true,(361207/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[794,
    10,
    26],⟨areaIndex (5,7,8),true,(77687/200000)⟩⟩,
    .regular ⟨.polynomial 2,[856,
    26,
    5,
    827,
    849],⟨areaIndex (2,4,7),true,(56041/500000)⟩⟩,
    .regular ⟨.polynomial 3,[169,
    844,
    9,
    30,
    854],⟨areaIndex (1,2,8),true,(37421/250000)⟩⟩,
    .regular ⟨.polynomial 5,[0,
    797,
    43,
    4,
    840],⟨areaIndex (2,8,9),true,(128273/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[846,
    810,
    27,
    42,
    805],⟨areaIndex (1,3,8),true,(151409/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[10,
    804,
    847,
    815,
    816],⟨areaIndex (1,4,9),true,(97679/500000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (1,4,9),true,(97679/500000)⟩,
    ⟨areaIndex (1,3,8),true,(151409/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(128273/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(37421/250000)⟩,
    ⟨areaIndex (2,4,7),true,(56041/500000)⟩,
    ⟨areaIndex (5,7,8),true,(77687/200000)⟩,
    ⟨areaIndex (5,6,8),true,(361207/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(9437/25000)⟩] ++ state98
theorem checked99 : replayFast facts clauses state98 steps99 = some state99 := by decide +kernel

def steps100 : List Step := [.regular ⟨.polynomial 9,[1,
    805,
    46,
    44,
    847],⟨areaIndex (3,8,9),true,(118851/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[851,
    807,
    11,
    811,
    40],⟨areaIndex (4,5,7),true,(48981/500000)⟩⟩,
    .support 17 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [14,
    853] ⟨areaIndex (1,2,3),true,(111401/1000000)⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [11,
    820] ⟨areaIndex (2,3,4),true,(38593/250000)⟩,
    .support 20 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [10,
    818] ⟨areaIndex (3,5,6),true,(15529/100000)⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [12,
    819] ⟨areaIndex (2,3,5),true,(81143/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[888,
    830,
    25,
    887,
    57,
    828,
    11],⟨areaIndex (6,7,8),true,(82607/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[869,
    831,
    128,
    33,
    17,
    11,
    5],⟨areaIndex (4,6,7),true,(144639/1000000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (4,6,7),true,(144639/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(82607/500000)⟩,
    ⟨areaIndex (2,3,5),true,(81143/500000)⟩,
    ⟨areaIndex (3,5,6),true,(15529/100000)⟩,
    ⟨areaIndex (2,3,4),true,(38593/250000)⟩,
    ⟨areaIndex (1,2,3),true,(111401/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(48981/500000)⟩,
    ⟨areaIndex (3,8,9),true,(118851/1000000)⟩] ++ state99
theorem checked100 : replayFast facts clauses state99 steps100 = some state100 := by decide +kernel

def steps101 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),9,2,3,false⟩,[851,
    808,
    54,
    66,
    5,
    2,
    839],⟨areaIndex (2,3,9),true,(115697/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[826,
    814,
    8,
    825,
    24,
    884,
    105],⟨areaIndex (0,5,9),true,(50617/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[827,
    815,
    9,
    826,
    4,
    838,
    17],⟨areaIndex (2,5,9),true,(156209/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[828,
    816,
    10,
    827,
    41,
    9,
    16],⟨areaIndex (5,7,9),true,(19779/125000)⟩⟩,
    .regular ⟨.polynomial 22,[31,
    891,
    7],⟨areaIndex (0,3,5),true,(205099/500000)⟩⟩,
    .regular ⟨.polynomial 25,[878,
    3,
    813],⟨areaIndex (0,5,8),true,(97117/250000)⟩⟩,
    .regular ⟨.polynomial 26,[883,
    882,
    7],⟨areaIndex (0,7,8),true,(175607/500000)⟩⟩,
    .regular ⟨.polynomial 30,[136,
    870,
    10],⟨areaIndex (1,3,5),true,(102473/250000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (1,3,5),true,(102473/250000)⟩,
    ⟨areaIndex (0,7,8),true,(175607/500000)⟩,
    ⟨areaIndex (0,5,8),true,(97117/250000)⟩,
    ⟨areaIndex (0,3,5),true,(205099/500000)⟩,
    ⟨areaIndex (5,7,9),true,(19779/125000)⟩,
    ⟨areaIndex (2,5,9),true,(156209/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(50617/250000)⟩,
    ⟨areaIndex (2,3,9),true,(115697/1000000)⟩] ++ state100
theorem checked101 : replayFast facts clauses state100 steps101 = some state101 := by decide +kernel

def steps102 : List Step := [.regular ⟨.polynomial 36,[18,
    5,
    816],⟨areaIndex (2,5,8),true,(188741/500000)⟩⟩,
    .regular ⟨.polynomial 37,[16,
    833,
    822],⟨areaIndex (3,4,8),true,(304851/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[17,
    94,
    818],⟨areaIndex (3,5,8),true,(64087/200000)⟩⟩,
    .regular ⟨.polynomial 41,[819,
    7,
    51],⟨areaIndex (5,7,8),true,(97109/250000)⟩⟩,
    .regular ⟨.polynomial 14,[16,
    832,
    852,
    2,
    850],⟨areaIndex (3,4,7),true,(861/6250)⟩⟩,
    .regular ⟨.polynomial 15,[15,
    833,
    853,
    2,
    851],⟨areaIndex (3,5,7),true,(144809/1000000)⟩⟩,
    .support 21 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [5,
    836] ⟨areaIndex (2,3,5),true,(162287/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[905,
    847,
    42,
    904,
    76,
    14,
    99],⟨areaIndex (3,6,9),true,(138341/1000000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (3,6,9),true,(138341/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(162287/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(144809/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(861/6250)⟩,
    ⟨areaIndex (5,7,8),true,(97109/250000)⟩,
    ⟨areaIndex (3,5,8),true,(64087/200000)⟩,
    ⟨areaIndex (3,4,8),true,(304851/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(188741/500000)⟩] ++ state101
theorem checked102 : replayFast facts clauses state101 steps102 = some state102 := by decide +kernel

def steps103 : List Step := [.regular ⟨.barycentric ⟨(0,7,4),6,3,8,false⟩,[897,
    16,
    893,
    44,
    38,
    6,
    836],⟨areaIndex (3,6,8),true,(157229/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[887,
    849,
    146,
    51,
    34,
    132,
    13],⟨areaIndex (6,7,9),true,(145901/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[843,
    831,
    25,
    842,
    4,
    24,
    6],⟨areaIndex (5,7,9),true,(158233/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[906,
    895,
    2],⟨areaIndex (0,3,8),true,(343229/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[907,
    895,
    4],⟨areaIndex (0,3,9),true,(324341/1000000)⟩⟩,
    .regular ⟨.polynomial 31,[884,
    869,
    5],⟨areaIndex (1,3,9),true,(324341/1000000)⟩⟩,
    .regular ⟨.polynomial 33,[92,
    870,
    4],⟨areaIndex (1,7,9),true,(93601/250000)⟩⟩,
    .regular ⟨.polynomial 42,[2,
    841,
    21,
    847,
    53],⟨areaIndex (0,4,9),true,(156069/1000000)⟩⟩]
def state103 : List Endpoint := [⟨areaIndex (0,4,9),true,(156069/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(93601/250000)⟩,
    ⟨areaIndex (1,3,9),true,(324341/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(324341/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(343229/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(158233/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(145901/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(157229/1000000)⟩] ++ state102
theorem checked103 : replayFast facts clauses state102 steps103 = some state103 := by decide +kernel

def steps104 : List Step := [.regular ⟨.polynomial 4,[893,
    53,
    1,
    864,
    852],⟨areaIndex (1,3,7),true,(26439/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,7,false⟩,[909,
    9,
    900,
    912,
    916,
    0,
    2],⟨areaIndex (1,6,7),true,(8469/62500)⟩⟩,
    .regular ⟨.polynomial 45,[899,
    2,
    839],⟨areaIndex (0,4,8),true,(342069/1000000)⟩⟩,
    .regular ⟨.polynomial 32,[68,
    1,
    27],⟨areaIndex (1,4,7),true,(43129/100000)⟩⟩,
    .regular ⟨.polynomial 33,[2,
    876,
    10],⟨areaIndex (1,7,9),true,(74881/200000)⟩⟩,
    .regular ⟨.polynomial 2,[898,
    16,
    1,
    869,
    891],⟨areaIndex (2,4,7),true,(112083/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[1,
    838,
    84,
    11,
    76],⟨areaIndex (7,8,9),true,(68603/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,2,7,false⟩,[886,
    844,
    85,
    39,
    900,
    1,
    861],⟨areaIndex (2,7,9),true,(24863/250000)⟩⟩]
def state104 : List Endpoint := [⟨areaIndex (2,7,9),true,(24863/250000)⟩,
    ⟨areaIndex (7,8,9),true,(68603/500000)⟩,
    ⟨areaIndex (2,4,7),true,(112083/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(74881/200000)⟩,
    ⟨areaIndex (1,4,7),true,(43129/100000)⟩,
    ⟨areaIndex (0,4,8),true,(342069/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(8469/62500)⟩,
    ⟨areaIndex (1,3,7),true,(26439/250000)⟩] ++ state103
theorem checked104 : replayFast facts clauses state103 steps104 = some state104 := by decide +kernel

def steps105 : List Step := [.regular ⟨.polynomial 41,[840,
    13,
    1],⟨areaIndex (5,7,8),true,(388439/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,8,false⟩,[923,
    865,
    60,
    922,
    26,
    863,
    0],⟨areaIndex (6,7,8),true,(33043/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[904,
    866,
    163,
    68,
    5,
    2,
    15],⟨areaIndex (6,7,9),true,(72951/500000)⟩⟩,
    .regular ⟨.polynomial 26,[912,
    911,
    1],⟨areaIndex (0,7,8),true,(70243/200000)⟩⟩,
    .regular ⟨.polynomial 33,[10,
    884,
    1],⟨areaIndex (1,7,9),true,(187203/500000)⟩⟩,
    .support 44 ⟨areaIndex (1,7,9),areaIndex (1,8,9),areaIndex (1,7,8),(1023/1000)⟩ [0,
    102] ⟨areaIndex (1,7,8),true,(17439/100000)⟩,
    .regular ⟨.polynomial 7,[894,
    858,
    0,
    28,
    853],⟨areaIndex (1,3,8),true,(15141/100000)⟩⟩,
    .regular ⟨.polynomial 3,[44,
    895,
    60,
    0,
    905],⟨areaIndex (1,2,8),true,(74843/500000)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (1,2,8),true,(74843/500000)⟩,
    ⟨areaIndex (1,3,8),true,(15141/100000)⟩,
    ⟨areaIndex (1,7,8),true,(17439/100000)⟩,
    ⟨areaIndex (1,7,9),true,(187203/500000)⟩,
    ⟨areaIndex (0,7,8),true,(70243/200000)⟩,
    ⟨areaIndex (6,7,9),true,(72951/500000)⟩,
    ⟨areaIndex (6,7,8),true,(33043/200000)⟩,
    ⟨areaIndex (5,7,8),true,(388439/1000000)⟩] ++ state104
theorem checked105 : replayFast facts clauses state104 steps105 = some state105 := by decide +kernel

def steps106 : List Step := [.regular ⟨.polynomial 5,[0,
    848,
    94,
    31,
    891],⟨areaIndex (2,8,9),true,(64137/500000)⟩⟩,
    .regular ⟨.polynomial 35,[0,
    874,
    854],⟨areaIndex (2,4,8),true,(157137/500000)⟩⟩,
    .regular ⟨.polynomial 36,[1,
    39,
    850],⟨areaIndex (2,5,8),true,(377483/1000000)⟩⟩,
    .support 19 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [1,
    868] ⟨areaIndex (2,3,4),true,(154373/1000000)⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[869,
    857,
    51,
    868,
    29,
    880,
    1],⟨areaIndex (2,5,9),true,(15621/100000)⟩⟩,
    .regular ⟨.polynomial 36,[4,
    0,
    853],⟨areaIndex (2,5,8),true,(94371/250000)⟩⟩]
def state106 : List Endpoint := [⟨areaIndex (2,5,8),true,(94371/250000)⟩,
    ⟨areaIndex (2,5,9),true,(15621/100000)⟩,
    ⟨areaIndex (2,3,4),true,(154373/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(377483/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(157137/500000)⟩,
    ⟨areaIndex (2,8,9),true,(64137/500000)⟩] ++ state105
theorem checked106 : replayFast facts clauses state105 steps106 = some state106 := by decide +kernel

def bounds : List Endpoint := state106

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage46Coordinates.final_holds S ht hg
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
  exact h107

theorem bound1269 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,6),true,(80801/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1381 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,5,9),true,(256799/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1382 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),false,(546509/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1400 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,8,9),true,(60353/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1405 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,6,8),true,(39793/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1436 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,7,9),true,(54939/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1438 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,6),true,(36529/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1439 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,6),true,(40477/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1446 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,9),true,(76221/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1457 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,4),true,(186283/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1459 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,9),true,(19983/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1460 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,4),true,(400519/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1466 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,6,8),true,(361207/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1477 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,2,3),true,(111401/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1482 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (4,6,7),true,(144639/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1485 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,9),true,(115697/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1489 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,5),true,(205099/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1491 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,5,8),true,(97117/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1493 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,5),true,(102473/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1497 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,8),true,(304851/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1498 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,5,8),true,(64087/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1502 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,4,7),true,(861/6250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1504 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,5),true,(162287/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1506 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (3,6,8),true,(157229/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1509 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,9),true,(158233/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1510 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,8),true,(343229/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1511 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,3,9),true,(324341/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1513 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,9),true,(324341/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1523 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,4,8),true,(342069/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1524 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,4,7),true,(43129/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1529 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,7,9),true,(24863/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1531 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (5,7,8),true,(388439/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1534 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (0,7,8),true,(70243/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1536 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,9),true,(187203/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1537 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,7,8),true,(17439/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1538 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (1,3,8),true,(15141/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1541 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,4,8),true,(157137/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1543 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,3,4),true,(154373/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound1545 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) :
    (⟨areaIndex (2,5,8),true,(94371/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage46Areas
