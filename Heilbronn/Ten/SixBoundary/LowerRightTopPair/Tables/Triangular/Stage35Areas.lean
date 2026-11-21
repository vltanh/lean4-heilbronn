module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage34Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage35Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 35 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage35Areas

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
local notation "facts" => Context12.facts

theorem previous34 (hg : AllHold (SFact.Holds W) Context12.given) :
    AllHold (SFact.Holds W) Context12.given := by
  have hn : Context12.given.all (Context12.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(100539/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1269 S ht (previous34 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(11239/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1382 S ht (previous34 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(93927/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1333 S ht (previous34 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(694900655471/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (694900655471/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(325279/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1335 S ht (previous34 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(219643/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1337 S ht (previous34 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),false,(848401/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,5) true false [((1),[5]),
    ((-1),[0])] (848401/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(360737/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1406 S ht (previous34 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(310317580769/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (310317580769/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(10853/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1380 S ht (previous34 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(168081/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1387 S ht (previous34 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(88036429781/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (88036429781/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(47427/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1328 S ht (previous34 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),false,(386070813857/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,6) false false [((1),[5,6]),
    ((-1),[0,6])] (386070813857/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(410023/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1343 S ht (previous34 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),false,(758009812257/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,8) false false [((1),[5,10]),
    ((-1),[0,10])] (758009812257/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(224023/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1330 S ht (previous34 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),false,(152255210363/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,6,8) true false [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10])] (152255210363/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(130851/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1329 S ht (previous34 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(24573/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1249 S ht (previous34 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(695633697279/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (695633697279/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(135409/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1252 S ht (previous34 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(710649/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (710649/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(337393/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1289 S ht (previous34 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(229140449679/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (229140449679/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(43697/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1393 S ht (previous34 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(683105112273/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (683105112273/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(20091141341/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (20091141341/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),false,(69327/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,6) false false [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1])] (69327/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),false,(386941601061/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,6) false false [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5])] (386941601061/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(13147/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1375 S ht (previous34 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(170217/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1150 S ht (previous34 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(90746748853/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (90746748853/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),true,(57377/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1400 S ht (previous34 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(134773020879/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (134773020879/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(144643/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1359 S ht (previous34 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(170217/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage34Areas.bound1153 S ht (previous34 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(296115977427/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,6,8) true false [((1),[6,11]),
    ((-1),[5,6]),
    ((-1),[7,10]),
    ((1),[5,10])] (296115977427/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given)
    (hbox : Box.Holds Stage35Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,8),false,(296115977427/500000000000)⟩,
    ⟨areaIndex (5,6,8),true,(170217/500000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,6,8),true,(144643/500000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,8),false,(134773020879/250000000000)⟩,
    ⟨areaIndex (3,5,8),true,(57377/200000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(90746748853/200000000000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,5,8),true,(170217/500000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,9),true,(13147/125000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),false,(386941601061/1000000000000)⟩,
    ⟨areaIndex (1,4,6),false,(69327/200000)⟩,
    ⟨areaIndex (1,3,9),false,(20091141341/31250000000)⟩,
    ⟨areaIndex (1,3,8),false,(683105112273/1000000000000)⟩,
    ⟨areaIndex (1,3,8),true,(43697/125000)⟩,
    ⟨areaIndex (1,3,7),false,(229140449679/500000000000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,9),true,(337393/1000000)⟩,
    ⟨areaIndex (1,2,8),false,(710649/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(135409/1000000)⟩,
    ⟨areaIndex (1,2,5),false,(695633697279/1000000000000)⟩,
    ⟨areaIndex (1,2,3),true,(24573/200000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,9),true,(130851/1000000)⟩,
    ⟨areaIndex (0,6,8),false,(152255210363/500000000000)⟩,
    ⟨areaIndex (0,5,9),true,(224023/1000000)⟩,
    ⟨areaIndex (0,5,8),false,(758009812257/1000000000000)⟩,
    ⟨areaIndex (0,5,8),true,(410023/1000000)⟩,
    ⟨areaIndex (0,5,6),false,(386070813857/1000000000000)⟩,
    ⟨areaIndex (0,5,6),true,(47427/250000)⟩,
    ⟨areaIndex (0,4,8),false,(88036429781/125000000000)⟩,
    ⟨areaIndex (0,4,8),true,(168081/500000)⟩,
    ⟨areaIndex (0,4,6),true,(10853/62500)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(310317580769/500000000000)⟩,
    ⟨areaIndex (0,3,9),true,(360737/1000000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),false,(848401/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(219643/500000)⟩,
    ⟨areaIndex (0,2,9),true,(325279/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(694900655471/1000000000000)⟩,
    ⟨areaIndex (0,2,5),true,(93927/250000)⟩,
    ⟨areaIndex (0,2,4),true,(11239/31250)⟩,
    ⟨areaIndex (0,1,9),true,(100539/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,4,8) 9
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .fan (3,4,8) 9
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .plucker ⟨6,0,1,4,8⟩
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .plucker ⟨0,1,5,6,8⟩
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨6,0,1,5,8⟩
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨9,0,3,4,5⟩
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨3,1,2,7,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨6,1,2,5,8⟩
def clause8 : Clause := [(relation8.index facts true).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel)

def terms9 : SignedPoly := [((1),[(0,2,9),
    (0,3,9)]),
    ((-1023/1000),[(0,2,9)]),
    ((1023/1000),[(0,2,3)])]
def clause9 : Clause := [(terms9.index facts).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms10 : SignedPoly := [((1),[(1,2,9),
    (1,3,9)]),
    ((-1023/1000),[(1,2,9)]),
    ((1023/1000),[(1,2,3)])]
def clause10 : Clause := [(terms10.index facts).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms11 : SignedPoly := [((-1),[(4,6,8),
    (3,4,8)]),
    ((-1023/1000),[(4,6,8)]),
    ((1023/1000),[(3,4,6)])]
def clause11 : Clause := [(terms11.index facts).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms12 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause12 : Clause := [(terms12.index facts).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms13 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause13 : Clause := [(terms13.index facts).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause14 : Clause := [(terms14.index facts).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation15 : Relation := .affine (0,2,4,6)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .affine (0,2,5,6)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .affine (0,2,6,9)
def clause17 : Clause := [(relation17.index facts false).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel)

def relation18 : Relation := .affine (0,3,4,6)
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .affine (0,3,5,6)
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .affine (0,3,6,9)
def clause20 : Clause := [(relation20.index facts false).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel)

def relation21 : Relation := .affine (0,4,8,9)
def clause21 : Clause := [(relation21.index facts false).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel)

def relation22 : Relation := .affine (0,5,8,9)
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .affine (1,2,6,9)
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .affine (1,3,6,8)
def clause24 : Clause := [(relation24.index facts false).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel)

def relation25 : Relation := .affine (2,5,8,9)
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .affine (3,5,8,9)
def clause26 : Clause := [(relation26.index facts false).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel)

def relation27 : Relation := .affine (4,6,8,9)
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .affine (5,6,8,9)
def clause28 : Clause := [(relation28.index facts true).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel)

def relation29 : Relation := .plucker ⟨4,0,3,5,9⟩
def clause29 : Clause := [(relation29.index facts false).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 :=
  UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel)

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
    clause29]

def steps0 : List Step := [.regular ⟨.polynomial 0,[44,
    4,
    36],⟨areaIndex (0,4,9),false,(129573/250000)⟩⟩,
    .regular ⟨.polynomial 1,[14,
    13,
    5],⟨areaIndex (3,8,9),false,(133867/500000)⟩⟩,
    .regular ⟨.polynomial 2,[61,
    7,
    48,
    25,
    27],⟨areaIndex (0,6,8),true,(62101/500000)⟩⟩,
    .regular ⟨.polynomial 3,[63,
    0,
    62,
    44,
    45],⟨areaIndex (0,1,8),true,(8043/62500)⟩⟩,
    .regular ⟨.polynomial 4,[63,
    7,
    47,
    27,
    28],⟨areaIndex (0,6,8),true,(127417/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[64,
    8,
    48,
    28,
    43],⟨areaIndex (1,5,6),true,(161909/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[55,
    12,
    45,
    18,
    5],⟨areaIndex (3,5,9),true,(52463/500000)⟩⟩,
    .regular ⟨.polynomial 6,[56,
    11,
    43,
    19,
    5],⟨areaIndex (0,4,9),true,(157609/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,4,9),true,(157609/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(52463/500000)⟩,
    ⟨areaIndex (1,5,6),true,(161909/1000000)⟩,
    ⟨areaIndex (0,6,8),true,(127417/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(8043/62500)⟩,
    ⟨areaIndex (0,6,8),true,(62101/500000)⟩,
    ⟨areaIndex (3,8,9),false,(133867/500000)⟩,
    ⟨areaIndex (0,4,9),false,(129573/250000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 7,[43,
    17,
    36,
    29,
    37],⟨areaIndex (2,3,8),true,(95873/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[42,
    12,
    32,
    25,
    33],⟨areaIndex (2,6,8),true,(70743/500000)⟩⟩,
    .support 9 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [63,
    58] ⟨areaIndex (0,2,3),true,(63969/500000)⟩,
    .support 10 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [42,
    37] ⟨areaIndex (1,2,3),true,(62677/500000)⟩,
    .support 11 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [17,
    25] ⟨areaIndex (3,4,6),true,(80489/500000)⟩,
    .support 12 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    26] ⟨areaIndex (2,3,4),true,(77627/500000)⟩,
    .support 13 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [17,
    24] ⟨areaIndex (3,5,6),true,(80517/500000)⟩,
    .support 14 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [30,
    25] ⟨areaIndex (2,3,5),true,(80517/500000)⟩]
def state1 : List Endpoint := [⟨areaIndex (2,3,5),true,(80517/500000)⟩,
    ⟨areaIndex (3,5,6),true,(80517/500000)⟩,
    ⟨areaIndex (2,3,4),true,(77627/500000)⟩,
    ⟨areaIndex (3,4,6),true,(80489/500000)⟩,
    ⟨areaIndex (1,2,3),true,(62677/500000)⟩,
    ⟨areaIndex (0,2,3),true,(63969/500000)⟩,
    ⟨areaIndex (2,6,8),true,(70743/500000)⟩,
    ⟨areaIndex (2,3,8),true,(95873/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[71,
    32,
    59,
    70,
    65,
    36,
    9],⟨areaIndex (3,6,9),true,(139229/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[68,
    2,
    60,
    67,
    9,
    29,
    23],⟨areaIndex (4,6,9),true,(105263/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[66,
    1,
    55,
    68,
    80,
    6,
    49],⟨areaIndex (1,2,6),true,(68221/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,2,3,false⟩,[63,
    23,
    55,
    11,
    8,
    5,
    10],⟨areaIndex (2,3,9),true,(26987/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[60,
    21,
    56,
    59,
    79,
    14,
    43],⟨areaIndex (1,6,9),true,(50727/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[55,
    37,
    15,
    2,
    49,
    12,
    32],⟨areaIndex (3,6,8),true,(20907/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[54,
    12,
    45,
    3,
    83,
    79,
    67],⟨areaIndex (0,4,6),true,(174581/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[55,
    13,
    46,
    4,
    83,
    79,
    64],⟨areaIndex (0,5,6),true,(11929/62500)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,5,6),true,(11929/62500)⟩,
    ⟨areaIndex (0,4,6),true,(174581/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(20907/125000)⟩,
    ⟨areaIndex (1,6,9),true,(50727/500000)⟩,
    ⟨areaIndex (2,3,9),true,(26987/250000)⟩,
    ⟨areaIndex (1,2,6),true,(68221/500000)⟩,
    ⟨areaIndex (4,6,9),true,(105263/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(139229/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[51,
    2,
    47,
    54,
    82,
    73,
    60],⟨areaIndex (0,6,9),true,(4103/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[38,
    29,
    33,
    37,
    77,
    72,
    66],⟨areaIndex (0,5,9),true,(45791/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[39,
    30,
    34,
    38,
    10,
    45,
    41],⟨areaIndex (2,5,9),true,(7883/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[40,
    31,
    35,
    39,
    49,
    45,
    17],⟨areaIndex (2,6,9),true,(102937/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[41,
    32,
    36,
    40,
    13,
    35,
    31],⟨areaIndex (5,6,9),true,(7883/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[31,
    29,
    30,
    0,
    89,
    88,
    25],⟨areaIndex (0,1,9),true,(41/400)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[32,
    30,
    31,
    1,
    15,
    40],⟨areaIndex (3,5,9),false,(172247/500000)⟩⟩,
    .regular ⟨.polynomial 15,[8,
    85,
    49],⟨areaIndex (0,2,4),true,(360581/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,4),true,(360581/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(172247/500000)⟩,
    ⟨areaIndex (0,1,9),true,(41/400)⟩,
    ⟨areaIndex (5,6,9),true,(7883/50000)⟩,
    ⟨areaIndex (2,6,9),true,(102937/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(7883/50000)⟩,
    ⟨areaIndex (0,5,9),true,(45791/200000)⟩,
    ⟨areaIndex (0,6,9),true,(4103/31250)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 16,[8,
    86,
    48],⟨areaIndex (0,2,5),true,(11777/31250)⟩⟩,
    .regular ⟨.polynomial 17,[87,
    8,
    5],⟨areaIndex (0,2,9),true,(327233/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[11,
    84,
    21],⟨areaIndex (0,3,4),true,(428559/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[11,
    85,
    20],⟨areaIndex (0,3,5),true,(222449/500000)⟩⟩,
    .regular ⟨.polynomial 20,[86,
    11,
    19],⟨areaIndex (0,3,9),true,(14541/40000)⟩⟩,
    .regular ⟨.polynomial 21,[73,
    29,
    41],⟨areaIndex (0,4,8),true,(343609/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[74,
    12,
    39],⟨areaIndex (0,5,8),true,(82991/200000)⟩⟩,
    .regular ⟨.polynomial 23,[20,
    18,
    11],⟨areaIndex (1,2,9),true,(340833/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,2,9),true,(340833/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(82991/200000)⟩,
    ⟨areaIndex (0,4,8),true,(343609/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(14541/40000)⟩,
    ⟨areaIndex (0,3,5),true,(222449/500000)⟩,
    ⟨areaIndex (0,3,4),true,(428559/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(327233/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(11777/31250)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 24,[70,
    63,
    18],⟨areaIndex (1,3,8),true,(44157/125000)⟩⟩,
    .regular ⟨.polynomial 25,[55,
    14,
    42],⟨areaIndex (2,5,8),true,(17183/50000)⟩⟩,
    .regular ⟨.polynomial 26,[50,
    35,
    43],⟨areaIndex (3,5,8),true,(145463/500000)⟩⟩,
    .regular ⟨.polynomial 27,[47,
    25,
    43],⟨areaIndex (4,6,8),true,(291263/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[45,
    15,
    44],⟨areaIndex (5,6,8),true,(17183/50000)⟩⟩,
    .regular ⟨.polynomial 3,[105,
    40,
    104,
    6,
    87],⟨areaIndex (0,1,8),true,(130651/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[105,
    1,
    22,
    69,
    70],⟨areaIndex (0,6,8),true,(12847/100000)⟩⟩,
    .regular ⟨.polynomial 4,[106,
    2,
    23,
    70,
    85],⟨areaIndex (1,5,6),true,(10203/62500)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,5,6),true,(10203/62500)⟩,
    ⟨areaIndex (0,6,8),true,(12847/100000)⟩,
    ⟨areaIndex (0,1,8),true,(130651/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(17183/50000)⟩,
    ⟨areaIndex (4,6,8),true,(291263/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(145463/500000)⟩,
    ⟨areaIndex (2,5,8),true,(17183/50000)⟩,
    ⟨areaIndex (1,3,8),true,(44157/125000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 29,[13,
    54,
    95,
    60,
    47],⟨areaIndex (3,4,5),true,(46793/500000)⟩⟩,
    .regular ⟨.polynomial 5,[12,
    55,
    23,
    61,
    18],⟨areaIndex (0,4,9),true,(79973/500000)⟩⟩,
    .regular ⟨.polynomial 5,[13,
    56,
    24,
    62,
    49],⟨areaIndex (3,5,9),true,(106311/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[39,
    60,
    10,
    72,
    80],⟨areaIndex (2,3,8),true,(777/8000)⟩⟩,
    .regular ⟨.polynomial 8,[33,
    7,
    75,
    68,
    76],⟨areaIndex (2,6,8),true,(35883/250000)⟩⟩,
    .support 9 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [19,
    101] ⟨areaIndex (0,2,3),true,(64353/500000)⟩,
    .support 10 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [14,
    80] ⟨areaIndex (1,2,3),true,(15829/125000)⟩,
    .support 11 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [11,
    68] ⟨areaIndex (3,4,6),true,(81039/500000)⟩]
def state6 : List Endpoint := [⟨areaIndex (3,4,6),true,(81039/500000)⟩,
    ⟨areaIndex (1,2,3),true,(15829/125000)⟩,
    ⟨areaIndex (0,2,3),true,(64353/500000)⟩,
    ⟨areaIndex (2,6,8),true,(35883/250000)⟩,
    ⟨areaIndex (2,3,8),true,(777/8000)⟩,
    ⟨areaIndex (3,5,9),true,(106311/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(79973/500000)⟩,
    ⟨areaIndex (3,4,5),true,(46793/500000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.support 13 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [11,
    66] ⟨areaIndex (3,5,6),true,(508/3125)⟩,
    .support 14 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    67] ⟨areaIndex (2,3,5),true,(508/3125)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[113,
    74,
    34,
    112,
    21,
    38,
    7],⟨areaIndex (3,6,9),true,(2206/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[110,
    2,
    35,
    109,
    9,
    71,
    65],⟨areaIndex (4,6,9),true,(105827/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[108,
    1,
    35,
    110,
    122,
    5,
    20],⟨areaIndex (1,2,6),true,(137251/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,4,5,false⟩,[109,
    2,
    36,
    111,
    108,
    12,
    67],⟨areaIndex (4,5,6),true,(93123/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[102,
    63,
    98,
    36,
    121,
    14,
    85],⟨areaIndex (1,6,9),true,(50809/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,2,3,false⟩,[103,
    64,
    99,
    37,
    9,
    5,
    11],⟨areaIndex (2,3,9),true,(109027/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (2,3,9),true,(109027/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(50809/500000)⟩,
    ⟨areaIndex (4,5,6),true,(93123/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(137251/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(105827/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(2206/15625)⟩,
    ⟨areaIndex (2,3,5),true,(508/3125)⟩,
    ⟨areaIndex (3,5,6),true,(508/3125)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[98,
    80,
    16,
    3,
    23,
    12,
    21],⟨areaIndex (3,6,8),true,(33921/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[97,
    12,
    88,
    4,
    126,
    33,
    27],⟨areaIndex (0,4,6),true,(88209/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[98,
    13,
    89,
    5,
    126,
    33,
    27],⟨areaIndex (0,5,6),true,(24041/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[94,
    2,
    90,
    97,
    37,
    30,
    103],⟨areaIndex (0,6,9),true,(33047/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[81,
    72,
    76,
    80,
    32,
    115,
    29],⟨areaIndex (0,5,9),true,(57779/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[82,
    73,
    77,
    81,
    11,
    88,
    27],⟨areaIndex (2,5,9),true,(79317/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[83,
    74,
    78,
    82,
    92,
    88,
    17],⟨areaIndex (2,6,9),true,(103357/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[84,
    75,
    79,
    83,
    14,
    9,
    26],⟨areaIndex (5,6,9),true,(79353/500000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (5,6,9),true,(79353/500000)⟩,
    ⟨areaIndex (2,6,9),true,(103357/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(79317/500000)⟩,
    ⟨areaIndex (0,5,9),true,(57779/250000)⟩,
    ⟨areaIndex (0,6,9),true,(33047/250000)⟩,
    ⟨areaIndex (0,5,6),true,(24041/125000)⟩,
    ⟨areaIndex (0,4,6),true,(88209/500000)⟩,
    ⟨areaIndex (3,6,8),true,(33921/200000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[74,
    72,
    73,
    0,
    132,
    131,
    26],⟨areaIndex (0,1,9),true,(103089/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[75,
    73,
    74,
    1,
    16,
    83],⟨areaIndex (3,5,9),false,(68851/200000)⟩⟩,
    .regular ⟨.polynomial 15,[8,
    128,
    92],⟨areaIndex (0,2,4),true,(181209/500000)⟩⟩,
    .regular ⟨.polynomial 16,[8,
    129,
    91],⟨areaIndex (0,2,5),true,(47291/125000)⟩⟩,
    .regular ⟨.polynomial 17,[130,
    8,
    5],⟨areaIndex (0,2,9),true,(65709/200000)⟩⟩,
    .regular ⟨.polynomial 18,[11,
    127,
    21],⟨areaIndex (0,3,4),true,(53937/125000)⟩⟩,
    .regular ⟨.polynomial 19,[11,
    128,
    21],⟨areaIndex (0,3,5),true,(27993/62500)⟩⟩,
    .regular ⟨.polynomial 20,[129,
    11,
    20],⟨areaIndex (0,3,9),true,(91593/250000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,3,9),true,(91593/250000)⟩,
    ⟨areaIndex (0,3,5),true,(27993/62500)⟩,
    ⟨areaIndex (0,3,4),true,(53937/125000)⟩,
    ⟨areaIndex (0,2,9),true,(65709/200000)⟩,
    ⟨areaIndex (0,2,5),true,(47291/125000)⟩,
    ⟨areaIndex (0,2,4),true,(181209/500000)⟩,
    ⟨areaIndex (3,5,9),false,(68851/200000)⟩,
    ⟨areaIndex (0,1,9),true,(103089/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 21,[116,
    30,
    84],⟨areaIndex (0,4,8),true,(172973/500000)⟩⟩,
    .regular ⟨.polynomial 22,[117,
    12,
    82],⟨areaIndex (0,5,8),true,(104279/250000)⟩⟩,
    .regular ⟨.polynomial 23,[21,
    19,
    11],⟨areaIndex (1,2,9),true,(171113/500000)⟩⟩,
    .regular ⟨.polynomial 24,[113,
    106,
    18],⟨areaIndex (1,3,8),true,(71121/200000)⟩⟩,
    .regular ⟨.polynomial 25,[98,
    14,
    85],⟨areaIndex (2,5,8),true,(172317/500000)⟩⟩,
    .regular ⟨.polynomial 26,[93,
    34,
    86],⟨areaIndex (3,5,8),true,(292311/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[90,
    26,
    86],⟨areaIndex (4,6,8),true,(291827/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[88,
    15,
    87],⟨areaIndex (5,6,8),true,(172353/500000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (5,6,8),true,(172353/500000)⟩,
    ⟨areaIndex (4,6,8),true,(291827/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(292311/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(172317/500000)⟩,
    ⟨areaIndex (1,3,8),true,(71121/200000)⟩,
    ⟨areaIndex (1,2,9),true,(171113/500000)⟩,
    ⟨areaIndex (0,5,8),true,(104279/250000)⟩,
    ⟨areaIndex (0,4,8),true,(172973/500000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 3,[148,
    41,
    147,
    6,
    130],⟨areaIndex (0,1,8),true,(5257/40000)⟩⟩,
    .regular ⟨.polynomial 4,[148,
    1,
    22,
    112,
    113],⟨areaIndex (0,6,8),true,(64537/500000)⟩⟩,
    .regular ⟨.polynomial 4,[149,
    2,
    23,
    113,
    128],⟨areaIndex (1,5,6),true,(82007/500000)⟩⟩,
    .regular ⟨.polynomial 29,[13,
    97,
    138,
    103,
    90],⟨areaIndex (3,4,5),true,(94113/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[12,
    98,
    23,
    104,
    18],⟨areaIndex (0,4,9),true,(16141/100000)⟩⟩,
    .regular ⟨.polynomial 5,[13,
    99,
    24,
    105,
    92],⟨areaIndex (3,5,9),true,(10721/100000)⟩⟩,
    .regular ⟨.polynomial 7,[39,
    103,
    10,
    115,
    123],⟨areaIndex (2,3,8),true,(97861/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[34,
    7,
    118,
    111,
    119],⟨areaIndex (2,6,8),true,(144621/1000000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (2,6,8),true,(144621/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(97861/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(10721/100000)⟩,
    ⟨areaIndex (0,4,9),true,(16141/100000)⟩,
    ⟨areaIndex (3,4,5),true,(94113/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(82007/500000)⟩,
    ⟨areaIndex (0,6,8),true,(64537/500000)⟩,
    ⟨areaIndex (0,1,8),true,(5257/40000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.support 9 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [19,
    144] ⟨areaIndex (0,2,3),true,(64611/500000)⟩,
    .support 10 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [14,
    123] ⟨areaIndex (1,2,3),true,(127149/1000000)⟩,
    .support 11 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [11,
    111] ⟨areaIndex (3,4,6),true,(20299/125000)⟩,
    .support 13 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [11,
    109] ⟨areaIndex (3,5,6),true,(32611/200000)⟩,
    .support 14 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    110] ⟨areaIndex (2,3,5),true,(163021/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[156,
    117,
    34,
    155,
    21,
    37,
    7],⟨areaIndex (3,6,9),true,(142397/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[153,
    2,
    35,
    152,
    9,
    114,
    108],⟨areaIndex (4,6,9),true,(106147/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[151,
    1,
    35,
    153,
    165,
    5,
    20],⟨areaIndex (1,2,6),true,(68809/500000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (1,2,6),true,(68809/500000)⟩,
    ⟨areaIndex (4,6,9),true,(106147/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(142397/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(163021/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(32611/200000)⟩,
    ⟨areaIndex (3,4,6),true,(20299/125000)⟩,
    ⟨areaIndex (1,2,3),true,(127149/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(64611/500000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,4,5,false⟩,[152,
    2,
    36,
    154,
    151,
    12,
    110],⟨areaIndex (4,5,6),true,(93237/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[145,
    106,
    141,
    36,
    164,
    14,
    128],⟨areaIndex (1,6,9),true,(6357/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,2,3,false⟩,[146,
    107,
    142,
    37,
    9,
    5,
    11],⟨areaIndex (2,3,9),true,(109703/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[141,
    123,
    16,
    3,
    23,
    12,
    21],⟨areaIndex (3,6,8),true,(170787/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[140,
    12,
    131,
    4,
    169,
    33,
    27],⟨areaIndex (0,4,6),true,(177241/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[141,
    13,
    132,
    5,
    169,
    33,
    27],⟨areaIndex (0,5,6),true,(38621/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[137,
    2,
    133,
    140,
    37,
    30,
    146],⟨areaIndex (0,6,9),true,(6637/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[124,
    115,
    119,
    123,
    32,
    158,
    29],⟨areaIndex (0,5,9),true,(58043/250000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (0,5,9),true,(58043/250000)⟩,
    ⟨areaIndex (0,6,9),true,(6637/50000)⟩,
    ⟨areaIndex (0,5,6),true,(38621/200000)⟩,
    ⟨areaIndex (0,4,6),true,(177241/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(170787/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(109703/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(6357/62500)⟩,
    ⟨areaIndex (4,5,6),true,(93237/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[125,
    116,
    120,
    124,
    11,
    131,
    27],⟨areaIndex (2,5,9),true,(9933/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[126,
    117,
    121,
    125,
    135,
    131,
    17],⟨areaIndex (2,6,9),true,(5179/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[127,
    118,
    122,
    126,
    14,
    9,
    26],⟨areaIndex (5,6,9),true,(159089/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[117,
    115,
    116,
    0,
    175,
    174,
    26],⟨areaIndex (0,1,9),true,(103321/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[118,
    116,
    117,
    1,
    16,
    126],⟨areaIndex (3,5,9),false,(344177/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[8,
    171,
    135],⟨areaIndex (0,2,4),true,(363241/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[8,
    172,
    134],⟨areaIndex (0,2,5),true,(75821/200000)⟩⟩,
    .regular ⟨.polynomial 17,[173,
    8,
    5],⟨areaIndex (0,2,9),true,(8233/25000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (0,2,9),true,(8233/25000)⟩,
    ⟨areaIndex (0,2,5),true,(75821/200000)⟩,
    ⟨areaIndex (0,2,4),true,(363241/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(344177/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(103321/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(159089/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(5179/50000)⟩,
    ⟨areaIndex (2,5,9),true,(9933/62500)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.polynomial 18,[11,
    170,
    21],⟨areaIndex (0,3,4),true,(432633/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[11,
    171,
    21],⟨areaIndex (0,3,5),true,(11229/25000)⟩⟩,
    .regular ⟨.polynomial 20,[172,
    11,
    20],⟨areaIndex (0,3,9),true,(368137/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[159,
    30,
    127],⟨areaIndex (0,4,8),true,(34741/100000)⟩⟩,
    .regular ⟨.polynomial 22,[160,
    12,
    125],⟨areaIndex (0,5,8),true,(104543/250000)⟩⟩,
    .regular ⟨.polynomial 23,[21,
    19,
    11],⟨areaIndex (1,2,9),true,(34291/100000)⟩⟩,
    .regular ⟨.polynomial 24,[156,
    149,
    18],⟨areaIndex (1,3,8),true,(356787/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[141,
    14,
    128],⟨areaIndex (2,5,8),true,(10779/31250)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (2,5,8),true,(10779/31250)⟩,
    ⟨areaIndex (1,3,8),true,(356787/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(34291/100000)⟩,
    ⟨areaIndex (0,5,8),true,(104543/250000)⟩,
    ⟨areaIndex (0,4,8),true,(34741/100000)⟩,
    ⟨areaIndex (0,3,9),true,(368137/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(11229/25000)⟩,
    ⟨areaIndex (0,3,4),true,(432633/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 26,[136,
    34,
    129],⟨areaIndex (3,5,8),true,(29321/100000)⟩⟩,
    .regular ⟨.polynomial 27,[133,
    26,
    129],⟨areaIndex (4,6,8),true,(292147/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[131,
    15,
    130],⟨areaIndex (5,6,8),true,(345089/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[191,
    41,
    190,
    6,
    173],⟨areaIndex (0,1,8),true,(5273/40000)⟩⟩,
    .regular ⟨.polynomial 4,[191,
    1,
    22,
    155,
    156],⟨areaIndex (0,6,8),true,(16169/125000)⟩⟩,
    .regular ⟨.polynomial 4,[192,
    2,
    23,
    156,
    171],⟨areaIndex (1,5,6),true,(10273/62500)⟩⟩,
    .regular ⟨.polynomial 29,[13,
    140,
    181,
    146,
    133],⟨areaIndex (3,4,5),true,(94317/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[12,
    141,
    23,
    147,
    18],⟨areaIndex (0,4,9),true,(162209/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,9),true,(162209/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(94317/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(10273/62500)⟩,
    ⟨areaIndex (0,6,8),true,(16169/125000)⟩,
    ⟨areaIndex (0,1,8),true,(5273/40000)⟩,
    ⟨areaIndex (5,6,8),true,(345089/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(292147/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(29321/100000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.polynomial 5,[13,
    142,
    24,
    148,
    135],⟨areaIndex (3,5,9),true,(26929/250000)⟩⟩,
    .regular ⟨.polynomial 7,[39,
    146,
    10,
    158,
    166],⟨areaIndex (2,3,8),true,(49103/500000)⟩⟩,
    .regular ⟨.polynomial 8,[34,
    7,
    161,
    154,
    162],⟨areaIndex (2,6,8),true,(29017/200000)⟩⟩,
    .support 9 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [19,
    187] ⟨areaIndex (0,2,3),true,(129527/1000000)⟩,
    .support 10 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [14,
    166] ⟨areaIndex (1,2,3),true,(31851/250000)⟩,
    .support 11 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [11,
    154] ⟨areaIndex (3,4,6),true,(16257/100000)⟩,
    .support 13 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [11,
    152] ⟨areaIndex (3,5,6),true,(40809/250000)⟩,
    .support 14 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    153] ⟨areaIndex (2,3,5),true,(4079/25000)⟩]
def state17 : List Endpoint := [⟨areaIndex (2,3,5),true,(4079/25000)⟩,
    ⟨areaIndex (3,5,6),true,(40809/250000)⟩,
    ⟨areaIndex (3,4,6),true,(16257/100000)⟩,
    ⟨areaIndex (1,2,3),true,(31851/250000)⟩,
    ⟨areaIndex (0,2,3),true,(129527/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(29017/200000)⟩,
    ⟨areaIndex (2,3,8),true,(49103/500000)⟩,
    ⟨areaIndex (3,5,9),true,(26929/250000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[199,
    160,
    34,
    198,
    21,
    37,
    7],⟨areaIndex (3,6,9),true,(1789/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[196,
    2,
    35,
    195,
    9,
    157,
    151],⟨areaIndex (4,6,9),true,(26579/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[194,
    1,
    35,
    196,
    208,
    5,
    20],⟨areaIndex (1,2,6),true,(68903/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,4,5,false⟩,[195,
    2,
    36,
    197,
    194,
    12,
    153],⟨areaIndex (4,5,6),true,(93281/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[188,
    149,
    184,
    36,
    207,
    14,
    171],⟨areaIndex (1,6,9),true,(25439/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,2,3,false⟩,[189,
    150,
    185,
    37,
    9,
    5,
    11],⟨areaIndex (2,3,9),true,(110017/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[184,
    166,
    16,
    3,
    23,
    12,
    21],⟨areaIndex (3,6,8),true,(85703/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[183,
    12,
    174,
    4,
    212,
    33,
    27],⟨areaIndex (0,4,6),true,(177699/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (0,4,6),true,(177699/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(85703/500000)⟩,
    ⟨areaIndex (2,3,9),true,(110017/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(25439/250000)⟩,
    ⟨areaIndex (4,5,6),true,(93281/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(68903/500000)⟩,
    ⟨areaIndex (4,6,9),true,(26579/250000)⟩,
    ⟨areaIndex (3,6,9),true,(1789/12500)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[184,
    13,
    175,
    5,
    212,
    33,
    27],⟨areaIndex (0,5,6),true,(193497/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[180,
    2,
    176,
    183,
    37,
    30,
    189],⟨areaIndex (0,6,9),true,(133047/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[167,
    158,
    162,
    166,
    32,
    201,
    29],⟨areaIndex (0,5,9),true,(232649/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[168,
    159,
    163,
    167,
    11,
    174,
    27],⟨areaIndex (2,5,9),true,(159017/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[169,
    160,
    164,
    168,
    178,
    174,
    17],⟨areaIndex (2,6,9),true,(4147/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[170,
    161,
    165,
    169,
    14,
    9,
    26],⟨areaIndex (5,6,9),true,(159231/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[160,
    158,
    159,
    0,
    218,
    217,
    26],⟨areaIndex (0,1,9),true,(51719/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[161,
    159,
    160,
    1,
    16,
    169],⟨areaIndex (3,5,9),false,(344149/1000000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (3,5,9),false,(344149/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(51719/500000)⟩,
    ⟨areaIndex (5,6,9),true,(159231/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(4147/40000)⟩,
    ⟨areaIndex (2,5,9),true,(159017/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(232649/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(133047/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(193497/1000000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 15,[8,
    214,
    178],⟨areaIndex (0,2,4),true,(363699/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[8,
    215,
    177],⟨areaIndex (0,2,5),true,(379497/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[216,
    8,
    5],⟨areaIndex (0,2,9),true,(164861/500000)⟩⟩,
    .regular ⟨.polynomial 18,[11,
    213,
    21],⟨areaIndex (0,3,4),true,(433269/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[11,
    214,
    21],⟨areaIndex (0,3,5),true,(449733/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[215,
    11,
    20],⟨areaIndex (0,3,9),true,(369167/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[202,
    30,
    170],⟨areaIndex (0,4,8),true,(348209/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[203,
    12,
    168],⟨areaIndex (0,5,8),true,(418649/1000000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,5,8),true,(418649/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(348209/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(369167/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(449733/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(433269/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(164861/500000)⟩,
    ⟨areaIndex (0,2,5),true,(379497/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(363699/1000000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 23,[21,
    19,
    11],⟨areaIndex (1,2,9),true,(343237/1000000)⟩⟩,
    .regular ⟨.polynomial 24,[199,
    192,
    18],⟨areaIndex (1,3,8),true,(178703/500000)⟩⟩,
    .regular ⟨.polynomial 25,[184,
    14,
    171],⟨areaIndex (2,5,8),true,(345017/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[179,
    34,
    172],⟨areaIndex (3,5,8),true,(73429/250000)⟩⟩,
    .regular ⟨.polynomial 27,[176,
    26,
    172],⟨areaIndex (4,6,8),true,(73079/250000)⟩⟩,
    .regular ⟨.polynomial 28,[174,
    15,
    173],⟨areaIndex (5,6,8),true,(345231/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[234,
    41,
    233,
    6,
    216],⟨areaIndex (0,1,8),true,(132007/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[234,
    1,
    22,
    198,
    199],⟨areaIndex (0,6,8),true,(129481/1000000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (0,6,8),true,(129481/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(132007/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(345231/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(73079/250000)⟩,
    ⟨areaIndex (3,5,8),true,(73429/250000)⟩,
    ⟨areaIndex (2,5,8),true,(345017/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(178703/500000)⟩,
    ⟨areaIndex (1,2,9),true,(343237/1000000)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 4,[235,
    2,
    23,
    199,
    214],⟨areaIndex (1,5,6),true,(164531/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[13,
    183,
    224,
    189,
    176],⟨areaIndex (3,4,5),true,(94431/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[12,
    184,
    23,
    190,
    18],⟨areaIndex (0,4,9),true,(162629/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[13,
    185,
    24,
    191,
    178],⟨areaIndex (3,5,9),true,(107987/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[39,
    189,
    10,
    201,
    209],⟨areaIndex (2,3,8),true,(98383/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[34,
    7,
    204,
    197,
    205],⟨areaIndex (2,6,8),true,(145303/1000000)⟩⟩,
    .support 9 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [19,
    230] ⟨areaIndex (0,2,3),true,(25937/200000)⟩,
    .support 10 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [14,
    209] ⟨areaIndex (1,2,3),true,(5101/40000)⟩]
def state22 : List Endpoint := [⟨areaIndex (1,2,3),true,(5101/40000)⟩,
    ⟨areaIndex (0,2,3),true,(25937/200000)⟩,
    ⟨areaIndex (2,6,8),true,(145303/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(98383/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(107987/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(162629/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(94431/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(164531/1000000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.support 11 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [11,
    197] ⟨areaIndex (3,4,6),true,(20333/125000)⟩,
    .support 13 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [11,
    195] ⟨areaIndex (3,5,6),true,(20413/125000)⟩,
    .support 14 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    196] ⟨areaIndex (2,3,5),true,(81601/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[242,
    203,
    34,
    241,
    21,
    37,
    7],⟨areaIndex (3,6,9),true,(71753/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[239,
    2,
    35,
    238,
    9,
    200,
    194],⟨areaIndex (4,6,9),true,(53201/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[237,
    1,
    35,
    239,
    251,
    5,
    20],⟨areaIndex (1,2,6),true,(68949/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,4,5,false⟩,[238,
    2,
    36,
    240,
    237,
    12,
    196],⟨areaIndex (4,5,6),true,(46653/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[231,
    192,
    227,
    36,
    250,
    14,
    214],⟨areaIndex (1,6,9),true,(6361/62500)⟩⟩]
def state23 : List Endpoint := [⟨areaIndex (1,6,9),true,(6361/62500)⟩,
    ⟨areaIndex (4,5,6),true,(46653/500000)⟩,
    ⟨areaIndex (1,2,6),true,(68949/500000)⟩,
    ⟨areaIndex (4,6,9),true,(53201/500000)⟩,
    ⟨areaIndex (3,6,9),true,(71753/500000)⟩,
    ⟨areaIndex (2,3,5),true,(81601/500000)⟩,
    ⟨areaIndex (3,5,6),true,(20413/125000)⟩,
    ⟨areaIndex (3,4,6),true,(20333/125000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),9,2,3,false⟩,[232,
    193,
    228,
    37,
    9,
    5,
    11],⟨areaIndex (2,3,9),true,(3443/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[227,
    209,
    16,
    3,
    23,
    12,
    21],⟨areaIndex (3,6,8),true,(171733/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[226,
    12,
    217,
    4,
    255,
    33,
    27],⟨areaIndex (0,4,6),true,(177947/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[227,
    13,
    218,
    5,
    255,
    33,
    27],⟨areaIndex (0,5,6),true,(193683/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[223,
    2,
    219,
    226,
    37,
    30,
    232],⟨areaIndex (0,6,9),true,(66611/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[210,
    201,
    205,
    209,
    32,
    244,
    29],⟨areaIndex (0,5,9),true,(46573/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[211,
    202,
    206,
    210,
    11,
    217,
    27],⟨areaIndex (2,5,9),true,(159043/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[212,
    203,
    207,
    211,
    221,
    217,
    17],⟨areaIndex (2,6,9),true,(2593/25000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (2,6,9),true,(2593/25000)⟩,
    ⟨areaIndex (2,5,9),true,(159043/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(46573/200000)⟩,
    ⟨areaIndex (0,6,9),true,(66611/500000)⟩,
    ⟨areaIndex (0,5,6),true,(193683/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(177947/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(171733/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(3443/31250)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[213,
    204,
    208,
    212,
    14,
    9,
    26],⟨areaIndex (5,6,9),true,(159289/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[203,
    201,
    202,
    0,
    261,
    260,
    26],⟨areaIndex (0,1,9),true,(103491/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[204,
    202,
    203,
    1,
    16,
    212],⟨areaIndex (3,5,9),false,(172069/500000)⟩⟩,
    .regular ⟨.polynomial 15,[8,
    257,
    221],⟨areaIndex (0,2,4),true,(363947/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[8,
    258,
    220],⟨areaIndex (0,2,5),true,(379683/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[259,
    8,
    5],⟨areaIndex (0,2,9),true,(164971/500000)⟩⟩,
    .regular ⟨.polynomial 18,[11,
    256,
    21],⟨areaIndex (0,3,4),true,(433611/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[11,
    257,
    21],⟨areaIndex (0,3,5),true,(449987/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (0,3,5),true,(449987/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(433611/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(164971/500000)⟩,
    ⟨areaIndex (0,2,5),true,(379683/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(363947/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(172069/500000)⟩,
    ⟨areaIndex (0,1,9),true,(103491/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(159289/1000000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.polynomial 20,[258,
    11,
    20],⟨areaIndex (0,3,9),true,(5777/15625)⟩⟩,
    .regular ⟨.polynomial 21,[245,
    30,
    213],⟨areaIndex (0,4,8),true,(348629/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[246,
    12,
    211],⟨areaIndex (0,5,8),true,(83773/200000)⟩⟩,
    .regular ⟨.polynomial 23,[21,
    19,
    11],⟨areaIndex (1,2,9),true,(171697/500000)⟩⟩,
    .regular ⟨.polynomial 24,[242,
    235,
    18],⟨areaIndex (1,3,8),true,(357733/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[227,
    14,
    214],⟨areaIndex (2,5,8),true,(345043/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[222,
    34,
    215],⟨areaIndex (3,5,8),true,(293987/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[219,
    26,
    215],⟨areaIndex (4,6,8),true,(146201/500000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (4,6,8),true,(146201/500000)⟩,
    ⟨areaIndex (3,5,8),true,(293987/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(345043/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(357733/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(171697/500000)⟩,
    ⟨areaIndex (0,5,8),true,(83773/200000)⟩,
    ⟨areaIndex (0,4,8),true,(348629/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(5777/15625)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 28,[217,
    15,
    216],⟨areaIndex (5,6,8),true,(345289/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[277,
    41,
    276,
    6,
    259],⟨areaIndex (0,1,8),true,(13209/100000)⟩⟩,
    .regular ⟨.polynomial 4,[277,
    1,
    22,
    241,
    242],⟨areaIndex (0,6,8),true,(129539/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[278,
    2,
    23,
    242,
    257],⟨areaIndex (1,5,6),true,(82303/500000)⟩⟩,
    .regular ⟨.polynomial 29,[13,
    226,
    267,
    232,
    219],⟨areaIndex (3,4,5),true,(23623/250000)⟩⟩,
    .regular ⟨.polynomial 5,[12,
    227,
    23,
    233,
    18],⟨areaIndex (0,4,9),true,(40711/250000)⟩⟩,
    .regular ⟨.polynomial 5,[13,
    228,
    24,
    234,
    221],⟨areaIndex (3,5,9),true,(54063/500000)⟩⟩,
    .regular ⟨.polynomial 7,[39,
    232,
    10,
    244,
    252],⟨areaIndex (2,3,8),true,(49237/500000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (2,3,8),true,(49237/500000)⟩,
    ⟨areaIndex (3,5,9),true,(54063/500000)⟩,
    ⟨areaIndex (0,4,9),true,(40711/250000)⟩,
    ⟨areaIndex (3,4,5),true,(23623/250000)⟩,
    ⟨areaIndex (1,5,6),true,(82303/500000)⟩,
    ⟨areaIndex (0,6,8),true,(129539/1000000)⟩,
    ⟨areaIndex (0,1,8),true,(13209/100000)⟩,
    ⟨areaIndex (5,6,8),true,(345289/1000000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 8,[34,
    7,
    247,
    240,
    248],⟨areaIndex (2,6,8),true,(72703/500000)⟩⟩,
    .support 9 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [19,
    273] ⟨areaIndex (0,2,3),true,(32443/250000)⟩,
    .support 10 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [14,
    252] ⟨areaIndex (1,2,3),true,(127583/1000000)⟩,
    .support 11 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [11,
    240] ⟨areaIndex (3,4,6),true,(20339/125000)⟩,
    .support 13 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [11,
    238] ⟨areaIndex (3,5,6),true,(163331/1000000)⟩,
    .support 14 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    239] ⟨areaIndex (2,3,5),true,(32643/200000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[285,
    246,
    34,
    284,
    21,
    37,
    7],⟨areaIndex (3,6,9),true,(35927/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[282,
    2,
    35,
    281,
    9,
    243,
    237],⟨areaIndex (4,6,9),true,(53223/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (4,6,9),true,(53223/500000)⟩,
    ⟨areaIndex (3,6,9),true,(35927/250000)⟩,
    ⟨areaIndex (2,3,5),true,(32643/200000)⟩,
    ⟨areaIndex (3,5,6),true,(163331/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(20339/125000)⟩,
    ⟨areaIndex (1,2,3),true,(127583/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(32443/250000)⟩,
    ⟨areaIndex (2,6,8),true,(72703/500000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[280,
    1,
    35,
    282,
    294,
    5,
    20],⟨areaIndex (1,2,6),true,(17243/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,4,5,false⟩,[281,
    2,
    36,
    283,
    280,
    12,
    239],⟨areaIndex (4,5,6),true,(2333/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[274,
    235,
    270,
    36,
    293,
    14,
    257],⟨areaIndex (1,6,9),true,(20357/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,2,3,false⟩,[275,
    236,
    271,
    37,
    9,
    5,
    11],⟨areaIndex (2,3,9),true,(6891/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[270,
    252,
    16,
    3,
    23,
    12,
    21],⟨areaIndex (3,6,8),true,(2686/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[269,
    12,
    260,
    4,
    298,
    33,
    27],⟨areaIndex (0,4,6),true,(178077/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[270,
    13,
    261,
    5,
    298,
    33,
    27],⟨areaIndex (0,5,6),true,(19377/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[266,
    2,
    262,
    269,
    37,
    30,
    275],⟨areaIndex (0,6,9),true,(66657/500000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (0,6,9),true,(66657/500000)⟩,
    ⟨areaIndex (0,5,6),true,(19377/100000)⟩,
    ⟨areaIndex (0,4,6),true,(178077/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(2686/15625)⟩,
    ⟨areaIndex (2,3,9),true,(6891/62500)⟩,
    ⟨areaIndex (1,6,9),true,(20357/200000)⟩,
    ⟨areaIndex (4,5,6),true,(2333/25000)⟩,
    ⟨areaIndex (1,2,6),true,(17243/125000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[253,
    244,
    248,
    252,
    32,
    287,
    29],⟨areaIndex (0,5,9),true,(232961/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[254,
    245,
    249,
    253,
    11,
    260,
    27],⟨areaIndex (2,5,9),true,(159051/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[255,
    246,
    250,
    254,
    264,
    260,
    17],⟨areaIndex (2,6,9),true,(103741/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[256,
    247,
    251,
    255,
    14,
    9,
    26],⟨areaIndex (5,6,9),true,(79657/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[246,
    244,
    245,
    0,
    304,
    303,
    26],⟨areaIndex (0,1,9),true,(20703/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[247,
    245,
    246,
    1,
    16,
    255],⟨areaIndex (3,5,9),false,(172067/500000)⟩⟩,
    .regular ⟨.polynomial 15,[8,
    300,
    264],⟨areaIndex (0,2,4),true,(364077/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[8,
    301,
    263],⟨areaIndex (0,2,5),true,(37977/100000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (0,2,5),true,(37977/100000)⟩,
    ⟨areaIndex (0,2,4),true,(364077/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(172067/500000)⟩,
    ⟨areaIndex (0,1,9),true,(20703/200000)⟩,
    ⟨areaIndex (5,6,9),true,(79657/500000)⟩,
    ⟨areaIndex (2,6,9),true,(103741/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(159051/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(232961/1000000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 17,[302,
    8,
    5],⟨areaIndex (0,2,9),true,(66011/200000)⟩⟩,
    .regular ⟨.polynomial 18,[11,
    299,
    21],⟨areaIndex (0,3,4),true,(433789/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[11,
    300,
    21],⟨areaIndex (0,3,5),true,(450101/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[301,
    11,
    20],⟨areaIndex (0,3,9),true,(185011/500000)⟩⟩,
    .regular ⟨.polynomial 21,[288,
    30,
    256],⟨areaIndex (0,4,8),true,(87211/250000)⟩⟩,
    .regular ⟨.polynomial 22,[289,
    12,
    254],⟨areaIndex (0,5,8),true,(418961/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[21,
    19,
    11],⟨areaIndex (1,2,9),true,(34347/100000)⟩⟩,
    .regular ⟨.polynomial 24,[285,
    278,
    18],⟨areaIndex (1,3,8),true,(22369/62500)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (1,3,8),true,(22369/62500)⟩,
    ⟨areaIndex (1,2,9),true,(34347/100000)⟩,
    ⟨areaIndex (0,5,8),true,(418961/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(87211/250000)⟩,
    ⟨areaIndex (0,3,9),true,(185011/500000)⟩,
    ⟨areaIndex (0,3,5),true,(450101/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(433789/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(66011/200000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 25,[270,
    14,
    257],⟨areaIndex (2,5,8),true,(345051/1000000)⟩⟩,
    .regular ⟨.polynomial 26,[265,
    34,
    258],⟨areaIndex (3,5,8),true,(147063/500000)⟩⟩,
    .regular ⟨.polynomial 27,[262,
    26,
    258],⟨areaIndex (4,6,8),true,(146223/500000)⟩⟩,
    .regular ⟨.polynomial 28,[260,
    15,
    259],⟨areaIndex (5,6,8),true,(172657/500000)⟩⟩,
    .regular ⟨.polynomial 3,[320,
    41,
    319,
    6,
    302],⟨areaIndex (0,1,8),true,(132127/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[320,
    1,
    22,
    284,
    285],⟨areaIndex (0,6,8),true,(64783/500000)⟩⟩,
    .regular ⟨.polynomial 4,[321,
    2,
    23,
    285,
    300],⟨areaIndex (1,5,6),true,(1029/6250)⟩⟩,
    .regular ⟨.polynomial 29,[13,
    269,
    310,
    275,
    262],⟨areaIndex (3,4,5),true,(23631/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (3,4,5),true,(23631/250000)⟩,
    ⟨areaIndex (1,5,6),true,(1029/6250)⟩,
    ⟨areaIndex (0,6,8),true,(64783/500000)⟩,
    ⟨areaIndex (0,1,8),true,(132127/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(172657/500000)⟩,
    ⟨areaIndex (4,6,8),true,(146223/500000)⟩,
    ⟨areaIndex (3,5,8),true,(147063/500000)⟩,
    ⟨areaIndex (2,5,8),true,(345051/1000000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 5,[12,
    270,
    23,
    276,
    18],⟨areaIndex (0,4,9),true,(20369/125000)⟩⟩,
    .regular ⟨.polynomial 5,[13,
    271,
    24,
    277,
    264],⟨areaIndex (3,5,9),true,(27049/250000)⟩⟩,
    .regular ⟨.polynomial 7,[39,
    275,
    10,
    287,
    295],⟨areaIndex (2,3,8),true,(2463/25000)⟩⟩,
    .regular ⟨.polynomial 8,[34,
    7,
    290,
    283,
    291],⟨areaIndex (2,6,8),true,(9091/62500)⟩⟩,
    .support 9 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [19,
    316] ⟨areaIndex (0,2,3),true,(16227/125000)⟩,
    .support 10 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [14,
    295] ⟨areaIndex (1,2,3),true,(31903/250000)⟩,
    .support 11 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [11,
    283] ⟨areaIndex (3,4,6),true,(10171/62500)⟩,
    .support 13 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [11,
    281] ⟨areaIndex (3,5,6),true,(163343/1000000)⟩]
def state33 : List Endpoint := [⟨areaIndex (3,5,6),true,(163343/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(10171/62500)⟩,
    ⟨areaIndex (1,2,3),true,(31903/250000)⟩,
    ⟨areaIndex (0,2,3),true,(16227/125000)⟩,
    ⟨areaIndex (2,6,8),true,(9091/62500)⟩,
    ⟨areaIndex (2,3,8),true,(2463/25000)⟩,
    ⟨areaIndex (3,5,9),true,(27049/250000)⟩,
    ⟨areaIndex (0,4,9),true,(20369/125000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.support 14 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    282] ⟨areaIndex (2,3,5),true,(81609/500000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[328,
    289,
    34,
    327,
    21,
    37,
    7],⟨areaIndex (3,6,9),true,(143811/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[325,
    2,
    35,
    324,
    9,
    286,
    280],⟨areaIndex (4,6,9),true,(106467/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[323,
    1,
    35,
    325,
    337,
    5,
    20],⟨areaIndex (1,2,6),true,(68983/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,4,5,false⟩,[324,
    2,
    36,
    326,
    323,
    12,
    282],⟨areaIndex (4,5,6),true,(93327/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[317,
    278,
    313,
    36,
    336,
    14,
    300],⟨areaIndex (1,6,9),true,(101789/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,2,3,false⟩,[318,
    279,
    314,
    37,
    9,
    5,
    11],⟨areaIndex (2,3,9),true,(110297/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[313,
    295,
    16,
    3,
    23,
    12,
    21],⟨areaIndex (3,6,8),true,(21499/125000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (3,6,8),true,(21499/125000)⟩,
    ⟨areaIndex (2,3,9),true,(110297/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(101789/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(93327/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(68983/500000)⟩,
    ⟨areaIndex (4,6,9),true,(106467/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(143811/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(81609/500000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[312,
    12,
    303,
    4,
    341,
    33,
    27],⟨areaIndex (0,4,6),true,(5567/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[313,
    13,
    304,
    5,
    341,
    33,
    27],⟨areaIndex (0,5,6),true,(19381/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[309,
    2,
    305,
    312,
    37,
    30,
    318],⟨areaIndex (0,6,9),true,(66681/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[296,
    287,
    291,
    295,
    32,
    330,
    29],⟨areaIndex (0,5,9),true,(58251/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[297,
    288,
    292,
    296,
    11,
    303,
    27],⟨areaIndex (2,5,9),true,(79527/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[298,
    289,
    293,
    297,
    307,
    303,
    17],⟨areaIndex (2,6,9),true,(103751/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[299,
    290,
    294,
    298,
    14,
    9,
    26],⟨areaIndex (5,6,9),true,(79663/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[289,
    287,
    288,
    0,
    347,
    346,
    26],⟨areaIndex (0,1,9),true,(51763/500000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (0,1,9),true,(51763/500000)⟩,
    ⟨areaIndex (5,6,9),true,(79663/500000)⟩,
    ⟨areaIndex (2,6,9),true,(103751/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(79527/500000)⟩,
    ⟨areaIndex (0,5,9),true,(58251/250000)⟩,
    ⟨areaIndex (0,6,9),true,(66681/500000)⟩,
    ⟨areaIndex (0,5,6),true,(19381/100000)⟩,
    ⟨areaIndex (0,4,6),true,(5567/31250)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[290,
    288,
    289,
    1,
    16,
    298],⟨areaIndex (3,5,9),false,(86033/250000)⟩⟩,
    .regular ⟨.polynomial 15,[8,
    343,
    307],⟨areaIndex (0,2,4),true,(22759/62500)⟩⟩,
    .regular ⟨.polynomial 16,[8,
    344,
    306],⟨areaIndex (0,2,5),true,(37981/100000)⟩⟩,
    .regular ⟨.polynomial 17,[345,
    8,
    5],⟨areaIndex (0,2,9),true,(330113/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[11,
    342,
    21],⟨areaIndex (0,3,4),true,(10847/25000)⟩⟩,
    .regular ⟨.polynomial 19,[11,
    343,
    21],⟨areaIndex (0,3,5),true,(450153/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[344,
    11,
    20],⟨areaIndex (0,3,9),true,(370173/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[331,
    30,
    299],⟨areaIndex (0,4,8),true,(43619/125000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,4,8),true,(43619/125000)⟩,
    ⟨areaIndex (0,3,9),true,(370173/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(450153/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(10847/25000)⟩,
    ⟨areaIndex (0,2,9),true,(330113/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(37981/100000)⟩,
    ⟨areaIndex (0,2,4),true,(22759/62500)⟩,
    ⟨areaIndex (3,5,9),false,(86033/250000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.polynomial 22,[332,
    12,
    297],⟨areaIndex (0,5,8),true,(104751/250000)⟩⟩,
    .regular ⟨.polynomial 23,[21,
    19,
    11],⟨areaIndex (1,2,9),true,(171753/500000)⟩⟩,
    .regular ⟨.polynomial 24,[328,
    321,
    18],⟨areaIndex (1,3,8),true,(44749/125000)⟩⟩,
    .regular ⟨.polynomial 25,[313,
    14,
    300],⟨areaIndex (2,5,8),true,(172527/500000)⟩⟩,
    .regular ⟨.polynomial 26,[308,
    34,
    301],⟨areaIndex (3,5,8),true,(73549/250000)⟩⟩,
    .regular ⟨.polynomial 27,[305,
    26,
    301],⟨areaIndex (4,6,8),true,(292467/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[303,
    15,
    302],⟨areaIndex (5,6,8),true,(172663/500000)⟩⟩,
    .regular ⟨.polynomial 3,[363,
    41,
    362,
    6,
    345],⟨areaIndex (0,1,8),true,(8259/62500)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,1,8),true,(8259/62500)⟩,
    ⟨areaIndex (5,6,8),true,(172663/500000)⟩,
    ⟨areaIndex (4,6,8),true,(292467/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(73549/250000)⟩,
    ⟨areaIndex (2,5,8),true,(172527/500000)⟩,
    ⟨areaIndex (1,3,8),true,(44749/125000)⟩,
    ⟨areaIndex (1,2,9),true,(171753/500000)⟩,
    ⟨areaIndex (0,5,8),true,(104751/250000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 4,[363,
    1,
    22,
    327,
    342],⟨areaIndex (1,5,6),true,(10291/62500)⟩⟩,
    .regular ⟨.polynomial 29,[12,
    311,
    352,
    317,
    304],⟨areaIndex (3,4,5),true,(4727/50000)⟩⟩,
    .regular ⟨.polynomial 5,[11,
    312,
    22,
    318,
    17],⟨areaIndex (0,4,9),true,(32601/200000)⟩⟩,
    .regular ⟨.polynomial 5,[12,
    313,
    23,
    319,
    306],⟨areaIndex (3,5,9),true,(108231/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[38,
    317,
    9,
    329,
    337],⟨areaIndex (2,3,8),true,(6159/62500)⟩⟩,
    .regular ⟨.polynomial 8,[33,
    6,
    332,
    325,
    333],⟨areaIndex (2,6,8),true,(145479/1000000)⟩⟩,
    .support 9 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [18,
    358] ⟨areaIndex (0,2,3),true,(129839/1000000)⟩,
    .support 10 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [13,
    337] ⟨areaIndex (1,2,3),true,(1021/8000)⟩]
def state38 : List Endpoint := [⟨areaIndex (1,2,3),true,(1021/8000)⟩,
    ⟨areaIndex (0,2,3),true,(129839/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(145479/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(6159/62500)⟩,
    ⟨areaIndex (3,5,9),true,(108231/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(32601/200000)⟩,
    ⟨areaIndex (3,4,5),true,(4727/50000)⟩,
    ⟨areaIndex (1,5,6),true,(10291/62500)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.support 11 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [10,
    325] ⟨areaIndex (3,4,6),true,(40687/250000)⟩,
    .support 13 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [10,
    323] ⟨areaIndex (3,5,6),true,(40837/250000)⟩,
    .support 14 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [14,
    324] ⟨areaIndex (2,3,5),true,(8161/50000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[370,
    331,
    33,
    369,
    20,
    36,
    7],⟨areaIndex (3,6,9),true,(143863/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,4,9,true⟩,[367,
    2,
    34,
    366,
    9,
    328,
    322],⟨areaIndex (4,6,9),true,(53239/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[365,
    1,
    34,
    367,
    379,
    5,
    19],⟨areaIndex (1,2,6),true,(137977/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,4,5,false⟩,[366,
    2,
    35,
    368,
    365,
    12,
    324],⟨areaIndex (4,5,6),true,(9333/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[359,
    320,
    355,
    35,
    378,
    14,
    342],⟨areaIndex (1,6,9),true,(101791/1000000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (1,6,9),true,(101791/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(9333/100000)⟩,
    ⟨areaIndex (1,2,6),true,(137977/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(53239/500000)⟩,
    ⟨areaIndex (3,6,9),true,(143863/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(8161/50000)⟩,
    ⟨areaIndex (3,5,6),true,(40837/250000)⟩,
    ⟨areaIndex (3,4,6),true,(40687/250000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.barycentric ⟨(0,8,5),9,2,3,false⟩,[360,
    321,
    356,
    36,
    9,
    5,
    11],⟨areaIndex (2,3,9),true,(55159/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[355,
    337,
    16,
    3,
    22,
    12,
    20],⟨areaIndex (3,6,8),true,(43009/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[354,
    12,
    345,
    4,
    383,
    32,
    26],⟨areaIndex (0,4,6),true,(89089/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[355,
    13,
    346,
    5,
    383,
    32,
    26],⟨areaIndex (0,5,6),true,(193829/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[351,
    2,
    347,
    354,
    36,
    29,
    360],⟨areaIndex (0,6,9),true,(66693/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[338,
    329,
    333,
    337,
    31,
    372,
    28],⟨areaIndex (0,5,9),true,(233023/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[339,
    330,
    334,
    338,
    348,
    344,
    16],⟨areaIndex (2,6,9),true,(25939/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[340,
    331,
    335,
    339,
    13,
    8,
    24],⟨areaIndex (5,6,9),true,(159331/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (5,6,9),true,(159331/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(25939/250000)⟩,
    ⟨areaIndex (0,5,9),true,(233023/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(66693/500000)⟩,
    ⟨areaIndex (0,5,6),true,(193829/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(89089/500000)⟩,
    ⟨areaIndex (3,6,8),true,(43009/250000)⟩,
    ⟨areaIndex (2,3,9),true,(55159/500000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,0,1,false⟩,[330,
    328,
    329,
    0,
    388,
    387,
    24],⟨areaIndex (0,1,9),true,(103531/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[6,
    383,
    347],⟨areaIndex (0,2,4),true,(182089/500000)⟩⟩,
    .regular ⟨.polynomial 16,[6,
    384,
    346],⟨areaIndex (0,2,5),true,(379829/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[385,
    6,
    4],⟨areaIndex (0,2,9),true,(165071/500000)⟩⟩,
    .regular ⟨.polynomial 18,[9,
    382,
    19],⟨areaIndex (0,3,4),true,(216963/500000)⟩⟩,
    .regular ⟨.polynomial 19,[9,
    383,
    19],⟨areaIndex (0,3,5),true,(450177/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[384,
    9,
    18],⟨areaIndex (0,3,9),true,(370249/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[371,
    28,
    339],⟨areaIndex (0,4,8),true,(69801/200000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (0,4,8),true,(69801/200000)⟩,
    ⟨areaIndex (0,3,9),true,(370249/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(450177/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(216963/500000)⟩,
    ⟨areaIndex (0,2,9),true,(165071/500000)⟩,
    ⟨areaIndex (0,2,5),true,(379829/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(182089/500000)⟩,
    ⟨areaIndex (0,1,9),true,(103531/1000000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 22,[372,
    10,
    337],⟨areaIndex (0,5,8),true,(419023/1000000)⟩⟩,
    .regular ⟨.polynomial 23,[19,
    17,
    10],⟨areaIndex (1,2,9),true,(85881/250000)⟩⟩,
    .regular ⟨.polynomial 24,[368,
    361,
    16],⟨areaIndex (1,3,8),true,(89509/250000)⟩⟩,
    .regular ⟨.polynomial 26,[347,
    31,
    340],⟨areaIndex (3,5,8),true,(294231/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[344,
    23,
    340],⟨areaIndex (4,6,8),true,(146239/500000)⟩⟩,
    .regular ⟨.polynomial 28,[342,
    13,
    341],⟨areaIndex (5,6,8),true,(345331/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[401,
    0,
    18,
    365,
    380],⟨areaIndex (1,5,6),true,(164663/1000000)⟩⟩,
    .regular ⟨.polynomial 29,[10,
    349,
    390,
    355,
    342],⟨areaIndex (3,4,5),true,(94549/1000000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (3,4,5),true,(94549/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(164663/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(345331/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(146239/500000)⟩,
    ⟨areaIndex (3,5,8),true,(294231/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(89509/250000)⟩,
    ⟨areaIndex (1,2,9),true,(85881/250000)⟩,
    ⟨areaIndex (0,5,8),true,(419023/1000000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.regular ⟨.polynomial 5,[9,
    350,
    18,
    356,
    343],⟨areaIndex (3,5,9),true,(13531/125000)⟩⟩,
    .regular ⟨.polynomial 7,[33,
    354,
    6,
    366,
    374],⟨areaIndex (2,3,8),true,(24639/250000)⟩⟩,
    .regular ⟨.polynomial 8,[28,
    4,
    369,
    362,
    370],⟨areaIndex (2,6,8),true,(145491/1000000)⟩⟩,
    .support 9 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [15,
    395] ⟨areaIndex (0,2,3),true,(2597/20000)⟩,
    .support 10 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [10,
    374] ⟨areaIndex (1,2,3),true,(7977/62500)⟩,
    .support 11 ⟨areaIndex (4,6,8),areaIndex (3,4,8),areaIndex (3,4,6),(1023/1000)⟩ [8,
    362] ⟨areaIndex (3,4,6),true,(81377/500000)⟩,
    .support 13 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [8,
    360] ⟨areaIndex (3,5,6),true,(163351/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[406,
    367,
    27,
    405,
    16,
    30,
    6],⟨areaIndex (3,6,9),true,(143889/1000000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (3,6,9),true,(143889/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(163351/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(81377/500000)⟩,
    ⟨areaIndex (1,2,3),true,(7977/62500)⟩,
    ⟨areaIndex (0,2,3),true,(2597/20000)⟩,
    ⟨areaIndex (2,6,8),true,(145491/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(24639/250000)⟩,
    ⟨areaIndex (3,5,9),true,(13531/125000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[400,
    0,
    27,
    402,
    414,
    3,
    14],⟨areaIndex (1,2,6),true,(137983/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,4,5,false⟩,[401,
    1,
    28,
    403,
    400,
    9,
    359],⟨areaIndex (4,5,6),true,(23333/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[394,
    355,
    390,
    28,
    413,
    11,
    377],⟨areaIndex (1,6,9),true,(3181/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,2,3,false⟩,[395,
    356,
    391,
    29,
    7,
    40,
    9],⟨areaIndex (2,3,9),true,(110329/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,8,false⟩,[390,
    372,
    13,
    3,
    17,
    10,
    16],⟨areaIndex (3,6,8),true,(172059/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,4,true⟩,[389,
    10,
    380,
    4,
    418,
    27,
    21],⟨areaIndex (0,4,6),true,(35639/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[390,
    11,
    381,
    5,
    418,
    27,
    21],⟨areaIndex (0,5,6),true,(96919/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,0,9,true⟩,[386,
    2,
    382,
    389,
    30,
    24,
    395],⟨areaIndex (0,6,9),true,(66699/500000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (0,6,9),true,(66699/500000)⟩,
    ⟨areaIndex (0,5,6),true,(96919/500000)⟩,
    ⟨areaIndex (0,4,6),true,(35639/200000)⟩,
    ⟨areaIndex (3,6,8),true,(172059/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(110329/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(3181/31250)⟩,
    ⟨areaIndex (4,5,6),true,(23333/250000)⟩,
    ⟨areaIndex (1,2,6),true,(137983/1000000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[373,
    364,
    368,
    372,
    26,
    407,
    23],⟨areaIndex (0,5,9),true,(29129/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,6,true⟩,[374,
    365,
    369,
    373,
    383,
    379,
    14],⟨areaIndex (2,6,9),true,(51879/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[375,
    366,
    370,
    374,
    11,
    8,
    20],⟨areaIndex (5,6,9),true,(79667/500000)⟩⟩,
    .regular ⟨.polynomial 16,[4,
    417,
    379],⟨areaIndex (0,2,5),true,(189919/500000)⟩⟩,
    .regular ⟨.polynomial 18,[6,
    414,
    14],⟨areaIndex (0,3,4),true,(433949/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[6,
    415,
    14],⟨areaIndex (0,3,5),true,(450189/1000000)⟩⟩,
    .regular ⟨.polynomial 20,[416,
    6,
    14],⟨areaIndex (0,3,9),true,(370287/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[403,
    6,
    368],⟨areaIndex (0,5,8),true,(52379/125000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (0,5,8),true,(52379/125000)⟩,
    ⟨areaIndex (0,3,9),true,(370287/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(450189/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(433949/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(189919/500000)⟩,
    ⟨areaIndex (5,6,9),true,(79667/500000)⟩,
    ⟨areaIndex (2,6,9),true,(51879/500000)⟩,
    ⟨areaIndex (0,5,9),true,(29129/125000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.polynomial 23,[15,
    13,
    6],⟨areaIndex (1,2,9),true,(343533/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[370,
    6,
    369],⟨areaIndex (5,6,8),true,(172667/500000)⟩⟩,
    .regular ⟨.polynomial 29,[5,
    376,
    417,
    382,
    369],⟨areaIndex (3,4,5),true,(94553/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[4,
    377,
    10,
    383,
    370],⟨areaIndex (3,5,9),true,(3383/31250)⟩⟩,
    .regular ⟨.polynomial 8,[19,
    2,
    395,
    388,
    396],⟨areaIndex (2,6,8),true,(145497/1000000)⟩⟩,
    .support 10 ⟨areaIndex (1,2,9),areaIndex (1,3,9),areaIndex (1,2,3),(1023/1000)⟩ [4,
    399] ⟨areaIndex (1,2,3),true,(25527/200000)⟩,
    .support 13 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [4,
    384] ⟨areaIndex (3,5,6),true,(20419/125000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,9,false⟩,[430,
    391,
    16,
    429,
    8,
    19,
    3],⟨areaIndex (3,6,9),true,(71951/500000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (3,6,9),true,(71951/500000)⟩,
    ⟨areaIndex (3,5,6),true,(20419/125000)⟩,
    ⟨areaIndex (1,2,3),true,(25527/200000)⟩,
    ⟨areaIndex (2,6,8),true,(145497/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(3383/31250)⟩,
    ⟨areaIndex (3,4,5),true,(94553/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(172667/500000)⟩,
    ⟨areaIndex (1,2,9),true,(343533/1000000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.barycentric ⟨(0,3,9),6,1,2,false⟩,[424,
    0,
    16,
    426,
    438,
    2,
    7],⟨areaIndex (1,2,6),true,(27597/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,9),6,4,5,false⟩,[425,
    1,
    17,
    427,
    424,
    6,
    383],⟨areaIndex (4,5,6),true,(93333/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,8),6,0,5,true⟩,[410,
    5,
    401,
    1,
    438,
    14,
    10],⟨areaIndex (0,5,6),true,(96921/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[392,
    383,
    387,
    391,
    13,
    426,
    11],⟨areaIndex (0,5,9),true,(233037/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[393,
    384,
    388,
    392,
    5,
    2,
    10],⟨areaIndex (5,6,9),true,(19917/125000)⟩⟩,
    .regular ⟨.polynomial 28,[382,
    0,
    381],⟨areaIndex (5,6,8),true,(43167/125000)⟩⟩,
    .regular ⟨.polynomial 4,[441,
    0,
    3,
    405,
    420],⟨areaIndex (1,5,6),true,(164669/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,6,false⟩,[423,
    384,
    419,
    3,
    442,
    0,
    406],⟨areaIndex (1,6,9),true,(101793/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (1,6,9),true,(101793/1000000)⟩,
    ⟨areaIndex (1,5,6),true,(164669/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(43167/125000)⟩,
    ⟨areaIndex (5,6,9),true,(19917/125000)⟩,
    ⟨areaIndex (0,5,9),true,(233037/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(96921/500000)⟩,
    ⟨areaIndex (4,5,6),true,(93333/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(27597/200000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def bounds : List Endpoint := state47

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage35Coordinates.final_holds S ht hg
  have hs := Context12.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed62 S ht hg hbox hs,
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
  exact h48

theorem bound1188 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context12.given) :
    (⟨areaIndex (1,6,9),true,(101793/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage35Areas
