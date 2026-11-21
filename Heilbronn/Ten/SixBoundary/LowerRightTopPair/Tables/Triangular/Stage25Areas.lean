module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage24Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage25Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 25 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage25Areas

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
local notation "facts" => Context9.facts

theorem previous24 (hg : AllHold (SFact.Holds W) Context9.given) :
    AllHold (SFact.Holds W) Context8.given := by
  have hn : Context8.given.all (Context9.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(424674951151/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (424674951151/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(644104159/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (644104159/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(146001/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1089 S ht (previous24 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),false,(261434072649/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,9) true false [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12])] (261434072649/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(80147/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1369 S ht (previous24 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(687568497797/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (687568497797/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),false,(209751237561/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,7) true false [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8])] (209751237561/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(100299/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1379 S ht (previous24 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(889381996369/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (889381996369/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(175663/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1365 S ht (previous24 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(386263/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1319 S ht (previous24 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),false,(861983/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,5) true false [((1),[5]),
    ((-1),[0])] (861983/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(14363/31250)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (14363/31250)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(197479/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1094 S ht (previous24 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(20054809989/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (20054809989/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(340903/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1095 S ht (previous24 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),false,(34663501511/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,9) true false [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12])] (34663501511/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(41761/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1259 S ht (previous24 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(73853/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1162 S ht (previous24 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),false,(655197366363/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,8) false false [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10])] (655197366363/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),false,(465137/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound336 S ht (previous24 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),false,(148801539341/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,6) false false [((1),[5,6]),
    ((-1),[0,6])] (148801539341/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(15651/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1313 S ht (previous24 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(393543/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1218 S ht (previous24 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(338299/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1219 S ht (previous24 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,3)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),false,(12752753321/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,3) true false [((1),[2,3]),
    ((-1),[1,3])] (12752753321/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(2973/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound395 S ht (previous24 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(18837/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound464 S ht (previous24 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(29327/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1359 S ht (previous24 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(38171/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound274 S ht (previous24 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(15527/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1073 S ht (previous24 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(318867/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound753 S ht (previous24 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),false,(257736286217/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,5) true false [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1])] (257736286217/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(2973/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound396 S ht (previous24 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(22796440363/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (22796440363/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(18837/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound466 S ht (previous24 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(13857/20000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((13857/20000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),false,(499090553/500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,8) false false [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5])] (499090553/500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(33109/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound818 S ht (previous24 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(53001/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1079 S ht (previous24 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(58117/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1153 S ht (previous24 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),false,(4348579359/12500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,8,9) true false [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11])] (4348579359/12500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(1837/10000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1376 S ht (previous24 hg)

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(27929/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1293 S ht (previous24 hg)

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),false,(44248743841/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,3,8) true false [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])] (44248743841/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(9521/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1373 S ht (previous24 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),false,(499717329623/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,5,8) false false [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5])] (499717329623/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(34271/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1372 S ht (previous24 hg)

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(24473/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1174 S ht (previous24 hg)

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(6241/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1363 S ht (previous24 hg)

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),false,(399262250309/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,7) true false [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((1),[]),
    ((1),[3,8])] (399262250309/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(4402/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1166 S ht (previous24 hg)

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(404698212123/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (404698212123/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),false,(538736239779/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,7) true false [((-1),[9]),
    ((-1),[5,8]),
    ((1),[5]),
    ((1),[3,8])] (538736239779/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,8),false,(582009/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,5,8) false false [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])] (582009/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),true,(99453/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1177 S ht (previous24 hg)

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(5983/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1111 S ht (previous24 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(29591/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1290 S ht (previous24 hg)

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(140747/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1168 S ht (previous24 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(119539/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1004 S ht (previous24 hg)

theorem seed88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),false,(864777/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (5,7,8) true false [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10])] (864777/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed89 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(127273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1151 S ht (previous24 hg)

theorem seed90 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed91 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed92 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given)
    (hbox : Box.Holds Stage25Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(47747/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage24Areas.bound1113 S ht (previous24 hg)

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(47747/500000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,8,9),true,(93/1000)⟩,
    ⟨areaIndex (5,7,9),true,(127273/1000000)⟩,
    ⟨areaIndex (5,7,8),false,(864777/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(119539/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(140747/500000)⟩,
    ⟨areaIndex (4,6,8),true,(29591/100000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),true,(5983/62500)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,5,9),true,(99453/1000000)⟩,
    ⟨areaIndex (3,5,8),false,(582009/1000000)⟩,
    ⟨areaIndex (3,5,7),false,(538736239779/1000000000000)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(404698212123/1000000000000)⟩,
    ⟨areaIndex (3,4,8),true,(4402/15625)⟩,
    ⟨areaIndex (3,4,7),false,(399262250309/1000000000000)⟩,
    ⟨areaIndex (2,8,9),true,(6241/62500)⟩,
    ⟨areaIndex (2,7,8),true,(24473/250000)⟩,
    ⟨areaIndex (2,5,9),true,(34271/250000)⟩,
    ⟨areaIndex (2,5,8),false,(499717329623/500000000000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),true,(9521/31250)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),false,(44248743841/125000000000)⟩,
    ⟨areaIndex (2,3,8),true,(27929/250000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(1837/10000)⟩,
    ⟨areaIndex (1,8,9),false,(4348579359/12500000000)⟩,
    ⟨areaIndex (1,7,9),true,(58117/500000)⟩,
    ⟨areaIndex (1,6,9),true,(53001/500000)⟩,
    ⟨areaIndex (1,5,9),true,(33109/100000)⟩,
    ⟨areaIndex (1,5,8),false,(499090553/500000000)⟩,
    ⟨areaIndex (1,5,8),true,(13857/20000)⟩,
    ⟨areaIndex (1,5,7),true,(18837/62500)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(22796440363/31250000000)⟩,
    ⟨areaIndex (1,4,7),true,(2973/20000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),false,(257736286217/500000000000)⟩,
    ⟨areaIndex (1,4,5),true,(318867/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(15527/125000)⟩,
    ⟨areaIndex (1,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,4),true,(38171/200000)⟩,
    ⟨areaIndex (1,2,9),true,(29327/250000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(18837/62500)⟩,
    ⟨areaIndex (1,2,4),true,(2973/20000)⟩,
    ⟨areaIndex (1,2,3),false,(12752753321/31250000000)⟩,
    ⟨areaIndex (1,2,3),true,(93/1000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(338299/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(393543/1000000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(15651/100000)⟩,
    ⟨areaIndex (0,5,6),false,(148801539341/500000000000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),false,(465137/1000000)⟩,
    ⟨areaIndex (0,4,8),false,(655197366363/1000000000000)⟩,
    ⟨areaIndex (0,4,8),true,(73853/200000)⟩,
    ⟨areaIndex (0,4,7),true,(41761/125000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),false,(34663501511/62500000000)⟩,
    ⟨areaIndex (0,3,9),true,(340903/1000000)⟩,
    ⟨areaIndex (0,3,8),false,(20054809989/31250000000)⟩,
    ⟨areaIndex (0,3,8),true,(197479/500000)⟩,
    ⟨areaIndex (0,3,7),false,(14363/31250)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),false,(861983/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(279/1000)⟩,
    ⟨areaIndex (0,3,4),true,(386263/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(175663/500000)⟩,
    ⟨areaIndex (0,2,8),false,(889381996369/1000000000000)⟩,
    ⟨areaIndex (0,2,8),true,(100299/250000)⟩,
    ⟨areaIndex (0,2,7),false,(209751237561/500000000000)⟩,
    ⟨areaIndex (0,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(687568497797/1000000000000)⟩,
    ⟨areaIndex (0,2,3),true,(80147/500000)⟩,
    ⟨areaIndex (0,1,9),false,(261434072649/500000000000)⟩,
    ⟨areaIndex (0,1,9),true,(146001/500000)⟩,
    ⟨areaIndex (0,1,8),false,(644104159/1000000000)⟩,
    ⟨areaIndex (0,1,7),true,(93/1000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(424674951151/1000000000000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .fan (0,3,8) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (0,5,8) 9
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .fan (1,4,5) 6
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .fan (2,5,8) 9
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .fan (3,4,8) 9
def clause4 : Clause := [(relation4.index facts false).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel)

def relation5 : Relation := .fan (3,5,8) 9
def clause5 : Clause := [(relation5.index facts false).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel)

def relation6 : Relation := .fan (5,6,8) 9
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .fan (5,7,8) 9
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨2,0,1,7,8⟩
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨7,0,1,2,8⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .plucker ⟨9,0,1,5,8⟩
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .plucker ⟨3,0,2,5,8⟩
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .plucker ⟨3,0,2,7,8⟩
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def relation14 : Relation := .plucker ⟨8,0,2,4,9⟩
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .plucker ⟨9,0,3,4,5⟩
def clause15 : Clause := [(relation15.index facts false).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel)

def relation16 : Relation := .plucker ⟨0,3,4,6,8⟩
def clause16 : Clause := [(relation16.index facts false).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel)

def relation17 : Relation := .plucker ⟨8,0,3,4,9⟩
def clause17 : Clause := [(relation17.index facts false).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel)

def relation18 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause18 : Clause := [(relation18.index facts true).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel)

def relation19 : Relation := .plucker ⟨8,0,4,7,9⟩
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def relation20 : Relation := .plucker ⟨8,1,2,3,5⟩
def clause20 : Clause := [(relation20.index facts true).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 :=
  UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel)

def relation21 : Relation := .plucker ⟨4,1,2,5,8⟩
def clause21 : Clause := [(relation21.index facts false).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel)

def relation22 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause22 : Clause := [(relation22.index facts false).getD []]
theorem clause22_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause22 :=
  UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel)

def relation23 : Relation := .plucker ⟨8,1,3,4,5⟩
def clause23 : Clause := [(relation23.index facts false).getD []]
theorem clause23_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause23 :=
  UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel)

def relation24 : Relation := .plucker ⟨8,1,3,5,7⟩
def clause24 : Clause := [(relation24.index facts true).getD []]
theorem clause24_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause24 :=
  UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel)

def relation25 : Relation := .plucker ⟨1,4,5,6,8⟩
def clause25 : Clause := [(relation25.index facts false).getD []]
theorem clause25_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause25 :=
  UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel)

def relation26 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause26 : Clause := [(relation26.index facts true).getD []]
theorem clause26_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause26 :=
  UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel)

def relation27 : Relation := .plucker ⟨4,2,3,8,9⟩
def clause27 : Clause := [(relation27.index facts true).getD []]
theorem clause27_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause27 :=
  UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel)

def relation28 : Relation := .plucker ⟨3,2,5,7,8⟩
def clause28 : Clause := [(relation28.index facts false).getD []]
theorem clause28_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause28 :=
  UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel)

def terms29 : SignedPoly := [((1),[(1,2,5),
    (1,4,5)]),
    ((-1023/1000),[(1,2,5)]),
    ((1023/1000),[(1,2,4)])]
def clause29 : Clause := [(terms29.index facts).getD []]
theorem clause29_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause29 := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((1),[(1,4,8),
    (3,4,8)]),
    ((1023/1000),[(1,4,8)]),
    ((1023/1000),[(1,3,4)])]
def clause30 : Clause := [(terms30.index facts).getD []]
theorem clause30_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause30 := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((1),[(1,5,8),
    (3,5,8)]),
    ((1023/1000),[(1,5,8)]),
    ((1023/1000),[(1,3,5)])]
def clause31 : Clause := [(terms31.index facts).getD []]
theorem clause31_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause31 := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((1),[(1,6,8),
    (3,6,8)]),
    ((1023/1000),[(1,6,8)]),
    ((1023/1000),[(1,3,6)])]
def clause32 : Clause := [(terms32.index facts).getD []]
theorem clause32_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause32 := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 6) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((-1),[(1,5,7),
    (1,4,5)]),
    ((1023/1000),[(1,5,7)]),
    ((-1023/1000),[(1,4,7)])]
def clause33 : Clause := [(terms33.index facts).getD []]
theorem clause33_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause33 := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause34 : Clause := [(terms34.index facts).getD []]
theorem clause34_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause34 := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((-1),[(5,6,8),
    (3,5,8)]),
    ((-1023/1000),[(5,6,8)]),
    ((1023/1000),[(3,5,6)])]
def clause35 : Clause := [(terms35.index facts).getD []]
theorem clause35_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause35 := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 6) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[(2,5,8),
    (3,5,8)]),
    ((1023/1000),[(2,5,8)]),
    ((1023/1000),[(2,3,5)])]
def clause36 : Clause := [(terms36.index facts).getD []]
theorem clause36_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause36 := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .affine (0,1,6,8)
def clause37 : Clause := [(relation37.index facts false).getD []]
theorem clause37_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause37 :=
  UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel)

def relation38 : Relation := .affine (0,2,6,8)
def clause38 : Clause := [(relation38.index facts false).getD []]
theorem clause38_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause38 :=
  UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel)

def relation39 : Relation := .affine (0,2,6,9)
def clause39 : Clause := [(relation39.index facts false).getD []]
theorem clause39_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause39 :=
  UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel)

def relation40 : Relation := .affine (0,3,4,6)
def clause40 : Clause := [(relation40.index facts true).getD []]
theorem clause40_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause40 :=
  UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel)

def relation41 : Relation := .affine (0,3,5,6)
def clause41 : Clause := [(relation41.index facts true).getD []]
theorem clause41_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause41 :=
  UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel)

def relation42 : Relation := .affine (0,3,6,8)
def clause42 : Clause := [(relation42.index facts false).getD []]
theorem clause42_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause42 :=
  UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel)

def relation43 : Relation := .affine (0,3,6,9)
def clause43 : Clause := [(relation43.index facts false).getD []]
theorem clause43_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause43 :=
  UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel)

def relation44 : Relation := .affine (0,4,6,7)
def clause44 : Clause := [(relation44.index facts true).getD []]
theorem clause44_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause44 :=
  UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel)

def relation45 : Relation := .affine (0,4,8,9)
def clause45 : Clause := [(relation45.index facts false).getD []]
theorem clause45_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause45 :=
  UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel)

def relation46 : Relation := .affine (0,5,6,8)
def clause46 : Clause := [(relation46.index facts false).getD []]
theorem clause46_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause46 :=
  UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel)

def relation47 : Relation := .affine (0,5,8,9)
def clause47 : Clause := [(relation47.index facts false).getD []]
theorem clause47_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause47 :=
  UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel)

def relation48 : Relation := .affine (0,6,7,8)
def clause48 : Clause := [(relation48.index facts true).getD []]
theorem clause48_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause48 :=
  UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel)

def relation49 : Relation := .affine (0,6,7,9)
def clause49 : Clause := [(relation49.index facts true).getD []]
theorem clause49_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause49 :=
  UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel)

def relation50 : Relation := .affine (1,2,5,6)
def clause50 : Clause := [(relation50.index facts true).getD []]
theorem clause50_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause50 :=
  UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel)

def relation51 : Relation := .affine (1,3,5,6)
def clause51 : Clause := [(relation51.index facts true).getD []]
theorem clause51_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause51 :=
  UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel)

def relation52 : Relation := .affine (1,4,5,6)
def clause52 : Clause := [(relation52.index facts true).getD []]
theorem clause52_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause52 :=
  UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel)

def relation53 : Relation := .affine (1,4,8,9)
def clause53 : Clause := [(relation53.index facts false).getD []]
theorem clause53_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause53 :=
  UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel)

def relation54 : Relation := .affine (1,5,6,7)
def clause54 : Clause := [(relation54.index facts true).getD []]
theorem clause54_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause54 :=
  UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel)

def relation55 : Relation := .affine (2,4,8,9)
def clause55 : Clause := [(relation55.index facts false).getD []]
theorem clause55_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause55 :=
  UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel)

def relation56 : Relation := .affine (2,5,8,9)
def clause56 : Clause := [(relation56.index facts false).getD []]
theorem clause56_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause56 :=
  UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel)

def relation57 : Relation := .affine (3,4,8,9)
def clause57 : Clause := [(relation57.index facts false).getD []]
theorem clause57_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause57 :=
  UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel)

def relation58 : Relation := .affine (3,5,8,9)
def clause58 : Clause := [(relation58.index facts false).getD []]
theorem clause58_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause58 :=
  UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel)

def relation59 : Relation := .affine (4,6,8,9)
def clause59 : Clause := [(relation59.index facts true).getD []]
theorem clause59_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause59 :=
  UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel)

def relation60 : Relation := .affine (4,7,8,9)
def clause60 : Clause := [(relation60.index facts true).getD []]
theorem clause60_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause60 :=
  UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel)

def relation61 : Relation := .affine (5,6,8,9)
def clause61 : Clause := [(relation61.index facts true).getD []]
theorem clause61_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause61 :=
  UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel)

def relation62 : Relation := .affine (5,7,8,9)
def clause62 : Clause := [(relation62.index facts true).getD []]
theorem clause62_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause62 :=
  UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel)

def relation63 : Relation := .plucker ⟨0,3,5,6,8⟩
def clause63 : Clause := [(relation63.index facts false).getD []]
theorem clause63_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause63 :=
  UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel)

def relation64 : Relation := .plucker ⟨9,1,3,4,5⟩
def clause64 : Clause := [(relation64.index facts false).getD []]
theorem clause64_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause64 :=
  UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel)

def relation65 : Relation := .plucker ⟨3,1,4,7,8⟩
def clause65 : Clause := [(relation65.index facts false).getD []]
theorem clause65_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause65 :=
  UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel)

def relation66 : Relation := .plucker ⟨7,1,3,5,8⟩
def clause66 : Clause := [(relation66.index facts false).getD []]
theorem clause66_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause66 :=
  UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel)

def relation67 : Relation := .plucker ⟨6,1,4,5,8⟩
def clause67 : Clause := [(relation67.index facts true).getD []]
theorem clause67_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause67 :=
  UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel)

def relation68 : Relation := .plucker ⟨8,1,5,6,9⟩
def clause68 : Clause := [(relation68.index facts false).getD []]
theorem clause68_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause68 :=
  UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel)

def terms69 : SignedPoly := [((1),[(0,1,8),
    (0,3,8)]),
    ((-1023/1000),[(0,1,8)]),
    ((1023/1000),[(0,1,3)])]
def clause69 : Clause := [(terms69.index facts).getD []]
theorem clause69_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause69 := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms70 : SignedPoly := [((1),[(0,2,9),
    (0,3,9)]),
    ((-1023/1000),[(0,2,9)]),
    ((1023/1000),[(0,2,3)])]
def clause70 : Clause := [(terms70.index facts).getD []]
theorem clause70_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause70 := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 7) (d := 3) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation71 : Relation := .plucker ⟨6,0,3,5,8⟩
def clause71 : Clause := [(relation71.index facts true).getD []]
theorem clause71_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause71 :=
  UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel)

def relation72 : Relation := .plucker ⟨5,1,2,4,8⟩
def clause72 : Clause := [(relation72.index facts true).getD []]
theorem clause72_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause72 :=
  UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel)

def relation73 : Relation := .plucker ⟨5,1,4,7,8⟩
def clause73 : Clause := [(relation73.index facts false).getD []]
theorem clause73_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause73 :=
  UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel)

def relation74 : Relation := .plucker ⟨3,2,4,7,8⟩
def clause74 : Clause := [(relation74.index facts false).getD []]
theorem clause74_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause74 :=
  UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel)

def relation75 : Relation := .plucker ⟨4,3,7,8,9⟩
def clause75 : Clause := [(relation75.index facts false).getD []]
theorem clause75_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause75 :=
  UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel)

def relation76 : Relation := .plucker ⟨9,0,3,4,7⟩
def clause76 : Clause := [(relation76.index facts true).getD []]
theorem clause76_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause76 :=
  UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel)

def relation77 : Relation := .plucker ⟨2,1,3,5,7⟩
def clause77 : Clause := [(relation77.index facts true).getD []]
theorem clause77_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause77 :=
  UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel)

def relation78 : Relation := .plucker ⟨7,0,2,3,4⟩
def clause78 : Clause := [(relation78.index facts false).getD []]
theorem clause78_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause78 :=
  UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel)

def relation79 : Relation := .plucker ⟨6,2,5,7,8⟩
def clause79 : Clause := [(relation79.index facts false).getD []]
theorem clause79_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause79 :=
  UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel)

def relation80 : Relation := .plucker ⟨3,0,4,7,8⟩
def clause80 : Clause := [(relation80.index facts false).getD []]
theorem clause80_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause80 :=
  UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel)

def relation81 : Relation := .plucker ⟨3,1,5,7,8⟩
def clause81 : Clause := [(relation81.index facts false).getD []]
theorem clause81_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause81 :=
  UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel)

def relation82 : Relation := .plucker ⟨4,3,6,8,9⟩
def clause82 : Clause := [(relation82.index facts false).getD []]
theorem clause82_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause82 :=
  UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel)

def relation83 : Relation := .affine (0,1,4,6)
def clause83 : Clause := [(relation83.index facts true).getD []]
theorem clause83_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause83 :=
  UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel)

def relation84 : Relation := .affine (0,1,6,9)
def clause84 : Clause := [(relation84.index facts false).getD []]
theorem clause84_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause84 :=
  UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel)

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
    clause59,
    clause60,
    clause61,
    clause62,
    clause63,
    clause64,
    clause65,
    clause66,
    clause67,
    clause68,
    clause69,
    clause70,
    clause71,
    clause72,
    clause73,
    clause74,
    clause75,
    clause76,
    clause77,
    clause78,
    clause79,
    clause80,
    clause81,
    clause82,
    clause83,
    clause84]

def steps0 : List Step := [.regular ⟨.polynomial 0,[71,
    74,
    59],⟨areaIndex (3,6,8),false,(227877/500000)⟩⟩,
    .regular ⟨.polynomial 1,[62,
    3,
    56],⟨areaIndex (0,5,8),true,(34251/100000)⟩⟩,
    .regular ⟨.polynomial 2,[46,
    45,
    42],⟨areaIndex (4,5,6),false,(329473/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[27,
    5,
    25],⟨areaIndex (2,5,8),true,(16497/50000)⟩⟩,
    .regular ⟨.polynomial 4,[23,
    22,
    11],⟨areaIndex (3,8,9),false,(218699/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[20,
    7,
    18],⟨areaIndex (3,5,8),true,(288181/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[11,
    7,
    8],⟨areaIndex (5,6,8),true,(305539/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[10,
    7,
    9],⟨areaIndex (5,7,8),true,(315767/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (5,7,8),true,(315767/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(305539/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(288181/1000000)⟩,
    ⟨areaIndex (3,8,9),false,(218699/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(16497/50000)⟩,
    ⟨areaIndex (4,5,6),false,(329473/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(34251/100000)⟩,
    ⟨areaIndex (3,6,8),false,(227877/500000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 8,[100,
    31,
    88,
    58,
    89],⟨areaIndex (1,2,8),true,(110643/1000000)⟩⟩,
    .regular ⟨.polynomial 9,[98,
    32,
    66,
    59,
    90],⟨areaIndex (1,7,8),true,(54473/500000)⟩⟩,
    .regular ⟨.polynomial 10,[97,
    12,
    65,
    46,
    43],⟨areaIndex (0,5,9),true,(16657/100000)⟩⟩,
    .regular ⟨.polynomial 11,[96,
    5,
    87,
    41,
    82],⟨areaIndex (2,3,5),true,(30137/250000)⟩⟩,
    .regular ⟨.polynomial 12,[97,
    26,
    84,
    43,
    85],⟨areaIndex (2,3,8),true,(112351/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[95,
    27,
    70,
    44,
    86],⟨areaIndex (2,7,8),true,(6153/62500)⟩⟩,
    .regular ⟨.polynomial 14,[94,
    21,
    69,
    41,
    79],⟨areaIndex (2,8,9),true,(3131/31250)⟩⟩,
    .regular ⟨.polynomial 15,[85,
    26,
    4,
    33,
    79],⟨areaIndex (3,5,9),true,(12683/125000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,5,9),true,(12683/125000)⟩,
    ⟨areaIndex (2,8,9),true,(3131/31250)⟩,
    ⟨areaIndex (2,7,8),true,(6153/62500)⟩,
    ⟨areaIndex (2,3,8),true,(112351/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(30137/250000)⟩,
    ⟨areaIndex (0,5,9),true,(16657/100000)⟩,
    ⟨areaIndex (1,7,8),true,(54473/500000)⟩,
    ⟨areaIndex (1,2,8),true,(110643/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 16,[93,
    75,
    90,
    82,
    87],⟨areaIndex (0,4,6),true,(109487/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[89,
    24,
    72,
    37,
    82],⟨areaIndex (3,8,9),true,(1921/20000)⟩⟩,
    .regular ⟨.polynomial 18,[88,
    25,
    73,
    36,
    13],⟨areaIndex (0,4,9),true,(184513/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[76,
    26,
    74,
    28,
    84],⟨areaIndex (7,8,9),true,(11977/125000)⟩⟩,
    .regular ⟨.polynomial 20,[11,
    14,
    58,
    7,
    45],⟨areaIndex (1,3,8),true,(109789/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[73,
    33,
    66,
    48,
    62],⟨areaIndex (2,4,5),true,(76063/500000)⟩⟩,
    .regular ⟨.polynomial 22,[70,
    34,
    67,
    42,
    63],⟨areaIndex (3,4,5),true,(73739/500000)⟩⟩,
    .regular ⟨.polynomial 23,[2,
    35,
    61,
    43,
    39],⟨areaIndex (1,4,8),true,(14117/40000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,4,8),true,(14117/40000)⟩,
    ⟨areaIndex (3,4,5),true,(73739/500000)⟩,
    ⟨areaIndex (2,4,5),true,(76063/500000)⟩,
    ⟨areaIndex (1,3,8),true,(109789/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(11977/125000)⟩,
    ⟨areaIndex (0,4,9),true,(184513/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(1921/20000)⟩,
    ⟨areaIndex (0,4,6),true,(109487/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 24,[62,
    38,
    14,
    18,
    28],⟨areaIndex (1,3,8),true,(3463/31250)⟩⟩,
    .regular ⟨.polynomial 25,[68,
    63,
    1,
    65,
    69],⟨areaIndex (1,6,8),true,(7547/40000)⟩⟩,
    .regular ⟨.polynomial 26,[71,
    35,
    68,
    38,
    67],⟨areaIndex (4,5,7),true,(28399/200000)⟩⟩,
    .regular ⟨.polynomial 27,[59,
    34,
    54,
    45,
    46],⟨areaIndex (2,4,9),true,(28057/250000)⟩⟩,
    .regular ⟨.polynomial 28,[16,
    42,
    59,
    22,
    57],⟨areaIndex (3,5,7),true,(107381/1000000)⟩⟩,
    .support 29 ⟨areaIndex (1,2,5),areaIndex (1,4,5),areaIndex (1,2,4),(1023/1000)⟩ [80,
    73] ⟨areaIndex (1,2,4),true,(5981/40000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [6,
    49] ⟨areaIndex (1,3,4),true,(53327/250000)⟩,
    .support 31 ⟨areaIndex (1,5,8),areaIndex (3,5,8),areaIndex (1,3,5),(1023/1000)⟩ [69,
    47] ⟨areaIndex (1,3,5),true,(298671/1000000)⟩]
def state3 : List Endpoint := [⟨areaIndex (1,3,5),true,(298671/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(53327/250000)⟩,
    ⟨areaIndex (1,2,4),true,(5981/40000)⟩,
    ⟨areaIndex (3,5,7),true,(107381/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(28057/250000)⟩,
    ⟨areaIndex (4,5,7),true,(28399/200000)⟩,
    ⟨areaIndex (1,6,8),true,(7547/40000)⟩,
    ⟨areaIndex (1,3,8),true,(3463/31250)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [6,
    31] ⟨areaIndex (1,3,6),true,(52309/500000)⟩,
    .support 33 ⟨areaIndex (1,5,7),areaIndex (1,4,5),areaIndex (1,4,7),(1023/1000)⟩ [72,
    77] ⟨areaIndex (1,4,7),true,(5981/40000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [61,
    53] ⟨areaIndex (2,3,4),true,(184143/1000000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [28,
    51] ⟨areaIndex (3,5,6),true,(13171/100000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [32,
    52] ⟨areaIndex (2,3,5),true,(142229/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[128,
    80,
    20,
    127,
    117,
    28,
    64],⟨areaIndex (2,6,8),true,(108381/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[129,
    81,
    21,
    128,
    116,
    87,
    10],⟨areaIndex (2,6,9),true,(82949/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[130,
    82,
    22,
    129,
    111,
    14,
    59],⟨areaIndex (3,6,8),true,(52617/250000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,6,8),true,(52617/250000)⟩,
    ⟨areaIndex (2,6,9),true,(82949/500000)⟩,
    ⟨areaIndex (2,6,8),true,(108381/500000)⟩,
    ⟨areaIndex (2,3,5),true,(142229/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(13171/100000)⟩,
    ⟨areaIndex (2,3,4),true,(184143/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(5981/40000)⟩,
    ⟨areaIndex (1,3,6),true,(52309/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[131,
    83,
    23,
    130,
    110,
    86,
    58],⟨areaIndex (3,6,9),true,(19417/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[132,
    84,
    24,
    131,
    98,
    31,
    50],⟨areaIndex (6,7,8),true,(6533/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[133,
    85,
    25,
    132,
    98,
    76,
    50],⟨areaIndex (6,7,9),true,(38177/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[129,
    78,
    101,
    133,
    111,
    88,
    54],⟨areaIndex (4,5,6),true,(133173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[128,
    70,
    107,
    127,
    121,
    9,
    21],⟨areaIndex (3,4,6),true,(36947/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[129,
    71,
    108,
    128,
    112,
    73,
    18],⟨areaIndex (4,6,7),true,(33059/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,2,false⟩,[121,
    10,
    109,
    120,
    138,
    100,
    97],⟨areaIndex (1,2,6),true,(115483/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[122,
    11,
    110,
    121,
    136,
    94,
    86],⟨areaIndex (1,6,7),true,(115483/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (1,6,7),true,(115483/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(115483/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(33059/250000)⟩,
    ⟨areaIndex (3,4,6),true,(36947/200000)⟩,
    ⟨areaIndex (4,5,6),true,(133173/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(38177/250000)⟩,
    ⟨areaIndex (6,7,8),true,(6533/31250)⟩,
    ⟨areaIndex (3,6,9),true,(19417/125000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[119,
    8,
    107,
    122,
    136,
    23],⟨areaIndex (1,6,8),false,(88273/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,4,5),6,5,8,false⟩,[93,
    5,
    89,
    92,
    86,
    61],⟨areaIndex (5,6,8),false,(24849/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[69,
    57,
    32,
    68,
    126,
    118,
    48],⟨areaIndex (0,5,9),true,(4827/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,4,true⟩,[70,
    58,
    33,
    69,
    20,
    27],⟨areaIndex (1,4,9),true,(3253/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[71,
    59,
    34,
    70,
    20,
    97,
    90],⟨areaIndex (1,5,9),true,(197023/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[72,
    60,
    35,
    71,
    18,
    80],⟨areaIndex (2,4,9),true,(11233/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[73,
    61,
    36,
    72,
    17,
    32,
    50],⟨areaIndex (2,5,9),true,(93857/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[74,
    62,
    37,
    73,
    10,
    65],⟨areaIndex (4,6,9),true,(27613/250000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (4,6,9),true,(27613/250000)⟩,
    ⟨areaIndex (2,5,9),true,(93857/500000)⟩,
    ⟨areaIndex (2,4,9),true,(11233/100000)⟩,
    ⟨areaIndex (1,5,9),true,(197023/500000)⟩,
    ⟨areaIndex (1,4,9),true,(3253/25000)⟩,
    ⟨areaIndex (0,5,9),true,(4827/25000)⟩,
    ⟨areaIndex (5,6,8),false,(24849/40000)⟩,
    ⟨areaIndex (1,6,8),false,(88273/200000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[75,
    63,
    38,
    74,
    20,
    12,
    49],⟨areaIndex (5,6,9),true,(172003/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[76,
    64,
    39,
    75,
    28,
    30,
    49],⟨areaIndex (5,7,9),true,(163483/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[8,
    59,
    60,
    1,
    109,
    11,
    49],⟨areaIndex (1,2,9),true,(139923/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[9,
    60,
    61,
    2,
    27,
    26,
    34],⟨areaIndex (1,3,9),true,(16923/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[10,
    61,
    62,
    3,
    105,
    103,
    101],⟨areaIndex (1,4,9),false,(224707/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[11,
    62,
    63,
    4,
    100,
    13,
    51],⟨areaIndex (1,7,9),true,(69367/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,8,false⟩,[12,
    63,
    64,
    5,
    100,
    36],⟨areaIndex (1,8,9),true,(2062/15625)⟩⟩,
    .regular ⟨.polynomial 37,[153,
    122,
    37],⟨areaIndex (0,1,8),true,(14987/40000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,1,8),true,(14987/40000)⟩,
    ⟨areaIndex (1,8,9),true,(2062/15625)⟩,
    ⟨areaIndex (1,7,9),true,(69367/500000)⟩,
    ⟨areaIndex (1,4,9),false,(224707/500000)⟩,
    ⟨areaIndex (1,3,9),true,(16923/125000)⟩,
    ⟨areaIndex (1,2,9),true,(139923/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(163483/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(172003/1000000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 38,[147,
    123,
    26],⟨areaIndex (0,2,8),true,(201381/500000)⟩⟩,
    .regular ⟨.polynomial 39,[148,
    123,
    26],⟨areaIndex (0,2,9),true,(175949/500000)⟩⟩,
    .regular ⟨.polynomial 40,[49,
    140,
    21],⟨areaIndex (0,3,4),true,(193611/500000)⟩⟩,
    .regular ⟨.polynomial 41,[130,
    141,
    31],⟨areaIndex (0,3,5),true,(31771/100000)⟩⟩,
    .regular ⟨.polynomial 42,[142,
    127,
    28],⟨areaIndex (0,3,8),true,(99117/250000)⟩⟩,
    .regular ⟨.polynomial 43,[143,
    127,
    28],⟨areaIndex (0,3,9),true,(42667/125000)⟩⟩,
    .regular ⟨.polynomial 44,[53,
    130,
    24],⟨areaIndex (0,4,7),true,(334723/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[126,
    52,
    78],⟨areaIndex (0,4,8),true,(370513/1000000)⟩⟩]
def state8 : List Endpoint := [⟨areaIndex (0,4,8),true,(370513/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(334723/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(42667/125000)⟩,
    ⟨areaIndex (0,3,8),true,(99117/250000)⟩,
    ⟨areaIndex (0,3,5),true,(31771/100000)⟩,
    ⟨areaIndex (0,3,4),true,(193611/500000)⟩,
    ⟨areaIndex (0,2,9),true,(175949/500000)⟩,
    ⟨areaIndex (0,2,8),true,(201381/500000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.polynomial 46,[134,
    131,
    22],⟨areaIndex (0,5,8),false,(825829/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[128,
    22,
    75],⟨areaIndex (0,5,8),true,(9477/25000)⟩⟩,
    .regular ⟨.polynomial 48,[134,
    133,
    32],⟨areaIndex (0,7,8),true,(24691/62500)⟩⟩,
    .regular ⟨.polynomial 49,[135,
    133,
    32],⟨areaIndex (0,7,9),true,(84677/250000)⟩⟩,
    .regular ⟨.polynomial 50,[116,
    29,
    102],⟨areaIndex (1,2,5),true,(301483/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[117,
    44,
    41],⟨areaIndex (1,3,5),true,(20583/62500)⟩⟩,
    .regular ⟨.polynomial 52,[118,
    121,
    34],⟨areaIndex (1,4,5),true,(319173/1000000)⟩⟩,
    .regular ⟨.polynomial 53,[16,
    27,
    86],⟨areaIndex (1,4,8),true,(22193/62500)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (1,4,8),true,(22193/62500)⟩,
    ⟨areaIndex (1,4,5),true,(319173/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(20583/62500)⟩,
    ⟨areaIndex (1,2,5),true,(301483/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(84677/250000)⟩,
    ⟨areaIndex (0,7,8),true,(24691/62500)⟩,
    ⟨areaIndex (0,5,8),true,(9477/25000)⟩,
    ⟨areaIndex (0,5,8),false,(825829/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.polynomial 54,[120,
    32,
    86],⟨areaIndex (1,5,7),true,(301483/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[66,
    27,
    88],⟨areaIndex (2,4,8),true,(152761/500000)⟩⟩,
    .regular ⟨.polynomial 56,[67,
    27,
    84],⟨areaIndex (2,5,8),true,(190453/500000)⟩⟩,
    .regular ⟨.polynomial 57,[65,
    101,
    90],⟨areaIndex (3,4,8),true,(5641/20000)⟩⟩,
    .regular ⟨.polynomial 58,[66,
    68,
    86],⟨areaIndex (3,5,8),true,(145257/500000)⟩⟩,
    .regular ⟨.polynomial 59,[92,
    29,
    86],⟨areaIndex (4,6,8),true,(74113/250000)⟩⟩,
    .regular ⟨.polynomial 60,[93,
    94,
    66],⟨areaIndex (4,7,8),true,(35227/125000)⟩⟩,
    .regular ⟨.polynomial 61,[89,
    30,
    88],⟨areaIndex (5,6,8),true,(358003/1000000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (5,6,8),true,(358003/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(35227/125000)⟩,
    ⟨areaIndex (4,6,8),true,(74113/250000)⟩,
    ⟨areaIndex (3,5,8),true,(145257/500000)⟩,
    ⟨areaIndex (3,4,8),true,(5641/20000)⟩,
    ⟨areaIndex (2,5,8),true,(190453/500000)⟩,
    ⟨areaIndex (2,4,8),true,(152761/500000)⟩,
    ⟨areaIndex (1,5,7),true,(301483/1000000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 62,[90,
    30,
    68],⟨areaIndex (5,7,8),true,(352299/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[181,
    75,
    24,
    139,
    170],⟨areaIndex (1,2,8),true,(111113/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[172,
    104,
    15,
    121,
    163],⟨areaIndex (2,7,8),true,(49377/500000)⟩⟩,
    .regular ⟨.polynomial 14,[26,
    98,
    146,
    9,
    156],⟨areaIndex (2,8,9),true,(20107/200000)⟩⟩,
    .regular ⟨.polynomial 16,[25,
    151,
    166,
    20,
    163],⟨areaIndex (0,4,6),true,(109807/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[24,
    100,
    148,
    9,
    158],⟨areaIndex (3,8,9),true,(9631/100000)⟩⟩,
    .regular ⟨.polynomial 18,[24,
    101,
    149,
    112,
    89],⟨areaIndex (0,4,9),true,(184697/1000000)⟩⟩,
    .regular ⟨.polynomial 63,[27,
    154,
    169,
    21,
    166],⟨areaIndex (0,5,6),true,(4039/40000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (0,5,6),true,(4039/40000)⟩,
    ⟨areaIndex (0,4,9),true,(184697/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(9631/100000)⟩,
    ⟨areaIndex (0,4,6),true,(109807/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(20107/200000)⟩,
    ⟨areaIndex (2,7,8),true,(49377/500000)⟩,
    ⟨areaIndex (1,2,8),true,(111113/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(352299/1000000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.polynomial 19,[21,
    103,
    151,
    9,
    161],⟨areaIndex (7,8,9),true,(24019/250000)⟩⟩,
    .regular ⟨.polynomial 21,[67,
    109,
    18,
    15,
    138],⟨areaIndex (2,4,5),true,(152737/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[67,
    110,
    19,
    14,
    139],⟨areaIndex (3,4,5),true,(150599/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[39,
    110,
    46,
    117,
    38],⟨areaIndex (3,5,9),true,(54779/500000)⟩⟩,
    .regular ⟨.polynomial 65,[69,
    114,
    147,
    16,
    121],⟨areaIndex (1,3,8),true,(115383/1000000)⟩⟩,
    .regular ⟨.polynomial 66,[148,
    12,
    20,
    115,
    118],⟨areaIndex (1,7,8),true,(112859/1000000)⟩⟩,
    .regular ⟨.polynomial 25,[145,
    140,
    22,
    142,
    146],⟨areaIndex (1,6,8),true,(37813/200000)⟩⟩,
    .regular ⟨.polynomial 67,[146,
    15,
    143,
    17,
    54],⟨areaIndex (4,5,6),true,(1379/10000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (4,5,6),true,(1379/10000)⟩,
    ⟨areaIndex (1,6,8),true,(37813/200000)⟩,
    ⟨areaIndex (1,7,8),true,(112859/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(115383/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(54779/500000)⟩,
    ⟨areaIndex (3,4,5),true,(150599/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(152737/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(24019/250000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.polynomial 26,[25,
    17,
    70,
    116,
    145],⟨areaIndex (4,5,7),true,(28473/200000)⟩⟩,
    .regular ⟨.polynomial 68,[143,
    106,
    2,
    107,
    55],⟨areaIndex (1,8,9),true,(66013/500000)⟩⟩,
    .regular ⟨.polynomial 27,[71,
    113,
    24,
    124,
    125],⟨areaIndex (2,4,9),true,(4501/40000)⟩⟩,
    .regular ⟨.polynomial 28,[70,
    121,
    138,
    22,
    136],⟨areaIndex (3,5,7),true,(113689/1000000)⟩⟩,
    .support 69 ⟨areaIndex (0,1,8),areaIndex (0,3,8),areaIndex (0,1,3),(1023/1000)⟩ [44,
    179] ⟨areaIndex (0,1,3),true,(139631/1000000)⟩,
    .support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [43,
    178] ⟨areaIndex (0,2,3),true,(161117/1000000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [30,
    129] ⟨areaIndex (1,3,4),true,(42923/200000)⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [8,
    110] ⟨areaIndex (1,3,6),true,(20967/200000)⟩]
def state13 : List Endpoint := [⟨areaIndex (1,3,6),true,(20967/200000)⟩,
    ⟨areaIndex (1,3,4),true,(42923/200000)⟩,
    ⟨areaIndex (0,2,3),true,(161117/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(139631/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(113689/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(4501/40000)⟩,
    ⟨areaIndex (1,8,9),true,(66013/500000)⟩,
    ⟨areaIndex (4,5,7),true,(28473/200000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [30,
    131] ⟨areaIndex (2,3,4),true,(184657/1000000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [25,
    129] ⟨areaIndex (3,5,6),true,(77163/500000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [31,
    130] ⟨areaIndex (2,3,5),true,(164199/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[206,
    158,
    22,
    205,
    50,
    25,
    33],⟨areaIndex (2,6,8),true,(43511/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[207,
    159,
    23,
    206,
    50,
    57,
    9],⟨areaIndex (2,6,9),true,(172029/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[208,
    160,
    24,
    207,
    48,
    16,
    33],⟨areaIndex (3,6,8),true,(53359/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[209,
    161,
    25,
    208,
    48,
    58,
    136],⟨areaIndex (3,6,9),true,(79171/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[210,
    162,
    26,
    209,
    44,
    17,
    32],⟨areaIndex (6,7,8),true,(211657/1000000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (6,7,8),true,(211657/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(79171/500000)⟩,
    ⟨areaIndex (3,6,8),true,(53359/250000)⟩,
    ⟨areaIndex (2,6,9),true,(172029/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(43511/200000)⟩,
    ⟨areaIndex (2,3,5),true,(164199/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(77163/500000)⟩,
    ⟨areaIndex (2,3,4),true,(184657/1000000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[211,
    163,
    27,
    210,
    44,
    58,
    128],⟨areaIndex (6,7,9),true,(158633/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[205,
    147,
    25,
    204,
    54,
    8,
    22],⟨areaIndex (3,4,6),true,(93803/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[206,
    148,
    26,
    205,
    51,
    150,
    17],⟨areaIndex (4,6,7),true,(33093/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,2,false⟩,[198,
    9,
    27,
    197,
    215,
    177,
    46],⟨areaIndex (1,2,6),true,(115493/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[199,
    10,
    28,
    198,
    213,
    171,
    43],⟨areaIndex (1,6,7),true,(115493/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[196,
    7,
    184,
    199,
    213,
    24],⟨areaIndex (1,6,8),false,(440703/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,5),9,1,3,false⟩,[53,
    128,
    181,
    75,
    17,
    48,
    25],⟨areaIndex (1,3,9),true,(71103/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[146,
    134,
    33,
    145,
    59,
    195,
    53],⟨areaIndex (0,5,9),true,(210379/1000000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (0,5,9),true,(210379/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(71103/500000)⟩,
    ⟨areaIndex (1,6,8),false,(440703/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(115493/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(115493/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(33093/250000)⟩,
    ⟨areaIndex (3,4,6),true,(93803/500000)⟩,
    ⟨areaIndex (6,7,9),true,(158633/1000000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,4,true⟩,[147,
    135,
    34,
    146,
    17,
    48],⟨areaIndex (1,4,9),true,(65459/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[148,
    136,
    35,
    147,
    51,
    50,
    167],⟨areaIndex (1,5,9),true,(407377/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[149,
    137,
    36,
    148,
    17,
    48],⟨areaIndex (2,4,9),true,(112643/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[150,
    138,
    37,
    149,
    16,
    33,
    48],⟨areaIndex (2,5,9),true,(51951/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[151,
    139,
    38,
    150,
    10,
    46],⟨areaIndex (4,6,9),true,(27809/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[152,
    140,
    39,
    151,
    19,
    29,
    45],⟨areaIndex (5,6,9),true,(96127/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[153,
    141,
    40,
    152,
    26,
    29,
    45],⟨areaIndex (5,7,9),true,(87673/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[85,
    136,
    137,
    1,
    58,
    11,
    45],⟨areaIndex (1,2,9),true,(140267/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (1,2,9),true,(140267/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(87673/500000)⟩,
    ⟨areaIndex (5,6,9),true,(96127/500000)⟩,
    ⟨areaIndex (4,6,9),true,(27809/250000)⟩,
    ⟨areaIndex (2,5,9),true,(51951/250000)⟩,
    ⟨areaIndex (2,4,9),true,(112643/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(407377/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(65459/500000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[86,
    137,
    138,
    2,
    57,
    179,
    177],⟨areaIndex (1,4,9),false,(56171/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[87,
    138,
    139,
    3,
    56,
    12,
    35],⟨areaIndex (1,7,9),true,(141491/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[88,
    139,
    140,
    4,
    24,
    154],⟨areaIndex (3,5,9),false,(48081/125000)⟩⟩,
    .regular ⟨.polynomial 38,[222,
    198,
    23],⟨areaIndex (0,2,8),true,(80711/200000)⟩⟩,
    .regular ⟨.polynomial 39,[223,
    198,
    23],⟨areaIndex (0,2,9),true,(358029/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[48,
    215,
    19],⟨areaIndex (0,3,4),true,(390413/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[46,
    216,
    28],⟨areaIndex (0,3,5),true,(348301/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[217,
    202,
    25],⟨areaIndex (0,3,8),true,(99859/250000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (0,3,8),true,(99859/250000)⟩,
    ⟨areaIndex (0,3,5),true,(348301/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(390413/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(358029/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(80711/200000)⟩,
    ⟨areaIndex (3,5,9),false,(48081/125000)⟩,
    ⟨areaIndex (1,7,9),true,(141491/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(56171/125000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 43,[218,
    202,
    25],⟨areaIndex (0,3,9),true,(172171/500000)⟩⟩,
    .regular ⟨.polynomial 44,[52,
    205,
    22],⟨areaIndex (0,4,7),true,(335179/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[201,
    51,
    153],⟨areaIndex (0,4,8),true,(370697/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[202,
    19,
    149],⟨areaIndex (0,5,8),true,(396379/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[208,
    207,
    28],⟨areaIndex (0,7,8),true,(397657/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[209,
    207,
    28],⟨areaIndex (0,7,9),true,(344633/1000000)⟩⟩,
    .regular ⟨.polynomial 50,[190,
    26,
    176],⟨areaIndex (1,2,5),true,(301493/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[191,
    39,
    37],⟨areaIndex (1,3,5),true,(352161/1000000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,3,5),true,(352161/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(301493/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(344633/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(397657/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(396379/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(370697/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(335179/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(172171/500000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 52,[192,
    195,
    48],⟨areaIndex (1,4,5),true,(3239/10000)⟩⟩,
    .regular ⟨.polynomial 53,[47,
    24,
    160],⟨areaIndex (1,4,8),true,(44493/125000)⟩⟩,
    .regular ⟨.polynomial 54,[194,
    29,
    160],⟨areaIndex (1,5,7),true,(301493/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[63,
    24,
    162],⟨areaIndex (2,4,8),true,(153089/500000)⟩⟩,
    .regular ⟨.polynomial 56,[64,
    24,
    158],⟨areaIndex (2,5,8),true,(401339/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[63,
    175,
    164],⟨areaIndex (3,4,8),true,(28231/100000)⟩⟩,
    .regular ⟨.polynomial 58,[64,
    58,
    160],⟨areaIndex (3,5,8),true,(74717/250000)⟩⟩,
    .regular ⟨.polynomial 59,[166,
    26,
    160],⟨areaIndex (4,6,8),true,(74309/250000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (4,6,8),true,(74309/250000)⟩,
    ⟨areaIndex (3,5,8),true,(74717/250000)⟩,
    ⟨areaIndex (3,4,8),true,(28231/100000)⟩,
    ⟨areaIndex (2,5,8),true,(401339/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(153089/500000)⟩,
    ⟨areaIndex (1,5,7),true,(301493/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(44493/125000)⟩,
    ⟨areaIndex (1,4,5),true,(3239/10000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step := [.regular ⟨.polynomial 60,[167,
    168,
    63],⟨areaIndex (4,7,8),true,(70519/250000)⟩⟩,
    .regular ⟨.polynomial 61,[163,
    27,
    162],⟨areaIndex (5,6,8),true,(189127/500000)⟩⟩,
    .regular ⟨.polynomial 62,[164,
    27,
    65],⟨areaIndex (5,7,8),true,(182211/500000)⟩⟩,
    .regular ⟨.polynomial 8,[255,
    72,
    23,
    213,
    244],⟨areaIndex (1,2,8),true,(111357/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[54,
    178,
    20,
    195,
    193],⟨areaIndex (0,3,7),true,(36817/250000)⟩⟩,
    .regular ⟨.polynomial 13,[247,
    179,
    16,
    196,
    238],⟨areaIndex (2,7,8),true,(1241/12500)⟩⟩,
    .regular ⟨.polynomial 14,[26,
    173,
    221,
    10,
    231],⟨areaIndex (2,8,9),true,(5037/50000)⟩⟩,
    .regular ⟨.polynomial 16,[25,
    226,
    241,
    20,
    238],⟨areaIndex (0,4,6),true,(13787/125000)⟩⟩]
def state20 : List Endpoint := [⟨areaIndex (0,4,6),true,(13787/125000)⟩,
    ⟨areaIndex (2,8,9),true,(5037/50000)⟩,
    ⟨areaIndex (2,7,8),true,(1241/12500)⟩,
    ⟨areaIndex (0,3,7),true,(36817/250000)⟩,
    ⟨areaIndex (1,2,8),true,(111357/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(182211/500000)⟩,
    ⟨areaIndex (5,6,8),true,(189127/500000)⟩,
    ⟨areaIndex (4,7,8),true,(70519/250000)⟩] ++ state19
theorem checked20 : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step := [.regular ⟨.polynomial 17,[24,
    175,
    223,
    10,
    233],⟨areaIndex (3,8,9),true,(1512/15625)⟩⟩,
    .regular ⟨.polynomial 18,[24,
    176,
    224,
    187,
    164],⟨areaIndex (0,4,9),true,(23247/125000)⟩⟩,
    .regular ⟨.polynomial 71,[244,
    8,
    229,
    56,
    169],⟨areaIndex (0,5,6),true,(27169/250000)⟩⟩,
    .regular ⟨.polynomial 19,[22,
    178,
    226,
    10,
    236],⟨areaIndex (7,8,9),true,(48241/500000)⟩⟩,
    .regular ⟨.polynomial 72,[21,
    184,
    19,
    15,
    209],⟨areaIndex (2,4,5),true,(1979/12500)⟩⟩,
    .regular ⟨.polynomial 22,[62,
    185,
    20,
    15,
    214],⟨areaIndex (3,4,5),true,(152709/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[47,
    185,
    44,
    192,
    35],⟨areaIndex (1,4,9),true,(132877/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[48,
    186,
    45,
    193,
    38],⟨areaIndex (3,5,9),true,(5687/50000)⟩⟩]
def state21 : List Endpoint := [⟨areaIndex (3,5,9),true,(5687/50000)⟩,
    ⟨areaIndex (1,4,9),true,(132877/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(152709/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(1979/12500)⟩,
    ⟨areaIndex (7,8,9),true,(48241/500000)⟩,
    ⟨areaIndex (0,5,6),true,(27169/250000)⟩,
    ⟨areaIndex (0,4,9),true,(23247/125000)⟩,
    ⟨areaIndex (3,8,9),true,(1512/15625)⟩] ++ state20
theorem checked21 : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step := [.regular ⟨.polynomial 65,[65,
    190,
    223,
    18,
    197],⟨areaIndex (1,3,8),true,(28937/250000)⟩⟩,
    .regular ⟨.polynomial 66,[224,
    14,
    22,
    191,
    194],⟨areaIndex (1,7,8),true,(57477/500000)⟩⟩,
    .regular ⟨.polynomial 67,[221,
    16,
    218,
    18,
    175],⟨areaIndex (1,6,8),true,(190669/1000000)⟩⟩,
    .regular ⟨.polynomial 67,[222,
    17,
    219,
    19,
    53],⟨areaIndex (4,5,6),true,(71273/500000)⟩⟩,
    .regular ⟨.polynomial 73,[27,
    17,
    25,
    192,
    217],⟨areaIndex (4,5,7),true,(146341/1000000)⟩⟩,
    .regular ⟨.polynomial 68,[219,
    182,
    2,
    183,
    131],⟨areaIndex (1,8,9),true,(66133/500000)⟩⟩,
    .regular ⟨.polynomial 74,[69,
    196,
    213,
    24,
    211],⟨areaIndex (3,4,7),true,(122681/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[70,
    190,
    27,
    201,
    202],⟨areaIndex (2,4,9),true,(56397/500000)⟩⟩]
def state22 : List Endpoint := [⟨areaIndex (2,4,9),true,(56397/500000)⟩,
    ⟨areaIndex (3,4,7),true,(122681/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(66133/500000)⟩,
    ⟨areaIndex (4,5,7),true,(146341/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(71273/500000)⟩,
    ⟨areaIndex (1,6,8),true,(190669/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(57477/500000)⟩,
    ⟨areaIndex (1,3,8),true,(28937/250000)⟩] ++ state21
theorem checked22 : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step := [.regular ⟨.polynomial 28,[69,
    198,
    215,
    25,
    213],⟨areaIndex (3,5,7),true,(15207/125000)⟩⟩,
    .regular ⟨.polynomial 75,[2,
    192,
    203,
    24,
    204],⟨areaIndex (4,7,9),true,(93013/1000000)⟩⟩,
    .support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [45,
    255] ⟨areaIndex (0,2,3),true,(40981/250000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [33,
    206] ⟨areaIndex (1,3,4),true,(53783/250000)⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [9,
    187] ⟨areaIndex (1,3,6),true,(26431/250000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [33,
    208] ⟨areaIndex (2,3,4),true,(92527/500000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [28,
    206] ⟨areaIndex (3,5,6),true,(10191/62500)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [34,
    207] ⟨areaIndex (2,3,5),true,(173007/1000000)⟩]
def state23 : List Endpoint := [⟨areaIndex (2,3,5),true,(173007/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(10191/62500)⟩,
    ⟨areaIndex (2,3,4),true,(92527/500000)⟩,
    ⟨areaIndex (1,3,6),true,(26431/250000)⟩,
    ⟨areaIndex (1,3,4),true,(53783/250000)⟩,
    ⟨areaIndex (0,2,3),true,(40981/250000)⟩,
    ⟨areaIndex (4,7,9),true,(93013/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(15207/125000)⟩] ++ state22
theorem checked23 : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[283,
    235,
    24,
    282,
    52,
    28,
    36],⟨areaIndex (2,6,8),true,(218009/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[284,
    236,
    25,
    283,
    52,
    57,
    9],⟨areaIndex (2,6,9),true,(173633/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[285,
    237,
    26,
    284,
    50,
    17,
    36],⟨areaIndex (3,6,8),true,(53587/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[286,
    238,
    27,
    285,
    50,
    68,
    213],⟨areaIndex (3,6,9),true,(160821/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[287,
    239,
    28,
    286,
    47,
    18,
    35],⟨areaIndex (6,7,8),true,(213461/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[288,
    240,
    29,
    287,
    47,
    59,
    11],⟨areaIndex (6,7,9),true,(80353/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[282,
    224,
    27,
    281,
    56,
    8,
    24],⟨areaIndex (3,4,6),true,(189973/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[283,
    225,
    28,
    282,
    53,
    227,
    18],⟨areaIndex (4,6,7),true,(132971/1000000)⟩⟩]
def state24 : List Endpoint := [⟨areaIndex (4,6,7),true,(132971/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(189973/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(80353/500000)⟩,
    ⟨areaIndex (6,7,8),true,(213461/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(160821/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(53587/250000)⟩,
    ⟨areaIndex (2,6,9),true,(173633/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(218009/1000000)⟩] ++ state23
theorem checked24 : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step := [.regular ⟨.barycentric ⟨(0,3,5),6,1,2,false⟩,[275,
    9,
    29,
    274,
    292,
    254,
    49],⟨areaIndex (1,2,6),true,(57747/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[276,
    10,
    30,
    275,
    290,
    248,
    46],⟨areaIndex (1,6,7),true,(57747/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[273,
    7,
    261,
    276,
    290,
    25],⟨areaIndex (1,6,8),false,(8813/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[268,
    210,
    258,
    33,
    38,
    20,
    217],⟨areaIndex (3,7,9),true,(20983/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[223,
    211,
    35,
    222,
    61,
    272,
    56],⟨areaIndex (0,5,9),true,(44277/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[224,
    212,
    36,
    223,
    53,
    52,
    243],⟨areaIndex (1,5,9),true,(415179/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[225,
    213,
    37,
    224,
    16,
    50],⟨areaIndex (2,4,9),true,(22577/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[226,
    214,
    38,
    225,
    15,
    34,
    50],⟨areaIndex (2,5,9),true,(217541/1000000)⟩⟩]
def state25 : List Endpoint := [⟨areaIndex (2,5,9),true,(217541/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(22577/200000)⟩,
    ⟨areaIndex (1,5,9),true,(415179/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(44277/200000)⟩,
    ⟨areaIndex (3,7,9),true,(20983/200000)⟩,
    ⟨areaIndex (1,6,8),false,(8813/20000)⟩,
    ⟨areaIndex (1,6,7),true,(57747/500000)⟩,
    ⟨areaIndex (1,2,6),true,(57747/500000)⟩] ++ state24
theorem checked25 : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[227,
    215,
    39,
    226,
    9,
    48],⟨areaIndex (4,6,9),true,(111961/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[228,
    216,
    40,
    227,
    18,
    29,
    47],⟨areaIndex (5,6,9),true,(8057/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[229,
    217,
    41,
    228,
    25,
    29,
    47],⟨areaIndex (5,7,9),true,(91673/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[161,
    212,
    213,
    1,
    60,
    10,
    47],⟨areaIndex (1,2,9),true,(3511/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[162,
    213,
    214,
    2,
    60,
    23,
    35],⟨areaIndex (1,3,9),true,(72933/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[163,
    214,
    215,
    3,
    60,
    256,
    254],⟨areaIndex (1,4,9),false,(448661/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[164,
    215,
    216,
    4,
    59,
    12,
    36],⟨areaIndex (1,7,9),true,(1787/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[165,
    216,
    217,
    5,
    24,
    231],⟨areaIndex (3,5,9),false,(383341/1000000)⟩⟩]
def state26 : List Endpoint := [⟨areaIndex (3,5,9),false,(383341/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(1787/12500)⟩,
    ⟨areaIndex (1,4,9),false,(448661/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(72933/500000)⟩,
    ⟨areaIndex (1,2,9),true,(3511/25000)⟩,
    ⟨areaIndex (5,7,9),true,(91673/500000)⟩,
    ⟨areaIndex (5,6,9),true,(8057/40000)⟩,
    ⟨areaIndex (4,6,9),true,(111961/1000000)⟩] ++ state25
theorem checked26 : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step := [.regular ⟨.polynomial 38,[299,
    275,
    23],⟨areaIndex (0,2,8),true,(404009/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[300,
    275,
    23],⟨areaIndex (0,2,9),true,(359633/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[50,
    292,
    19],⟨areaIndex (0,3,4),true,(393269/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[48,
    293,
    28],⟨areaIndex (0,3,5),true,(91183/250000)⟩⟩,
    .regular ⟨.polynomial 42,[294,
    279,
    25],⟨areaIndex (0,3,8),true,(100087/250000)⟩⟩,
    .regular ⟨.polynomial 43,[295,
    279,
    25],⟨areaIndex (0,3,9),true,(346821/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[54,
    282,
    22],⟨areaIndex (0,4,7),true,(336267/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[278,
    53,
    230],⟨areaIndex (0,4,8),true,(46497/125000)⟩⟩]
def state27 : List Endpoint := [⟨areaIndex (0,4,8),true,(46497/125000)⟩,
    ⟨areaIndex (0,4,7),true,(336267/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(346821/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(100087/250000)⟩,
    ⟨areaIndex (0,3,5),true,(91183/250000)⟩,
    ⟨areaIndex (0,3,4),true,(393269/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(359633/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(404009/1000000)⟩] ++ state26
theorem checked27 : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step := [.regular ⟨.polynomial 47,[279,
    19,
    226],⟨areaIndex (0,5,8),true,(81477/200000)⟩⟩,
    .regular ⟨.polynomial 48,[285,
    284,
    28],⟨areaIndex (0,7,8),true,(399461/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[286,
    284,
    28],⟨areaIndex (0,7,9),true,(173353/500000)⟩⟩,
    .regular ⟨.polynomial 50,[267,
    26,
    253],⟨areaIndex (1,2,5),true,(150747/500000)⟩⟩,
    .regular ⟨.polynomial 51,[268,
    39,
    37],⟨areaIndex (1,3,5),true,(18089/50000)⟩⟩,
    .regular ⟨.polynomial 52,[269,
    272,
    49],⟨areaIndex (1,4,5),true,(164273/500000)⟩⟩,
    .regular ⟨.polynomial 53,[48,
    55,
    237],⟨areaIndex (1,4,8),true,(358143/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[271,
    29,
    237],⟨areaIndex (1,5,7),true,(150747/500000)⟩⟩]
def state28 : List Endpoint := [⟨areaIndex (1,5,7),true,(150747/500000)⟩,
    ⟨areaIndex (1,4,8),true,(358143/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(164273/500000)⟩,
    ⟨areaIndex (1,3,5),true,(18089/50000)⟩,
    ⟨areaIndex (1,2,5),true,(150747/500000)⟩,
    ⟨areaIndex (0,7,9),true,(173353/500000)⟩,
    ⟨areaIndex (0,7,8),true,(399461/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(81477/200000)⟩] ++ state27
theorem checked28 : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step := [.regular ⟨.polynomial 55,[65,
    25,
    239],⟨areaIndex (2,4,8),true,(2453/8000)⟩⟩,
    .regular ⟨.polynomial 56,[66,
    25,
    235],⟨areaIndex (2,5,8),true,(411281/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[65,
    252,
    241],⟨areaIndex (3,4,8),true,(17673/62500)⟩⟩,
    .regular ⟨.polynomial 58,[66,
    59,
    237],⟨areaIndex (3,5,8),true,(75877/250000)⟩⟩,
    .regular ⟨.polynomial 59,[243,
    27,
    237],⟨areaIndex (4,6,8),true,(297961/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[244,
    51,
    65],⟨areaIndex (4,7,8),true,(56499/200000)⟩⟩,
    .regular ⟨.polynomial 61,[240,
    28,
    239],⟨areaIndex (5,6,8),true,(15497/40000)⟩⟩,
    .regular ⟨.polynomial 62,[241,
    28,
    67],⟨areaIndex (5,7,8),true,(93207/250000)⟩⟩]
def state29 : List Endpoint := [⟨areaIndex (5,7,8),true,(93207/250000)⟩,
    ⟨areaIndex (5,6,8),true,(15497/40000)⟩,
    ⟨areaIndex (4,7,8),true,(56499/200000)⟩,
    ⟨areaIndex (4,6,8),true,(297961/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(75877/250000)⟩,
    ⟨areaIndex (3,4,8),true,(17673/62500)⟩,
    ⟨areaIndex (2,5,8),true,(411281/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(2453/8000)⟩] ++ state28
theorem checked29 : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step := [.regular ⟨.polynomial 8,[332,
    74,
    23,
    290,
    321],⟨areaIndex (1,2,8),true,(55787/500000)⟩⟩,
    .regular ⟨.polynomial 12,[54,
    255,
    20,
    272,
    270],⟨areaIndex (0,3,7),true,(29649/200000)⟩⟩,
    .regular ⟨.polynomial 12,[55,
    256,
    21,
    273,
    315],⟨areaIndex (2,3,8),true,(1784/15625)⟩⟩,
    .regular ⟨.polynomial 13,[325,
    257,
    17,
    274,
    316],⟨areaIndex (2,7,8),true,(19929/200000)⟩⟩,
    .regular ⟨.polynomial 14,[27,
    251,
    299,
    11,
    309],⟨areaIndex (2,8,9),true,(25217/250000)⟩⟩,
    .regular ⟨.polynomial 16,[26,
    304,
    319,
    21,
    316],⟨areaIndex (0,4,6),true,(22179/200000)⟩⟩,
    .regular ⟨.polynomial 76,[76,
    42,
    19,
    264,
    315],⟨areaIndex (4,7,9),true,(93317/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[26,
    254,
    302,
    12,
    312],⟨areaIndex (3,8,9),true,(48481/500000)⟩⟩]
def state30 : List Endpoint := [⟨areaIndex (3,8,9),true,(48481/500000)⟩,
    ⟨areaIndex (4,7,9),true,(93317/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(22179/200000)⟩,
    ⟨areaIndex (2,8,9),true,(25217/250000)⟩,
    ⟨areaIndex (2,7,8),true,(19929/200000)⟩,
    ⟨areaIndex (2,3,8),true,(1784/15625)⟩,
    ⟨areaIndex (0,3,7),true,(29649/200000)⟩,
    ⟨areaIndex (1,2,8),true,(55787/500000)⟩] ++ state29
theorem checked30 : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step := [.regular ⟨.polynomial 18,[26,
    255,
    303,
    266,
    243],⟨areaIndex (0,4,9),true,(18703/100000)⟩⟩,
    .regular ⟨.polynomial 71,[323,
    10,
    308,
    58,
    248],⟨areaIndex (0,5,6),true,(112329/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[24,
    257,
    305,
    12,
    315],⟨areaIndex (7,8,9),true,(48399/500000)⟩⟩,
    .regular ⟨.polynomial 77,[23,
    282,
    301,
    59,
    304],⟨areaIndex (2,5,7),true,(54067/500000)⟩⟩,
    .regular ⟨.polynomial 72,[24,
    264,
    22,
    18,
    289],⟨areaIndex (2,4,5),true,(8173/50000)⟩⟩,
    .regular ⟨.polynomial 22,[65,
    265,
    23,
    18,
    294],⟨areaIndex (3,4,5),true,(154779/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[41,
    265,
    48,
    272,
    38],⟨areaIndex (1,4,9),true,(136111/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[42,
    266,
    49,
    273,
    41],⟨areaIndex (3,5,9),true,(23259/200000)⟩⟩]
def state31 : List Endpoint := [⟨areaIndex (3,5,9),true,(23259/200000)⟩,
    ⟨areaIndex (1,4,9),true,(136111/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(154779/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(8173/50000)⟩,
    ⟨areaIndex (2,5,7),true,(54067/500000)⟩,
    ⟨areaIndex (7,8,9),true,(48399/500000)⟩,
    ⟨areaIndex (0,5,6),true,(112329/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(18703/100000)⟩] ++ state30
theorem checked31 : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step := [.regular ⟨.polynomial 65,[68,
    270,
    303,
    21,
    277],⟨areaIndex (1,3,8),true,(4639/40000)⟩⟩,
    .regular ⟨.polynomial 66,[304,
    17,
    25,
    271,
    274],⟨areaIndex (1,7,8),true,(23281/200000)⟩⟩,
    .regular ⟨.polynomial 67,[301,
    19,
    298,
    21,
    255],⟨areaIndex (1,6,8),true,(193463/1000000)⟩⟩,
    .regular ⟨.polynomial 67,[302,
    20,
    299,
    22,
    56],⟨areaIndex (4,5,6),true,(144651/1000000)⟩⟩,
    .regular ⟨.polynomial 73,[30,
    20,
    28,
    272,
    297],⟨areaIndex (4,5,7),true,(37701/250000)⟩⟩,
    .regular ⟨.polynomial 68,[299,
    262,
    2,
    263,
    211],⟨areaIndex (1,8,9),true,(33171/250000)⟩⟩,
    .regular ⟨.polynomial 74,[72,
    276,
    293,
    27,
    291],⟨areaIndex (3,4,7),true,(24581/200000)⟩⟩,
    .regular ⟨.polynomial 27,[73,
    270,
    30,
    281,
    282],⟨areaIndex (2,4,9),true,(28247/250000)⟩⟩]
def state32 : List Endpoint := [⟨areaIndex (2,4,9),true,(28247/250000)⟩,
    ⟨areaIndex (3,4,7),true,(24581/200000)⟩,
    ⟨areaIndex (1,8,9),true,(33171/250000)⟩,
    ⟨areaIndex (4,5,7),true,(37701/250000)⟩,
    ⟨areaIndex (4,5,6),true,(144651/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(193463/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(23281/200000)⟩,
    ⟨areaIndex (1,3,8),true,(4639/40000)⟩] ++ state31
theorem checked32 : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step := [.regular ⟨.polynomial 28,[72,
    278,
    295,
    28,
    293],⟨areaIndex (3,5,7),true,(125189/1000000)⟩⟩,
    .support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [47,
    334] ⟨areaIndex (0,2,3),true,(164659/1000000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [35,
    285] ⟨areaIndex (1,3,4),true,(216461/1000000)⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [8,
    266] ⟨areaIndex (1,3,6),true,(107273/1000000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [35,
    287] ⟨areaIndex (2,3,4),true,(46331/250000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [30,
    285] ⟨areaIndex (3,5,6),true,(167009/1000000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [36,
    286] ⟨areaIndex (2,3,5),true,(177293/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[362,
    314,
    25,
    361,
    54,
    30,
    38],⟨areaIndex (2,6,8),true,(218329/1000000)⟩⟩]
def state33 : List Endpoint := [⟨areaIndex (2,6,8),true,(218329/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(177293/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(167009/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(46331/250000)⟩,
    ⟨areaIndex (1,3,6),true,(107273/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(216461/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(164659/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(125189/1000000)⟩] ++ state32
theorem checked33 : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[363,
    315,
    26,
    362,
    54,
    60,
    8],⟨areaIndex (2,6,9),true,(174169/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[364,
    316,
    27,
    363,
    52,
    16,
    38],⟨areaIndex (3,6,8),true,(26847/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[365,
    317,
    28,
    364,
    52,
    61,
    292],⟨areaIndex (3,6,9),true,(162389/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[366,
    318,
    29,
    365,
    49,
    17,
    37],⟨areaIndex (6,7,8),true,(214763/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[367,
    319,
    30,
    366,
    49,
    61,
    29],⟨areaIndex (6,7,9),true,(16177/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[361,
    303,
    27,
    360,
    58,
    8,
    23],⟨areaIndex (3,4,6),true,(192027/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[362,
    304,
    28,
    361,
    55,
    306,
    17],⟨areaIndex (4,6,7),true,(66861/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[350,
    5,
    338,
    353,
    367,
    22],⟨areaIndex (1,6,8),false,(440617/1000000)⟩⟩]
def state34 : List Endpoint := [⟨areaIndex (1,6,8),false,(440617/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(66861/500000)⟩,
    ⟨areaIndex (3,4,6),true,(192027/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(16177/100000)⟩,
    ⟨areaIndex (6,7,8),true,(214763/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(162389/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(26847/125000)⟩,
    ⟨areaIndex (2,6,9),true,(174169/1000000)⟩] ++ state33
theorem checked34 : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step := [.regular ⟨.barycentric ⟨(0,3,8),6,2,8,true⟩,[351,
    6,
    339,
    354,
    359,
    37],⟨areaIndex (2,6,8),false,(307533/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[346,
    288,
    336,
    32,
    39,
    18,
    295],⟨areaIndex (3,7,9),true,(52543/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[319,
    43,
    23,
    322,
    332,
    30,
    38],⟨areaIndex (2,6,7),true,(12069/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[302,
    290,
    35,
    301,
    63,
    351,
    58],⟨areaIndex (0,5,9),true,(22769/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[303,
    291,
    36,
    302,
    55,
    54,
    322],⟨areaIndex (1,5,9),true,(4199/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[304,
    292,
    37,
    303,
    16,
    52],⟨areaIndex (2,4,9),true,(2261/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[305,
    293,
    38,
    304,
    15,
    33,
    52],⟨areaIndex (2,5,9),true,(55897/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[306,
    294,
    39,
    305,
    9,
    50],⟨areaIndex (4,6,9),true,(112599/1000000)⟩⟩]
def state35 : List Endpoint := [⟨areaIndex (4,6,9),true,(112599/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(55897/250000)⟩,
    ⟨areaIndex (2,4,9),true,(2261/20000)⟩,
    ⟨areaIndex (1,5,9),true,(4199/10000)⟩,
    ⟨areaIndex (0,5,9),true,(22769/100000)⟩,
    ⟨areaIndex (2,6,7),true,(12069/125000)⟩,
    ⟨areaIndex (3,7,9),true,(52543/500000)⟩,
    ⟨areaIndex (2,6,8),false,(307533/500000)⟩] ++ state34
theorem checked35 : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[307,
    295,
    40,
    306,
    18,
    28,
    49],⟨areaIndex (5,6,9),true,(102789/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[308,
    296,
    41,
    307,
    24,
    28,
    49],⟨areaIndex (5,7,9),true,(188233/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[240,
    291,
    292,
    1,
    62,
    89,
    49],⟨areaIndex (1,2,9),true,(8787/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[241,
    292,
    293,
    2,
    62,
    23,
    34],⟨areaIndex (1,3,9),true,(148253/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[242,
    293,
    294,
    3,
    62,
    335,
    333],⟨areaIndex (1,4,9),false,(89593/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[243,
    294,
    295,
    4,
    61,
    91,
    35],⟨areaIndex (1,7,9),true,(3591/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[244,
    295,
    296,
    5,
    24,
    310],⟨areaIndex (3,5,9),false,(382749/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[378,
    354,
    23],⟨areaIndex (0,2,8),true,(404329/1000000)⟩⟩]
def state36 : List Endpoint := [⟨areaIndex (0,2,8),true,(404329/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(382749/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(3591/25000)⟩,
    ⟨areaIndex (1,4,9),false,(89593/200000)⟩,
    ⟨areaIndex (1,3,9),true,(148253/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(8787/62500)⟩,
    ⟨areaIndex (5,7,9),true,(188233/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(102789/500000)⟩] ++ state35
theorem checked36 : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step := [.regular ⟨.polynomial 39,[379,
    354,
    23],⟨areaIndex (0,2,9),true,(360169/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[51,
    371,
    19],⟨areaIndex (0,3,4),true,(197961/500000)⟩⟩,
    .regular ⟨.polynomial 41,[48,
    372,
    28],⟨areaIndex (0,3,5),true,(186169/500000)⟩⟩,
    .regular ⟨.polynomial 42,[373,
    358,
    25],⟨areaIndex (0,3,8),true,(50097/125000)⟩⟩,
    .regular ⟨.polynomial 43,[374,
    358,
    25],⟨areaIndex (0,3,9),true,(348389/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[55,
    361,
    22],⟨areaIndex (0,4,7),true,(337617/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[357,
    53,
    309],⟨areaIndex (0,4,8),true,(37303/100000)⟩⟩,
    .regular ⟨.polynomial 47,[358,
    19,
    305],⟨areaIndex (0,5,8),true,(41369/100000)⟩⟩]
def state37 : List Endpoint := [⟨areaIndex (0,5,8),true,(41369/100000)⟩,
    ⟨areaIndex (0,4,8),true,(37303/100000)⟩,
    ⟨areaIndex (0,4,7),true,(337617/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(348389/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(50097/125000)⟩,
    ⟨areaIndex (0,3,5),true,(186169/500000)⟩,
    ⟨areaIndex (0,3,4),true,(197961/500000)⟩,
    ⟨areaIndex (0,2,9),true,(360169/1000000)⟩] ++ state36
theorem checked37 : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step := [.regular ⟨.polynomial 48,[364,
    363,
    28],⟨areaIndex (0,7,8),true,(400763/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[365,
    363,
    28],⟨areaIndex (0,7,9),true,(34777/100000)⟩⟩,
    .regular ⟨.polynomial 51,[346,
    38,
    36],⟨areaIndex (1,3,5),true,(183641/500000)⟩⟩,
    .regular ⟨.polynomial 52,[347,
    350,
    47],⟨areaIndex (1,4,5),true,(330651/1000000)⟩⟩,
    .regular ⟨.polynomial 53,[46,
    53,
    315],⟨areaIndex (1,4,8),true,(72359/200000)⟩⟩,
    .regular ⟨.polynomial 55,[64,
    23,
    316],⟨areaIndex (2,4,8),true,(153459/500000)⟩⟩,
    .regular ⟨.polynomial 56,[65,
    23,
    312],⟨areaIndex (2,5,8),true,(26091/62500)⟩⟩,
    .regular ⟨.polynomial 57,[63,
    329,
    318],⟨areaIndex (3,4,8),true,(141481/500000)⟩⟩]
def state38 : List Endpoint := [⟨areaIndex (3,4,8),true,(141481/500000)⟩,
    ⟨areaIndex (2,5,8),true,(26091/62500)⟩,
    ⟨areaIndex (2,4,8),true,(153459/500000)⟩,
    ⟨areaIndex (1,4,8),true,(72359/200000)⟩,
    ⟨areaIndex (1,4,5),true,(330651/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(183641/500000)⟩,
    ⟨areaIndex (0,7,9),true,(34777/100000)⟩,
    ⟨areaIndex (0,7,8),true,(400763/1000000)⟩] ++ state37
theorem checked38 : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step := [.regular ⟨.polynomial 58,[64,
    56,
    314],⟨areaIndex (3,5,8),true,(306257/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[320,
    25,
    314],⟨areaIndex (4,6,8),true,(298599/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[321,
    67,
    63],⟨areaIndex (4,7,8),true,(56623/200000)⟩⟩,
    .regular ⟨.polynomial 61,[317,
    26,
    316],⟨areaIndex (5,6,8),true,(195789/500000)⟩⟩,
    .regular ⟨.polynomial 62,[318,
    26,
    65],⟨areaIndex (5,7,8),true,(378031/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[409,
    73,
    21,
    367,
    398],⟨areaIndex (1,2,8),true,(55863/500000)⟩⟩,
    .regular ⟨.polynomial 78,[400,
    55,
    16,
    349,
    391],⟨areaIndex (2,4,7),true,(93183/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[53,
    333,
    19,
    350,
    348],⟨areaIndex (0,3,7),true,(2971/20000)⟩⟩]
def state39 : List Endpoint := [⟨areaIndex (0,3,7),true,(2971/20000)⟩,
    ⟨areaIndex (2,4,7),true,(93183/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(55863/500000)⟩,
    ⟨areaIndex (5,7,8),true,(378031/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(195789/500000)⟩,
    ⟨areaIndex (4,7,8),true,(56623/200000)⟩,
    ⟨areaIndex (4,6,8),true,(298599/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(306257/1000000)⟩] ++ state38
theorem checked39 : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step := [.regular ⟨.polynomial 12,[54,
    334,
    20,
    351,
    393],⟨areaIndex (2,3,8),true,(114411/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[403,
    335,
    16,
    352,
    394],⟨areaIndex (2,7,8),true,(99909/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[26,
    329,
    377,
    12,
    387],⟨areaIndex (2,8,9),true,(20191/200000)⟩⟩,
    .regular ⟨.polynomial 16,[25,
    382,
    397,
    20,
    394],⟨areaIndex (0,4,6),true,(13929/125000)⟩⟩,
    .regular ⟨.polynomial 76,[75,
    42,
    18,
    342,
    393],⟨areaIndex (4,7,9),true,(11719/125000)⟩⟩,
    .regular ⟨.polynomial 17,[25,
    332,
    380,
    13,
    390],⟨areaIndex (3,8,9),true,(97051/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[25,
    333,
    381,
    344,
    321],⟨areaIndex (0,4,9),true,(187697/1000000)⟩⟩,
    .regular ⟨.polynomial 71,[401,
    11,
    386,
    57,
    326],⟨areaIndex (0,5,6),true,(113983/1000000)⟩⟩]
def state40 : List Endpoint := [⟨areaIndex (0,5,6),true,(113983/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(187697/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(97051/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(11719/125000)⟩,
    ⟨areaIndex (0,4,6),true,(13929/125000)⟩,
    ⟨areaIndex (2,8,9),true,(20191/200000)⟩,
    ⟨areaIndex (2,7,8),true,(99909/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(114411/1000000)⟩] ++ state39
theorem checked40 : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step := [.regular ⟨.polynomial 19,[23,
    335,
    383,
    13,
    393],⟨areaIndex (7,8,9),true,(9707/100000)⟩⟩,
    .regular ⟨.polynomial 77,[101,
    360,
    379,
    58,
    382],⟨areaIndex (2,5,7),true,(109111/1000000)⟩⟩,
    .regular ⟨.polynomial 72,[102,
    342,
    22,
    19,
    367],⟨areaIndex (2,4,5),true,(166373/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[64,
    343,
    23,
    19,
    372],⟨areaIndex (3,4,5),true,(38963/250000)⟩⟩,
    .regular ⟨.polynomial 64,[40,
    343,
    47,
    350,
    37],⟨areaIndex (1,4,9),true,(138049/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[41,
    344,
    48,
    351,
    40],⟨areaIndex (3,5,9),true,(117951/1000000)⟩⟩,
    .regular ⟨.polynomial 65,[67,
    348,
    381,
    22,
    355],⟨areaIndex (1,3,8),true,(11633/100000)⟩⟩,
    .regular ⟨.polynomial 66,[382,
    18,
    103,
    349,
    352],⟨areaIndex (1,7,8),true,(117303/1000000)⟩⟩]
def state41 : List Endpoint := [⟨areaIndex (1,7,8),true,(117303/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(11633/100000)⟩,
    ⟨areaIndex (3,5,9),true,(117951/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(138049/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(38963/250000)⟩,
    ⟨areaIndex (2,4,5),true,(166373/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(109111/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(9707/100000)⟩] ++ state40
theorem checked41 : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step := [.regular ⟨.polynomial 67,[379,
    20,
    376,
    22,
    333],⟨areaIndex (1,6,8),true,(38963/200000)⟩⟩,
    .regular ⟨.polynomial 67,[380,
    21,
    377,
    23,
    57],⟨areaIndex (4,5,6),true,(72837/500000)⟩⟩,
    .regular ⟨.polynomial 73,[30,
    21,
    106,
    350,
    375],⟨areaIndex (4,5,7),true,(76657/500000)⟩⟩,
    .regular ⟨.polynomial 68,[377,
    340,
    2,
    341,
    289],⟨areaIndex (1,8,9),true,(132887/1000000)⟩⟩,
    .regular ⟨.polynomial 74,[71,
    354,
    371,
    28,
    369],⟨areaIndex (3,4,7),true,(123027/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[72,
    348,
    31,
    359,
    360],⟨areaIndex (2,4,9),true,(113117/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[71,
    356,
    373,
    29,
    371],⟨areaIndex (3,5,7),true,(127037/1000000)⟩⟩,
    .regular ⟨.polynomial 79,[369,
    67,
    60,
    27,
    62],⟨areaIndex (5,6,7),true,(46971/500000)⟩⟩]
def state42 : List Endpoint := [⟨areaIndex (5,6,7),true,(46971/500000)⟩,
    ⟨areaIndex (3,5,7),true,(127037/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(113117/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(123027/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(132887/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(76657/500000)⟩,
    ⟨areaIndex (4,5,6),true,(72837/500000)⟩,
    ⟨areaIndex (1,6,8),true,(38963/200000)⟩] ++ state41
theorem checked42 : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step := [.support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [47,
    413] ⟨areaIndex (0,2,3),true,(20613/125000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [36,
    364] ⟨areaIndex (1,3,4),true,(218669/1000000)⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [9,
    345] ⟨areaIndex (1,3,6),true,(108023/1000000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [37,
    366] ⟨areaIndex (2,3,4),true,(185501/1000000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [32,
    364] ⟨areaIndex (3,5,6),true,(168799/1000000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [38,
    365] ⟨areaIndex (2,3,5),true,(35991/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[441,
    393,
    26,
    440,
    54,
    32,
    40],⟨areaIndex (2,6,8),true,(54637/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[442,
    394,
    27,
    441,
    54,
    60,
    9],⟨areaIndex (2,6,9),true,(43607/250000)⟩⟩]
def state43 : List Endpoint := [⟨areaIndex (2,6,9),true,(43607/250000)⟩,
    ⟨areaIndex (2,6,8),true,(54637/250000)⟩,
    ⟨areaIndex (2,3,5),true,(35991/200000)⟩,
    ⟨areaIndex (3,5,6),true,(168799/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(185501/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(108023/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(218669/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(20613/125000)⟩] ++ state42
theorem checked43 : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[443,
    395,
    28,
    442,
    52,
    17,
    40],⟨areaIndex (3,6,8),true,(26889/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[444,
    396,
    29,
    443,
    52,
    61,
    371],⟨areaIndex (3,6,9),true,(6537/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[445,
    397,
    30,
    444,
    49,
    18,
    39],⟨areaIndex (6,7,8),true,(215689/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[446,
    398,
    31,
    445,
    49,
    61,
    30],⟨areaIndex (6,7,9),true,(162469/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[440,
    382,
    28,
    439,
    58,
    8,
    24],⟨areaIndex (3,4,6),true,(96619/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[441,
    383,
    29,
    440,
    55,
    38,
    18],⟨areaIndex (4,6,7),true,(67189/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[429,
    5,
    417,
    432,
    446,
    23],⟨areaIndex (1,6,8),false,(88113/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,2,8,true⟩,[430,
    6,
    418,
    433,
    438,
    38],⟨areaIndex (2,6,8),false,(76879/125000)⟩⟩]
def state44 : List Endpoint := [⟨areaIndex (2,6,8),false,(76879/125000)⟩,
    ⟨areaIndex (1,6,8),false,(88113/200000)⟩,
    ⟨areaIndex (4,6,7),true,(67189/500000)⟩,
    ⟨areaIndex (3,4,6),true,(96619/500000)⟩,
    ⟨areaIndex (6,7,9),true,(162469/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(215689/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(6537/40000)⟩,
    ⟨areaIndex (3,6,8),true,(26889/125000)⟩] ++ state43
theorem checked44 : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[425,
    367,
    415,
    33,
    40,
    19,
    374],⟨areaIndex (3,7,9),true,(52573/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[398,
    45,
    24,
    401,
    411,
    31,
    39],⟨areaIndex (2,6,7),true,(24197/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[381,
    369,
    36,
    380,
    63,
    430,
    58],⟨areaIndex (0,5,9),true,(115443/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[382,
    370,
    37,
    381,
    56,
    55,
    401],⟨areaIndex (1,5,9),true,(211151/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[383,
    371,
    38,
    382,
    16,
    54],⟨areaIndex (2,4,9),true,(56579/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[384,
    372,
    39,
    383,
    15,
    34,
    54],⟨areaIndex (2,5,9),true,(227193/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[385,
    373,
    40,
    384,
    9,
    52],⟨areaIndex (4,6,9),true,(1766/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[386,
    374,
    41,
    385,
    18,
    29,
    51],⟨areaIndex (5,6,9),true,(207497/1000000)⟩⟩]
def state45 : List Endpoint := [⟨areaIndex (5,6,9),true,(207497/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(1766/15625)⟩,
    ⟨areaIndex (2,5,9),true,(227193/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(56579/500000)⟩,
    ⟨areaIndex (1,5,9),true,(211151/500000)⟩,
    ⟨areaIndex (0,5,9),true,(115443/500000)⟩,
    ⟨areaIndex (2,6,7),true,(24197/250000)⟩,
    ⟨areaIndex (3,7,9),true,(52573/500000)⟩] ++ state44
theorem checked45 : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[387,
    375,
    42,
    386,
    25,
    29,
    51],⟨areaIndex (5,7,9),true,(191017/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[319,
    370,
    371,
    1,
    141,
    168,
    51],⟨areaIndex (1,2,9),true,(140699/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[320,
    371,
    372,
    2,
    63,
    23,
    35],⟨areaIndex (1,3,9),true,(149609/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[321,
    372,
    373,
    3,
    63,
    414,
    412],⟨areaIndex (1,4,9),false,(8953/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[322,
    373,
    374,
    4,
    140,
    170,
    36],⟨areaIndex (1,7,9),true,(143943/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[323,
    374,
    375,
    5,
    24,
    389],⟨areaIndex (3,5,9),false,(382481/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[457,
    433,
    23],⟨areaIndex (0,2,8),true,(101137/250000)⟩⟩,
    .regular ⟨.polynomial 39,[458,
    433,
    23],⟨areaIndex (0,2,9),true,(90107/250000)⟩⟩]
def state46 : List Endpoint := [⟨areaIndex (0,2,9),true,(90107/250000)⟩,
    ⟨areaIndex (0,2,8),true,(101137/250000)⟩,
    ⟨areaIndex (3,5,9),false,(382481/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(143943/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(8953/20000)⟩,
    ⟨areaIndex (1,3,9),true,(149609/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(140699/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(191017/1000000)⟩] ++ state45
theorem checked46 : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step := [.regular ⟨.polynomial 40,[52,
    450,
    19],⟨areaIndex (0,3,4),true,(39767/100000)⟩⟩,
    .regular ⟨.polynomial 41,[49,
    451,
    28],⟨areaIndex (0,3,5),true,(187891/500000)⟩⟩,
    .regular ⟨.polynomial 42,[452,
    437,
    25],⟨areaIndex (0,3,8),true,(50139/125000)⟩⟩,
    .regular ⟨.polynomial 43,[453,
    437,
    25],⟨areaIndex (0,3,9),true,(13977/40000)⟩⟩,
    .regular ⟨.polynomial 44,[56,
    440,
    22],⟨areaIndex (0,4,7),true,(33881/100000)⟩⟩,
    .regular ⟨.polynomial 45,[436,
    54,
    388],⟨areaIndex (0,4,8),true,(373697/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[437,
    19,
    384],⟨areaIndex (0,5,8),true,(208443/500000)⟩⟩,
    .regular ⟨.polynomial 48,[443,
    442,
    28],⟨areaIndex (0,7,8),true,(401689/1000000)⟩⟩]
def state47 : List Endpoint := [⟨areaIndex (0,7,8),true,(401689/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(208443/500000)⟩,
    ⟨areaIndex (0,4,8),true,(373697/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(33881/100000)⟩,
    ⟨areaIndex (0,3,9),true,(13977/40000)⟩,
    ⟨areaIndex (0,3,8),true,(50139/125000)⟩,
    ⟨areaIndex (0,3,5),true,(187891/500000)⟩,
    ⟨areaIndex (0,3,4),true,(39767/100000)⟩] ++ state46
theorem checked47 : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step := [.regular ⟨.polynomial 49,[444,
    442,
    28],⟨areaIndex (0,7,9),true,(348469/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[425,
    38,
    36],⟨areaIndex (1,3,5),true,(184911/500000)⟩⟩,
    .regular ⟨.polynomial 52,[426,
    429,
    48],⟨areaIndex (1,4,5),true,(165837/500000)⟩⟩,
    .regular ⟨.polynomial 53,[47,
    54,
    394],⟨areaIndex (1,4,8),true,(11373/31250)⟩⟩,
    .regular ⟨.polynomial 54,[428,
    186,
    44],⟨areaIndex (1,5,7),true,(75609/250000)⟩⟩,
    .regular ⟨.polynomial 55,[66,
    24,
    396],⟨areaIndex (2,4,8),true,(307113/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[67,
    24,
    392],⟨areaIndex (2,5,8),true,(105287/250000)⟩⟩,
    .regular ⟨.polynomial 57,[65,
    409,
    398],⟨areaIndex (3,4,8),true,(283051/1000000)⟩⟩]
def state48 : List Endpoint := [⟨areaIndex (3,4,8),true,(283051/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(105287/250000)⟩,
    ⟨areaIndex (2,4,8),true,(307113/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(75609/250000)⟩,
    ⟨areaIndex (1,4,8),true,(11373/31250)⟩,
    ⟨areaIndex (1,4,5),true,(165837/500000)⟩,
    ⟨areaIndex (1,3,5),true,(184911/500000)⟩,
    ⟨areaIndex (0,7,9),true,(348469/1000000)⟩] ++ state47
theorem checked48 : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step := [.regular ⟨.polynomial 58,[66,
    58,
    394],⟨areaIndex (3,5,8),true,(154001/500000)⟩⟩,
    .regular ⟨.polynomial 59,[400,
    26,
    394],⟨areaIndex (4,6,8),true,(18689/62500)⟩⟩,
    .regular ⟨.polynomial 60,[401,
    69,
    65],⟨areaIndex (4,7,8),true,(141911/500000)⟩⟩,
    .regular ⟨.polynomial 61,[397,
    27,
    396],⟨areaIndex (5,6,8),true,(393497/1000000)⟩⟩,
    .regular ⟨.polynomial 62,[398,
    27,
    67],⟨areaIndex (5,7,8),true,(381087/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[489,
    75,
    22,
    447,
    478],⟨areaIndex (1,2,8),true,(111833/1000000)⟩⟩,
    .regular ⟨.polynomial 78,[480,
    57,
    17,
    429,
    471],⟨areaIndex (2,4,7),true,(93449/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[54,
    413,
    20,
    430,
    428],⟨areaIndex (0,3,7),true,(148703/1000000)⟩⟩]
def state49 : List Endpoint := [⟨areaIndex (0,3,7),true,(148703/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(93449/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(111833/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(381087/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(393497/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(141911/500000)⟩,
    ⟨areaIndex (4,6,8),true,(18689/62500)⟩,
    ⟨areaIndex (3,5,8),true,(154001/500000)⟩] ++ state48
theorem checked49 : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step := [.regular ⟨.polynomial 12,[55,
    414,
    21,
    431,
    473],⟨areaIndex (2,3,8),true,(114529/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[483,
    415,
    17,
    432,
    474],⟨areaIndex (2,7,8),true,(1564/15625)⟩⟩,
    .regular ⟨.polynomial 14,[27,
    409,
    457,
    12,
    467],⟨areaIndex (2,8,9),true,(50507/500000)⟩⟩,
    .regular ⟨.polynomial 16,[26,
    462,
    477,
    21,
    474],⟨areaIndex (0,4,6),true,(55891/500000)⟩⟩,
    .regular ⟨.polynomial 80,[27,
    418,
    4,
    12,
    475],⟨areaIndex (3,4,7),true,(24643/200000)⟩⟩,
    .regular ⟨.polynomial 76,[78,
    44,
    20,
    423,
    474],⟨areaIndex (4,7,9),true,(1469/15625)⟩⟩,
    .regular ⟨.polynomial 17,[27,
    413,
    461,
    14,
    471],⟨areaIndex (3,8,9),true,(97111/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[27,
    414,
    462,
    425,
    402],⟨areaIndex (0,4,9),true,(188137/1000000)⟩⟩]
def state50 : List Endpoint := [⟨areaIndex (0,4,9),true,(188137/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(97111/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(1469/15625)⟩,
    ⟨areaIndex (3,4,7),true,(24643/200000)⟩,
    ⟨areaIndex (0,4,6),true,(55891/500000)⟩,
    ⟨areaIndex (2,8,9),true,(50507/500000)⟩,
    ⟨areaIndex (2,7,8),true,(1564/15625)⟩,
    ⟨areaIndex (2,3,8),true,(114529/1000000)⟩] ++ state49
theorem checked50 : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step := [.regular ⟨.polynomial 63,[30,
    467,
    482,
    25,
    479],⟨areaIndex (0,5,6),true,(114869/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[25,
    416,
    464,
    14,
    474],⟨areaIndex (7,8,9),true,(48651/500000)⟩⟩,
    .regular ⟨.polynomial 77,[182,
    441,
    460,
    60,
    463],⟨areaIndex (2,5,7),true,(54859/500000)⟩⟩,
    .regular ⟨.polynomial 72,[183,
    423,
    24,
    20,
    448],⟨areaIndex (2,4,5),true,(42007/250000)⟩⟩,
    .regular ⟨.polynomial 22,[66,
    424,
    25,
    20,
    453],⟨areaIndex (3,4,5),true,(156571/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[42,
    424,
    49,
    431,
    39],⟨areaIndex (1,4,9),true,(139059/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[43,
    425,
    50,
    432,
    42],⟨areaIndex (3,5,9),true,(23763/200000)⟩⟩,
    .regular ⟨.polynomial 81,[29,
    429,
    462,
    22,
    432],⟨areaIndex (1,3,8),true,(11701/100000)⟩⟩]
def state51 : List Endpoint := [⟨areaIndex (1,3,8),true,(11701/100000)⟩,
    ⟨areaIndex (3,5,9),true,(23763/200000)⟩,
    ⟨areaIndex (1,4,9),true,(139059/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(156571/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(42007/250000)⟩,
    ⟨areaIndex (2,5,7),true,(54859/500000)⟩,
    ⟨areaIndex (7,8,9),true,(48651/500000)⟩,
    ⟨areaIndex (0,5,6),true,(114869/1000000)⟩] ++ state50
theorem checked51 : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step := [.regular ⟨.polynomial 66,[463,
    19,
    27,
    430,
    433],⟨areaIndex (1,7,8),true,(117993/1000000)⟩⟩,
    .regular ⟨.polynomial 67,[460,
    21,
    457,
    23,
    414],⟨areaIndex (1,6,8),true,(195477/1000000)⟩⟩,
    .regular ⟨.polynomial 67,[461,
    22,
    458,
    24,
    59],⟨areaIndex (4,5,6),true,(73093/500000)⟩⟩,
    .regular ⟨.polynomial 73,[32,
    22,
    30,
    431,
    456],⟨areaIndex (4,5,7),true,(38701/250000)⟩⟩,
    .regular ⟨.polynomial 68,[458,
    421,
    2,
    422,
    370],⟨areaIndex (1,8,9),true,(66493/500000)⟩⟩,
    .regular ⟨.polynomial 27,[73,
    428,
    31,
    439,
    440],⟨areaIndex (2,4,9),true,(113203/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[72,
    436,
    453,
    29,
    451],⟨areaIndex (3,5,7),true,(25639/200000)⟩⟩,
    .regular ⟨.polynomial 79,[449,
    68,
    61,
    27,
    63],⟨areaIndex (5,6,7),true,(94539/1000000)⟩⟩]
def state52 : List Endpoint := [⟨areaIndex (5,6,7),true,(94539/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(25639/200000)⟩,
    ⟨areaIndex (2,4,9),true,(113203/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(66493/500000)⟩,
    ⟨areaIndex (4,5,7),true,(38701/250000)⟩,
    ⟨areaIndex (4,5,6),true,(73093/500000)⟩,
    ⟨areaIndex (1,6,8),true,(195477/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(117993/1000000)⟩] ++ state51
theorem checked52 : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step := [.support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [48,
    493] ⟨areaIndex (0,2,3),true,(165023/1000000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [37,
    444] ⟨areaIndex (1,3,4),true,(219963/1000000)⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [8,
    425] ⟨areaIndex (1,3,6),true,(10839/100000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [37,
    446] ⟨areaIndex (2,3,4),true,(185619/1000000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [32,
    444] ⟨areaIndex (3,5,6),true,(169627/1000000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [38,
    445] ⟨areaIndex (2,3,5),true,(90773/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[521,
    473,
    26,
    520,
    55,
    32,
    40],⟨areaIndex (2,6,8),true,(218699/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[522,
    474,
    27,
    521,
    55,
    61,
    9],⟨areaIndex (2,6,9),true,(8729/50000)⟩⟩]
def state53 : List Endpoint := [⟨areaIndex (2,6,9),true,(8729/50000)⟩,
    ⟨areaIndex (2,6,8),true,(218699/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(90773/500000)⟩,
    ⟨areaIndex (3,5,6),true,(169627/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(185619/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(10839/100000)⟩,
    ⟨areaIndex (1,3,4),true,(219963/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(165023/1000000)⟩] ++ state52
theorem checked53 : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[523,
    475,
    28,
    522,
    53,
    16,
    40],⟨areaIndex (3,6,8),true,(215587/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[524,
    476,
    29,
    523,
    53,
    62,
    451],⟨areaIndex (3,6,9),true,(32811/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[525,
    477,
    30,
    524,
    50,
    17,
    39],⟨areaIndex (6,7,8),true,(108217/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[526,
    478,
    31,
    525,
    50,
    62,
    29],⟨areaIndex (6,7,9),true,(509/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[520,
    462,
    27,
    519,
    59,
    8,
    23],⟨areaIndex (3,4,6),true,(97017/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[521,
    463,
    28,
    520,
    56,
    38,
    17],⟨areaIndex (4,6,7),true,(26987/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[513,
    9,
    29,
    512,
    527,
    485,
    49],⟨areaIndex (1,6,7),true,(28899/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[510,
    6,
    498,
    513,
    527,
    23],⟨areaIndex (1,6,8),false,(440467/1000000)⟩⟩]
def state54 : List Endpoint := [⟨areaIndex (1,6,8),false,(440467/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(28899/250000)⟩,
    ⟨areaIndex (4,6,7),true,(26987/200000)⟩,
    ⟨areaIndex (3,4,6),true,(97017/500000)⟩,
    ⟨areaIndex (6,7,9),true,(509/3125)⟩,
    ⟨areaIndex (6,7,8),true,(108217/500000)⟩,
    ⟨areaIndex (3,6,9),true,(32811/200000)⟩,
    ⟨areaIndex (3,6,8),true,(215587/1000000)⟩] ++ state53
theorem checked54 : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step := [.regular ⟨.barycentric ⟨(0,3,8),6,2,8,true⟩,[511,
    7,
    499,
    514,
    519,
    39],⟨areaIndex (2,6,8),false,(123003/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[506,
    448,
    496,
    33,
    41,
    36,
    455],⟨areaIndex (3,7,9),true,(21039/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[479,
    46,
    24,
    482,
    492,
    31,
    40],⟨areaIndex (2,6,7),true,(19387/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[462,
    450,
    36,
    461,
    65,
    511,
    60],⟨areaIndex (0,5,9),true,(58103/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[463,
    451,
    37,
    462,
    58,
    57,
    482],⟨areaIndex (1,5,9),true,(423439/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[464,
    452,
    38,
    463,
    17,
    55],⟨areaIndex (2,4,9),true,(11323/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[465,
    453,
    39,
    464,
    16,
    34,
    55],⟨areaIndex (2,5,9),true,(229301/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[466,
    454,
    40,
    465,
    10,
    53],⟨areaIndex (4,6,9),true,(22661/200000)⟩⟩]
def state55 : List Endpoint := [⟨areaIndex (4,6,9),true,(22661/200000)⟩,
    ⟨areaIndex (2,5,9),true,(229301/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(11323/100000)⟩,
    ⟨areaIndex (1,5,9),true,(423439/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(58103/250000)⟩,
    ⟨areaIndex (2,6,7),true,(19387/200000)⟩,
    ⟨areaIndex (3,7,9),true,(21039/200000)⟩,
    ⟨areaIndex (2,6,8),false,(123003/200000)⟩] ++ state54
theorem checked55 : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[467,
    455,
    41,
    466,
    19,
    29,
    52],⟨areaIndex (5,6,9),true,(41681/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[468,
    456,
    42,
    467,
    26,
    29,
    52],⟨areaIndex (5,7,9),true,(96347/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[400,
    451,
    452,
    1,
    222,
    249,
    52],⟨areaIndex (1,2,9),true,(70387/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[401,
    452,
    453,
    2,
    65,
    24,
    35],⟨areaIndex (1,3,9),true,(150419/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[402,
    453,
    454,
    3,
    65,
    495,
    493],⟨areaIndex (1,4,9),false,(447497/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[403,
    454,
    455,
    4,
    64,
    14,
    36],⟨areaIndex (1,7,9),true,(14437/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[404,
    455,
    456,
    5,
    25,
    470],⟨areaIndex (3,5,9),false,(382357/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[538,
    514,
    24],⟨areaIndex (0,2,8),true,(404699/1000000)⟩⟩]
def state56 : List Endpoint := [⟨areaIndex (0,2,8),true,(404699/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(382357/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(14437/100000)⟩,
    ⟨areaIndex (1,4,9),false,(447497/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(150419/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(70387/500000)⟩,
    ⟨areaIndex (5,7,9),true,(96347/500000)⟩,
    ⟨areaIndex (5,6,9),true,(41681/200000)⟩] ++ state55
theorem checked56 : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step := [.regular ⟨.polynomial 39,[539,
    514,
    24],⟨areaIndex (0,2,9),true,(18029/50000)⟩⟩,
    .regular ⟨.polynomial 40,[53,
    531,
    20],⟨areaIndex (0,3,4),true,(12463/31250)⟩⟩,
    .regular ⟨.polynomial 41,[49,
    532,
    29],⟨areaIndex (0,3,5),true,(47187/125000)⟩⟩,
    .regular ⟨.polynomial 42,[533,
    518,
    26],⟨areaIndex (0,3,8),true,(401587/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[534,
    518,
    26],⟨areaIndex (0,3,9),true,(70011/200000)⟩⟩,
    .regular ⟨.polynomial 44,[57,
    521,
    23],⟨areaIndex (0,4,7),true,(339717/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[517,
    54,
    469],⟨areaIndex (0,4,8),true,(374137/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[518,
    19,
    465],⟨areaIndex (0,5,8),true,(104603/250000)⟩⟩]
def state57 : List Endpoint := [⟨areaIndex (0,5,8),true,(104603/250000)⟩,
    ⟨areaIndex (0,4,8),true,(374137/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(339717/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(70011/200000)⟩,
    ⟨areaIndex (0,3,8),true,(401587/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(47187/125000)⟩,
    ⟨areaIndex (0,3,4),true,(12463/31250)⟩,
    ⟨areaIndex (0,2,9),true,(18029/50000)⟩] ++ state56
theorem checked57 : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step := [.regular ⟨.polynomial 48,[524,
    523,
    29],⟨areaIndex (0,7,8),true,(201217/500000)⟩⟩,
    .regular ⟨.polynomial 49,[525,
    523,
    29],⟨areaIndex (0,7,9),true,(4361/12500)⟩⟩,
    .regular ⟨.polynomial 51,[506,
    39,
    37],⟨areaIndex (1,3,5),true,(371017/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[507,
    510,
    48],⟨areaIndex (1,4,5),true,(166093/500000)⟩⟩,
    .regular ⟨.polynomial 53,[47,
    54,
    475],⟨areaIndex (1,4,8),true,(73009/200000)⟩⟩,
    .regular ⟨.polynomial 54,[509,
    30,
    45],⟨areaIndex (1,5,7),true,(60627/200000)⟩⟩,
    .regular ⟨.polynomial 55,[67,
    24,
    477],⟨areaIndex (2,4,8),true,(76811/250000)⟩⟩,
    .regular ⟨.polynomial 56,[68,
    24,
    473],⟨areaIndex (2,5,8),true,(84663/200000)⟩⟩]
def state58 : List Endpoint := [⟨areaIndex (2,5,8),true,(84663/200000)⟩,
    ⟨areaIndex (2,4,8),true,(76811/250000)⟩,
    ⟨areaIndex (1,5,7),true,(60627/200000)⟩,
    ⟨areaIndex (1,4,8),true,(73009/200000)⟩,
    ⟨areaIndex (1,4,5),true,(166093/500000)⟩,
    ⟨areaIndex (1,3,5),true,(371017/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(4361/12500)⟩,
    ⟨areaIndex (0,7,8),true,(201217/500000)⟩] ++ state57
theorem checked58 : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step := [.regular ⟨.polynomial 57,[65,
    490,
    479],⟨areaIndex (3,4,8),true,(283111/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[66,
    58,
    475],⟨areaIndex (3,5,8),true,(154463/500000)⟩⟩,
    .regular ⟨.polynomial 59,[481,
    26,
    475],⟨areaIndex (4,6,8),true,(59861/200000)⟩⟩,
    .regular ⟨.polynomial 60,[482,
    69,
    65],⟨areaIndex (4,7,8),true,(142159/500000)⟩⟩,
    .regular ⟨.polynomial 61,[478,
    27,
    477],⟨areaIndex (5,6,8),true,(78881/200000)⟩⟩,
    .regular ⟨.polynomial 62,[479,
    27,
    67],⟨areaIndex (5,7,8),true,(95749/250000)⟩⟩,
    .regular ⟨.polynomial 8,[570,
    76,
    22,
    528,
    559],⟨areaIndex (1,2,8),true,(27977/250000)⟩⟩,
    .regular ⟨.polynomial 78,[561,
    74,
    17,
    510,
    552],⟨areaIndex (2,4,7),true,(9367/100000)⟩⟩]
def state59 : List Endpoint := [⟨areaIndex (2,4,7),true,(9367/100000)⟩,
    ⟨areaIndex (1,2,8),true,(27977/250000)⟩,
    ⟨areaIndex (5,7,8),true,(95749/250000)⟩,
    ⟨areaIndex (5,6,8),true,(78881/200000)⟩,
    ⟨areaIndex (4,7,8),true,(142159/500000)⟩,
    ⟨areaIndex (4,6,8),true,(59861/200000)⟩,
    ⟨areaIndex (3,5,8),true,(154463/500000)⟩,
    ⟨areaIndex (3,4,8),true,(283111/1000000)⟩] ++ state58
theorem checked59 : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step := [.regular ⟨.polynomial 12,[55,
    494,
    20,
    511,
    509],⟨areaIndex (0,3,7),true,(148859/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[56,
    495,
    21,
    512,
    554],⟨areaIndex (2,3,8),true,(114649/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[564,
    496,
    17,
    513,
    555],⟨areaIndex (2,7,8),true,(100247/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[27,
    490,
    538,
    12,
    548],⟨areaIndex (2,8,9),true,(50527/500000)⟩⟩,
    .regular ⟨.polynomial 16,[26,
    543,
    558,
    21,
    555],⟨areaIndex (0,4,6),true,(28003/250000)⟩⟩,
    .regular ⟨.polynomial 80,[27,
    499,
    4,
    12,
    556],⟨areaIndex (3,4,7),true,(15433/125000)⟩⟩,
    .regular ⟨.polynomial 76,[78,
    44,
    20,
    504,
    555],⟨areaIndex (4,7,9),true,(18837/200000)⟩⟩,
    .regular ⟨.polynomial 17,[27,
    494,
    542,
    14,
    552],⟨areaIndex (3,8,9),true,(97187/1000000)⟩⟩]
def state60 : List Endpoint := [⟨areaIndex (3,8,9),true,(97187/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(18837/200000)⟩,
    ⟨areaIndex (3,4,7),true,(15433/125000)⟩,
    ⟨areaIndex (0,4,6),true,(28003/250000)⟩,
    ⟨areaIndex (2,8,9),true,(50527/500000)⟩,
    ⟨areaIndex (2,7,8),true,(100247/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(114649/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(148859/1000000)⟩] ++ state59
theorem checked60 : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step := [.regular ⟨.polynomial 18,[27,
    495,
    543,
    506,
    483],⟨areaIndex (0,4,9),true,(37681/200000)⟩⟩,
    .regular ⟨.polynomial 63,[30,
    548,
    563,
    25,
    560],⟨areaIndex (0,5,6),true,(115339/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[25,
    497,
    545,
    14,
    555],⟨areaIndex (7,8,9),true,(48739/500000)⟩⟩,
    .regular ⟨.polynomial 77,[263,
    522,
    541,
    61,
    544],⟨areaIndex (2,5,7),true,(344/3125)⟩⟩,
    .regular ⟨.polynomial 72,[264,
    504,
    24,
    20,
    529],⟨areaIndex (2,4,5),true,(33793/200000)⟩⟩,
    .regular ⟨.polynomial 22,[67,
    505,
    25,
    20,
    534],⟨areaIndex (3,4,5),true,(78481/500000)⟩⟩,
    .regular ⟨.polynomial 64,[42,
    505,
    49,
    512,
    39],⟨areaIndex (1,4,9),true,(69789/500000)⟩⟩,
    .regular ⟨.polynomial 64,[43,
    506,
    50,
    513,
    42],⟨areaIndex (3,5,9),true,(5963/50000)⟩⟩]
def state61 : List Endpoint := [⟨areaIndex (3,5,9),true,(5963/50000)⟩,
    ⟨areaIndex (1,4,9),true,(69789/500000)⟩,
    ⟨areaIndex (3,4,5),true,(78481/500000)⟩,
    ⟨areaIndex (2,4,5),true,(33793/200000)⟩,
    ⟨areaIndex (2,5,7),true,(344/3125)⟩,
    ⟨areaIndex (7,8,9),true,(48739/500000)⟩,
    ⟨areaIndex (0,5,6),true,(115339/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(37681/200000)⟩] ++ state60
theorem checked61 : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step := [.regular ⟨.polynomial 81,[29,
    510,
    543,
    22,
    513],⟨areaIndex (1,3,8),true,(939/8000)⟩⟩,
    .regular ⟨.polynomial 66,[544,
    19,
    27,
    511,
    514],⟨areaIndex (1,7,8),true,(29611/250000)⟩⟩,
    .regular ⟨.polynomial 67,[541,
    21,
    538,
    23,
    495],⟨areaIndex (1,6,8),true,(48953/250000)⟩⟩,
    .regular ⟨.polynomial 67,[542,
    22,
    539,
    24,
    59],⟨areaIndex (4,5,6),true,(146469/1000000)⟩⟩,
    .regular ⟨.polynomial 73,[32,
    22,
    30,
    512,
    537],⟨areaIndex (4,5,7),true,(1557/10000)⟩⟩,
    .regular ⟨.polynomial 68,[539,
    502,
    2,
    503,
    451],⟨areaIndex (1,8,9),true,(33259/250000)⟩⟩,
    .regular ⟨.polynomial 27,[74,
    509,
    31,
    520,
    521],⟨areaIndex (2,4,9),true,(5663/50000)⟩⟩,
    .regular ⟨.polynomial 28,[73,
    517,
    534,
    29,
    532],⟨areaIndex (3,5,7),true,(16107/125000)⟩⟩]
def state62 : List Endpoint := [⟨areaIndex (3,5,7),true,(16107/125000)⟩,
    ⟨areaIndex (2,4,9),true,(5663/50000)⟩,
    ⟨areaIndex (1,8,9),true,(33259/250000)⟩,
    ⟨areaIndex (4,5,7),true,(1557/10000)⟩,
    ⟨areaIndex (4,5,6),true,(146469/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(48953/250000)⟩,
    ⟨areaIndex (1,7,8),true,(29611/250000)⟩,
    ⟨areaIndex (1,3,8),true,(939/8000)⟩] ++ state61
theorem checked62 : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step := [.regular ⟨.polynomial 79,[530,
    69,
    61,
    27,
    63],⟨areaIndex (5,6,7),true,(23723/250000)⟩⟩,
    .support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [48,
    574] ⟨areaIndex (0,2,3),true,(41273/250000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [37,
    525] ⟨areaIndex (1,3,4),true,(220633/1000000)⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [8,
    506] ⟨areaIndex (1,3,6),true,(3393/31250)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [37,
    527] ⟨areaIndex (2,3,4),true,(92849/500000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [32,
    525] ⟨areaIndex (3,5,6),true,(85009/500000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [38,
    526] ⟨areaIndex (2,3,5),true,(182481/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[602,
    554,
    26,
    601,
    55,
    32,
    40],⟨areaIndex (2,6,8),true,(218803/1000000)⟩⟩]
def state63 : List Endpoint := [⟨areaIndex (2,6,8),true,(218803/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(182481/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(85009/500000)⟩,
    ⟨areaIndex (2,3,4),true,(92849/500000)⟩,
    ⟨areaIndex (1,3,6),true,(3393/31250)⟩,
    ⟨areaIndex (1,3,4),true,(220633/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(41273/250000)⟩,
    ⟨areaIndex (5,6,7),true,(23723/250000)⟩] ++ state62
theorem checked63 : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[603,
    555,
    27,
    602,
    55,
    61,
    9],⟨areaIndex (2,6,9),true,(174677/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[604,
    556,
    28,
    603,
    53,
    16,
    40],⟨areaIndex (3,6,8),true,(215909/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[605,
    557,
    29,
    604,
    53,
    62,
    532],⟨areaIndex (3,6,9),true,(164437/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[606,
    558,
    30,
    605,
    50,
    17,
    39],⟨areaIndex (6,7,8),true,(678/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[607,
    559,
    31,
    606,
    50,
    62,
    29],⟨areaIndex (6,7,9),true,(163197/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[601,
    543,
    27,
    600,
    59,
    8,
    23],⟨areaIndex (3,4,6),true,(38899/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[602,
    544,
    28,
    601,
    56,
    38,
    17],⟨areaIndex (4,6,7),true,(6767/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[594,
    9,
    29,
    593,
    608,
    566,
    49],⟨areaIndex (1,6,7),true,(115671/1000000)⟩⟩]
def state64 : List Endpoint := [⟨areaIndex (1,6,7),true,(115671/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(6767/50000)⟩,
    ⟨areaIndex (3,4,6),true,(38899/200000)⟩,
    ⟨areaIndex (6,7,9),true,(163197/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(678/3125)⟩,
    ⟨areaIndex (3,6,9),true,(164437/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(215909/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(174677/1000000)⟩] ++ state63
theorem checked64 : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step := [.regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[591,
    6,
    579,
    594,
    608,
    23],⟨areaIndex (1,6,8),false,(220207/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,2,8,true⟩,[592,
    7,
    580,
    595,
    600,
    39],⟨areaIndex (2,6,8),false,(307499/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[587,
    529,
    577,
    33,
    41,
    36,
    536],⟨areaIndex (3,7,9),true,(26313/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[560,
    46,
    24,
    563,
    573,
    31,
    40],⟨areaIndex (2,6,7),true,(3881/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[543,
    531,
    36,
    542,
    65,
    592,
    60],⟨areaIndex (0,5,9),true,(233157/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[544,
    532,
    37,
    543,
    58,
    57,
    563],⟨areaIndex (1,5,9),true,(42399/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[545,
    533,
    38,
    544,
    17,
    55],⟨areaIndex (2,4,9),true,(56639/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[546,
    534,
    39,
    545,
    16,
    34,
    55],⟨areaIndex (2,5,9),true,(5763/25000)⟩⟩]
def state65 : List Endpoint := [⟨areaIndex (2,5,9),true,(5763/25000)⟩,
    ⟨areaIndex (2,4,9),true,(56639/500000)⟩,
    ⟨areaIndex (1,5,9),true,(42399/100000)⟩,
    ⟨areaIndex (0,5,9),true,(233157/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(3881/40000)⟩,
    ⟨areaIndex (3,7,9),true,(26313/250000)⟩,
    ⟨areaIndex (2,6,8),false,(307499/500000)⟩,
    ⟨areaIndex (1,6,8),false,(220207/500000)⟩] ++ state64
theorem checked65 : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[547,
    535,
    40,
    546,
    10,
    53],⟨areaIndex (4,6,9),true,(4539/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[548,
    536,
    41,
    547,
    19,
    29,
    52],⟨areaIndex (5,6,9),true,(26107/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[549,
    537,
    42,
    548,
    26,
    29,
    52],⟨areaIndex (5,7,9),true,(24213/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[481,
    532,
    533,
    1,
    303,
    330,
    52],⟨areaIndex (1,2,9),true,(70413/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[482,
    533,
    534,
    2,
    65,
    24,
    35],⟨areaIndex (1,3,9),true,(75411/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[483,
    534,
    535,
    3,
    65,
    576,
    574],⟨areaIndex (1,4,9),false,(22371/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[484,
    535,
    536,
    4,
    64,
    14,
    36],⟨areaIndex (1,7,9),true,(144667/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[485,
    536,
    537,
    5,
    25,
    551],⟨areaIndex (3,5,9),false,(382299/1000000)⟩⟩]
def state66 : List Endpoint := [⟨areaIndex (3,5,9),false,(382299/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(144667/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(22371/50000)⟩,
    ⟨areaIndex (1,3,9),true,(75411/500000)⟩,
    ⟨areaIndex (1,2,9),true,(70413/500000)⟩,
    ⟨areaIndex (5,7,9),true,(24213/125000)⟩,
    ⟨areaIndex (5,6,9),true,(26107/125000)⟩,
    ⟨areaIndex (4,6,9),true,(4539/40000)⟩] ++ state65
theorem checked66 : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step := [.regular ⟨.polynomial 38,[619,
    595,
    24],⟨areaIndex (0,2,8),true,(404803/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[620,
    595,
    24],⟨areaIndex (0,2,9),true,(360677/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[53,
    612,
    20],⟨areaIndex (0,3,4),true,(399507/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[49,
    613,
    29],⟨areaIndex (0,3,5),true,(378357/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[614,
    599,
    26],⟨areaIndex (0,3,8),true,(401909/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[615,
    599,
    26],⟨areaIndex (0,3,9),true,(350437/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[57,
    602,
    23],⟨areaIndex (0,4,7),true,(5318/15625)⟩⟩,
    .regular ⟨.polynomial 45,[598,
    54,
    550],⟨areaIndex (0,4,8),true,(74881/200000)⟩⟩]
def state67 : List Endpoint := [⟨areaIndex (0,4,8),true,(74881/200000)⟩,
    ⟨areaIndex (0,4,7),true,(5318/15625)⟩,
    ⟨areaIndex (0,3,9),true,(350437/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(401909/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(378357/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(399507/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(360677/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(404803/1000000)⟩] ++ state66
theorem checked67 : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step := [.regular ⟨.polynomial 47,[599,
    19,
    546],⟨areaIndex (0,5,8),true,(419157/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[605,
    604,
    29],⟨areaIndex (0,7,8),true,(5037/12500)⟩⟩,
    .regular ⟨.polynomial 49,[606,
    604,
    29],⟨areaIndex (0,7,9),true,(349197/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[587,
    39,
    37],⟨areaIndex (1,3,5),true,(185797/500000)⟩⟩,
    .regular ⟨.polynomial 52,[588,
    591,
    48],⟨areaIndex (1,4,5),true,(332469/1000000)⟩⟩,
    .regular ⟨.polynomial 53,[47,
    54,
    556],⟨areaIndex (1,4,8),true,(182807/500000)⟩⟩,
    .regular ⟨.polynomial 54,[590,
    30,
    45],⟨areaIndex (1,5,7),true,(303563/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[67,
    24,
    558],⟨areaIndex (2,4,8),true,(76833/250000)⟩⟩]
def state68 : List Endpoint := [⟨areaIndex (2,4,8),true,(76833/250000)⟩,
    ⟨areaIndex (1,5,7),true,(303563/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(182807/500000)⟩,
    ⟨areaIndex (1,4,5),true,(332469/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(185797/500000)⟩,
    ⟨areaIndex (0,7,9),true,(349197/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(5037/12500)⟩,
    ⟨areaIndex (0,5,8),true,(419157/1000000)⟩] ++ state67
theorem checked68 : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step := [.regular ⟨.polynomial 56,[68,
    24,
    554],⟨areaIndex (2,5,8),true,(212287/500000)⟩⟩,
    .regular ⟨.polynomial 57,[65,
    571,
    560],⟨areaIndex (3,4,8),true,(283187/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[66,
    58,
    556],⟨areaIndex (3,5,8),true,(309447/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[562,
    26,
    556],⟨areaIndex (4,6,8),true,(11979/40000)⟩⟩,
    .regular ⟨.polynomial 60,[563,
    69,
    65],⟨areaIndex (4,7,8),true,(284663/1000000)⟩⟩,
    .regular ⟨.polynomial 61,[559,
    27,
    558],⟨areaIndex (5,6,8),true,(49357/125000)⟩⟩,
    .regular ⟨.polynomial 62,[560,
    27,
    67],⟨areaIndex (5,7,8),true,(192091/500000)⟩⟩,
    .regular ⟨.polynomial 8,[651,
    76,
    22,
    609,
    640],⟨areaIndex (1,2,8),true,(22393/200000)⟩⟩]
def state69 : List Endpoint := [⟨areaIndex (1,2,8),true,(22393/200000)⟩,
    ⟨areaIndex (5,7,8),true,(192091/500000)⟩,
    ⟨areaIndex (5,6,8),true,(49357/125000)⟩,
    ⟨areaIndex (4,7,8),true,(284663/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(11979/40000)⟩,
    ⟨areaIndex (3,5,8),true,(309447/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(283187/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(212287/500000)⟩] ++ state68
theorem checked69 : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step := [.regular ⟨.polynomial 78,[642,
    74,
    17,
    591,
    633],⟨areaIndex (2,4,7),true,(93849/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[55,
    575,
    20,
    592,
    590],⟨areaIndex (0,3,7),true,(74481/500000)⟩⟩,
    .regular ⟨.polynomial 12,[56,
    576,
    21,
    593,
    635],⟨areaIndex (2,3,8),true,(14341/125000)⟩⟩,
    .regular ⟨.polynomial 13,[645,
    577,
    17,
    594,
    636],⟨areaIndex (2,7,8),true,(100353/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[27,
    571,
    619,
    12,
    629],⟨areaIndex (2,8,9),true,(101081/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[26,
    624,
    639,
    21,
    636],⟨areaIndex (0,4,6),true,(112151/1000000)⟩⟩,
    .regular ⟨.polynomial 80,[27,
    580,
    4,
    12,
    637],⟨areaIndex (3,4,7),true,(123627/1000000)⟩⟩,
    .regular ⟨.polynomial 76,[78,
    44,
    20,
    585,
    636],⟨areaIndex (4,7,9),true,(94309/1000000)⟩⟩]
def state70 : List Endpoint := [⟨areaIndex (4,7,9),true,(94309/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(123627/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(112151/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(101081/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(100353/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(14341/125000)⟩,
    ⟨areaIndex (0,3,7),true,(74481/500000)⟩,
    ⟨areaIndex (2,4,7),true,(93849/1000000)⟩] ++ state69
theorem checked70 : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step := [.regular ⟨.polynomial 17,[27,
    575,
    623,
    14,
    633],⟨areaIndex (3,8,9),true,(97243/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[27,
    576,
    624,
    587,
    564],⟨areaIndex (0,4,9),true,(23571/125000)⟩⟩,
    .regular ⟨.polynomial 63,[30,
    629,
    644,
    25,
    641],⟨areaIndex (0,5,6),true,(28893/250000)⟩⟩,
    .regular ⟨.polynomial 19,[25,
    578,
    626,
    14,
    636],⟨areaIndex (7,8,9),true,(48801/500000)⟩⟩,
    .regular ⟨.polynomial 77,[344,
    603,
    622,
    61,
    625],⟨areaIndex (2,5,7),true,(55147/500000)⟩⟩,
    .regular ⟨.polynomial 72,[345,
    585,
    24,
    20,
    610],⟨areaIndex (2,4,5),true,(5297/31250)⟩⟩,
    .regular ⟨.polynomial 22,[67,
    586,
    25,
    20,
    615],⟨areaIndex (3,4,5),true,(19649/125000)⟩⟩,
    .regular ⟨.polynomial 64,[42,
    586,
    49,
    593,
    39],⟨areaIndex (1,4,9),true,(139831/1000000)⟩⟩]
def state71 : List Endpoint := [⟨areaIndex (1,4,9),true,(139831/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(19649/125000)⟩,
    ⟨areaIndex (2,4,5),true,(5297/31250)⟩,
    ⟨areaIndex (2,5,7),true,(55147/500000)⟩,
    ⟨areaIndex (7,8,9),true,(48801/500000)⟩,
    ⟨areaIndex (0,5,6),true,(28893/250000)⟩,
    ⟨areaIndex (0,4,9),true,(23571/125000)⟩,
    ⟨areaIndex (3,8,9),true,(97243/1000000)⟩] ++ state70
theorem checked71 : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step := [.regular ⟨.polynomial 64,[43,
    587,
    50,
    594,
    42],⟨areaIndex (3,5,9),true,(119479/1000000)⟩⟩,
    .regular ⟨.polynomial 81,[29,
    591,
    624,
    22,
    594],⟨areaIndex (1,3,8),true,(23513/200000)⟩⟩,
    .regular ⟨.polynomial 66,[625,
    19,
    27,
    592,
    595],⟨areaIndex (1,7,8),true,(59361/500000)⟩⟩,
    .regular ⟨.polynomial 67,[622,
    21,
    619,
    23,
    576],⟨areaIndex (1,6,8),true,(48997/250000)⟩⟩,
    .regular ⟨.polynomial 67,[623,
    22,
    620,
    24,
    59],⟨areaIndex (4,5,6),true,(73309/500000)⟩⟩,
    .regular ⟨.polynomial 73,[32,
    22,
    30,
    593,
    618],⟨areaIndex (4,5,7),true,(39061/250000)⟩⟩,
    .regular ⟨.polynomial 68,[620,
    583,
    2,
    584,
    532],⟨areaIndex (1,8,9),true,(66531/500000)⟩⟩,
    .regular ⟨.polynomial 27,[74,
    590,
    31,
    601,
    602],⟨areaIndex (2,4,9),true,(56649/500000)⟩⟩]
def state72 : List Endpoint := [⟨areaIndex (2,4,9),true,(56649/500000)⟩,
    ⟨areaIndex (1,8,9),true,(66531/500000)⟩,
    ⟨areaIndex (4,5,7),true,(39061/250000)⟩,
    ⟨areaIndex (4,5,6),true,(73309/500000)⟩,
    ⟨areaIndex (1,6,8),true,(48997/250000)⟩,
    ⟨areaIndex (1,7,8),true,(59361/500000)⟩,
    ⟨areaIndex (1,3,8),true,(23513/200000)⟩,
    ⟨areaIndex (3,5,9),true,(119479/1000000)⟩] ++ state71
theorem checked72 : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step := [.regular ⟨.polynomial 28,[73,
    598,
    615,
    29,
    613],⟨areaIndex (3,5,7),true,(64619/500000)⟩⟩,
    .regular ⟨.polynomial 79,[611,
    69,
    61,
    27,
    63],⟨areaIndex (5,6,7),true,(95103/1000000)⟩⟩,
    .support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [48,
    655] ⟨areaIndex (0,2,3),true,(165137/1000000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [37,
    606] ⟨areaIndex (1,3,4),true,(220977/1000000)⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [8,
    587] ⟨areaIndex (1,3,6),true,(108673/1000000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [37,
    608] ⟨areaIndex (2,3,4),true,(185751/1000000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [32,
    606] ⟨areaIndex (3,5,6),true,(170213/1000000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [38,
    607] ⟨areaIndex (2,3,5),true,(183023/1000000)⟩]
def state73 : List Endpoint := [⟨areaIndex (2,3,5),true,(183023/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(170213/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(185751/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(108673/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(220977/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(165137/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(95103/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(64619/500000)⟩] ++ state72
theorem checked73 : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[683,
    635,
    26,
    682,
    55,
    32,
    40],⟨areaIndex (2,6,8),true,(218877/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[684,
    636,
    27,
    683,
    55,
    61,
    9],⟨areaIndex (2,6,9),true,(174741/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[685,
    637,
    28,
    684,
    53,
    16,
    40],⟨areaIndex (3,6,8),true,(216103/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[686,
    638,
    29,
    685,
    53,
    62,
    613],⟨areaIndex (3,6,9),true,(82323/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[687,
    639,
    30,
    686,
    50,
    17,
    39],⟨areaIndex (6,7,8),true,(217307/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[688,
    640,
    31,
    687,
    50,
    62,
    29],⟨areaIndex (6,7,9),true,(81713/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[682,
    624,
    27,
    681,
    59,
    8,
    23],⟨areaIndex (3,4,6),true,(194767/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[683,
    625,
    28,
    682,
    56,
    38,
    17],⟨areaIndex (4,6,7),true,(13563/100000)⟩⟩]
def state74 : List Endpoint := [⟨areaIndex (4,6,7),true,(13563/100000)⟩,
    ⟨areaIndex (3,4,6),true,(194767/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(81713/500000)⟩,
    ⟨areaIndex (6,7,8),true,(217307/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(82323/500000)⟩,
    ⟨areaIndex (3,6,8),true,(216103/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(174741/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(218877/1000000)⟩] ++ state73
theorem checked74 : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step := [.regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[675,
    9,
    29,
    674,
    689,
    647,
    49],⟨areaIndex (1,6,7),true,(115717/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[672,
    6,
    660,
    675,
    689,
    23],⟨areaIndex (1,6,8),false,(440387/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,2,8,true⟩,[673,
    7,
    661,
    676,
    681,
    39],⟨areaIndex (2,6,8),false,(307493/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[668,
    610,
    658,
    33,
    41,
    36,
    617],⟨areaIndex (3,7,9),true,(10529/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[641,
    46,
    24,
    644,
    654,
    31,
    40],⟨areaIndex (2,6,7),true,(2427/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[624,
    612,
    36,
    623,
    65,
    673,
    60],⟨areaIndex (0,5,9),true,(116763/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[625,
    613,
    37,
    624,
    58,
    57,
    644],⟨areaIndex (1,5,9),true,(16971/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[626,
    614,
    38,
    625,
    17,
    55],⟨areaIndex (2,4,9),true,(11331/100000)⟩⟩]
def state75 : List Endpoint := [⟨areaIndex (2,4,9),true,(11331/100000)⟩,
    ⟨areaIndex (1,5,9),true,(16971/40000)⟩,
    ⟨areaIndex (0,5,9),true,(116763/500000)⟩,
    ⟨areaIndex (2,6,7),true,(2427/25000)⟩,
    ⟨areaIndex (3,7,9),true,(10529/100000)⟩,
    ⟨areaIndex (2,6,8),false,(307493/500000)⟩,
    ⟨areaIndex (1,6,8),false,(440387/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(115717/1000000)⟩] ++ state74
theorem checked75 : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[627,
    615,
    39,
    626,
    16,
    34,
    55],⟨areaIndex (2,5,9),true,(9249/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[628,
    616,
    40,
    627,
    10,
    53],⟨areaIndex (4,6,9),true,(113577/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[629,
    617,
    41,
    628,
    19,
    29,
    52],⟨areaIndex (5,6,9),true,(41817/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[630,
    618,
    42,
    629,
    26,
    29,
    52],⟨areaIndex (5,7,9),true,(194313/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[562,
    613,
    614,
    1,
    384,
    411,
    52],⟨areaIndex (1,2,9),true,(70433/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[563,
    614,
    615,
    2,
    65,
    24,
    35],⟨areaIndex (1,3,9),true,(75513/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[564,
    615,
    616,
    3,
    65,
    657,
    655],⟨areaIndex (1,4,9),false,(223689/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[565,
    616,
    617,
    4,
    64,
    14,
    36],⟨areaIndex (1,7,9),true,(144849/1000000)⟩⟩]
def state76 : List Endpoint := [⟨areaIndex (1,7,9),true,(144849/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(223689/500000)⟩,
    ⟨areaIndex (1,3,9),true,(75513/500000)⟩,
    ⟨areaIndex (1,2,9),true,(70433/500000)⟩,
    ⟨areaIndex (5,7,9),true,(194313/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(41817/200000)⟩,
    ⟨areaIndex (4,6,9),true,(113577/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(9249/40000)⟩] ++ state75
theorem checked76 : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[566,
    617,
    618,
    5,
    25,
    632],⟨areaIndex (3,5,9),false,(382269/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[700,
    676,
    24],⟨areaIndex (0,2,8),true,(404877/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[701,
    676,
    24],⟨areaIndex (0,2,9),true,(360741/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[53,
    693,
    20],⟨areaIndex (0,3,4),true,(199959/500000)⟩⟩,
    .regular ⟨.polynomial 41,[49,
    694,
    29],⟨areaIndex (0,3,5),true,(75757/200000)⟩⟩,
    .regular ⟨.polynomial 42,[695,
    680,
    26],⟨areaIndex (0,3,8),true,(402103/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[696,
    680,
    26],⟨areaIndex (0,3,9),true,(175323/500000)⟩⟩,
    .regular ⟨.polynomial 44,[57,
    683,
    23],⟨areaIndex (0,4,7),true,(340781/1000000)⟩⟩]
def state77 : List Endpoint := [⟨areaIndex (0,4,7),true,(340781/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(175323/500000)⟩,
    ⟨areaIndex (0,3,8),true,(402103/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(75757/200000)⟩,
    ⟨areaIndex (0,3,4),true,(199959/500000)⟩,
    ⟨areaIndex (0,2,9),true,(360741/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(404877/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(382269/1000000)⟩] ++ state76
theorem checked77 : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step := [.regular ⟨.polynomial 45,[679,
    54,
    631],⟨areaIndex (0,4,8),true,(46821/125000)⟩⟩,
    .regular ⟨.polynomial 47,[680,
    19,
    627],⟨areaIndex (0,5,8),true,(209763/500000)⟩⟩,
    .regular ⟨.polynomial 48,[686,
    685,
    29],⟨areaIndex (0,7,8),true,(403307/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[687,
    685,
    29],⟨areaIndex (0,7,9),true,(174713/500000)⟩⟩,
    .regular ⟨.polynomial 51,[668,
    39,
    37],⟨areaIndex (1,3,5),true,(185943/500000)⟩⟩,
    .regular ⟨.polynomial 52,[669,
    672,
    48],⟨areaIndex (1,4,5),true,(166309/500000)⟩⟩,
    .regular ⟨.polynomial 53,[47,
    54,
    637],⟨areaIndex (1,4,8),true,(365893/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[671,
    30,
    45],⟨areaIndex (1,5,7),true,(15191/50000)⟩⟩]
def state78 : List Endpoint := [⟨areaIndex (1,5,7),true,(15191/50000)⟩,
    ⟨areaIndex (1,4,8),true,(365893/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(166309/500000)⟩,
    ⟨areaIndex (1,3,5),true,(185943/500000)⟩,
    ⟨areaIndex (0,7,9),true,(174713/500000)⟩,
    ⟨areaIndex (0,7,8),true,(403307/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(209763/500000)⟩,
    ⟨areaIndex (0,4,8),true,(46821/125000)⟩] ++ state77
theorem checked78 : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step := [.regular ⟨.polynomial 55,[67,
    24,
    639],⟨areaIndex (2,4,8),true,(307391/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[68,
    24,
    635],⟨areaIndex (2,5,8),true,(212653/500000)⟩⟩,
    .regular ⟨.polynomial 57,[65,
    652,
    641],⟨areaIndex (3,4,8),true,(283243/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[66,
    58,
    637],⟨areaIndex (3,5,8),true,(154861/500000)⟩⟩,
    .regular ⟨.polynomial 59,[643,
    26,
    637],⟨areaIndex (4,6,8),true,(299577/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[644,
    69,
    65],⟨areaIndex (4,7,8),true,(284911/1000000)⟩⟩,
    .regular ⟨.polynomial 61,[640,
    27,
    639],⟨areaIndex (5,6,8),true,(79017/200000)⟩⟩,
    .regular ⟨.polynomial 62,[641,
    27,
    67],⟨areaIndex (5,7,8),true,(76983/200000)⟩⟩]
def state79 : List Endpoint := [⟨areaIndex (5,7,8),true,(76983/200000)⟩,
    ⟨areaIndex (5,6,8),true,(79017/200000)⟩,
    ⟨areaIndex (4,7,8),true,(284911/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(299577/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(154861/500000)⟩,
    ⟨areaIndex (3,4,8),true,(283243/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(212653/500000)⟩,
    ⟨areaIndex (2,4,8),true,(307391/1000000)⟩] ++ state78
theorem checked79 : replayFast facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step := [.regular ⟨.polynomial 8,[732,
    76,
    22,
    690,
    721],⟨areaIndex (1,2,8),true,(22401/200000)⟩⟩,
    .regular ⟨.polynomial 78,[723,
    74,
    17,
    672,
    714],⟨areaIndex (2,4,7),true,(93969/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[55,
    656,
    20,
    673,
    671],⟨areaIndex (0,3,7),true,(4657/31250)⟩⟩,
    .regular ⟨.polynomial 12,[56,
    657,
    21,
    674,
    716],⟨areaIndex (2,3,8),true,(14347/125000)⟩⟩,
    .regular ⟨.polynomial 13,[726,
    658,
    17,
    675,
    717],⟨areaIndex (2,7,8),true,(12553/125000)⟩⟩,
    .regular ⟨.polynomial 14,[27,
    652,
    700,
    12,
    710],⟨areaIndex (2,8,9),true,(1011/10000)⟩⟩,
    .regular ⟨.polynomial 16,[26,
    705,
    720,
    21,
    717],⟨areaIndex (0,4,6),true,(56117/500000)⟩⟩,
    .regular ⟨.polynomial 80,[27,
    661,
    4,
    12,
    718],⟨areaIndex (3,4,7),true,(123727/1000000)⟩⟩]
def state80 : List Endpoint := [⟨areaIndex (3,4,7),true,(123727/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(56117/500000)⟩,
    ⟨areaIndex (2,8,9),true,(1011/10000)⟩,
    ⟨areaIndex (2,7,8),true,(12553/125000)⟩,
    ⟨areaIndex (2,3,8),true,(14347/125000)⟩,
    ⟨areaIndex (0,3,7),true,(4657/31250)⟩,
    ⟨areaIndex (2,4,7),true,(93969/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(22401/200000)⟩] ++ state79
theorem checked80 : replayFast facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step := [.regular ⟨.polynomial 76,[78,
    44,
    20,
    666,
    717],⟨areaIndex (4,7,9),true,(94391/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[27,
    656,
    704,
    14,
    714],⟨areaIndex (3,8,9),true,(97279/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[27,
    657,
    705,
    668,
    645],⟨areaIndex (0,4,9),true,(11791/62500)⟩⟩,
    .regular ⟨.polynomial 63,[30,
    710,
    725,
    25,
    722],⟨areaIndex (0,5,6),true,(115687/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[25,
    659,
    707,
    14,
    717],⟨areaIndex (7,8,9),true,(97687/1000000)⟩⟩,
    .regular ⟨.polynomial 77,[425,
    684,
    703,
    61,
    706],⟨areaIndex (2,5,7),true,(110417/1000000)⟩⟩,
    .regular ⟨.polynomial 72,[426,
    666,
    24,
    20,
    691],⟨areaIndex (2,4,5),true,(42453/250000)⟩⟩,
    .regular ⟨.polynomial 22,[67,
    667,
    25,
    20,
    696],⟨areaIndex (3,4,5),true,(157319/1000000)⟩⟩]
def state81 : List Endpoint := [⟨areaIndex (3,4,5),true,(157319/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(42453/250000)⟩,
    ⟨areaIndex (2,5,7),true,(110417/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(97687/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(115687/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(11791/62500)⟩,
    ⟨areaIndex (3,8,9),true,(97279/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(94391/1000000)⟩] ++ state80
theorem checked81 : replayFast facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step := [.regular ⟨.polynomial 64,[42,
    667,
    49,
    674,
    39],⟨areaIndex (1,4,9),true,(139961/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[43,
    668,
    50,
    675,
    42],⟨areaIndex (3,5,9),true,(14949/125000)⟩⟩,
    .regular ⟨.polynomial 81,[29,
    672,
    705,
    22,
    675],⟨areaIndex (1,3,8),true,(117663/1000000)⟩⟩,
    .regular ⟨.polynomial 66,[706,
    19,
    27,
    673,
    676],⟨areaIndex (1,7,8),true,(118893/1000000)⟩⟩,
    .regular ⟨.polynomial 67,[703,
    21,
    700,
    23,
    657],⟨areaIndex (1,6,8),true,(196081/1000000)⟩⟩,
    .regular ⟨.polynomial 67,[704,
    22,
    701,
    24,
    59],⟨areaIndex (4,5,6),true,(146697/1000000)⟩⟩,
    .regular ⟨.polynomial 73,[32,
    22,
    30,
    674,
    699],⟨areaIndex (4,5,7),true,(156569/1000000)⟩⟩,
    .regular ⟨.polynomial 68,[701,
    664,
    2,
    665,
    613],⟨areaIndex (1,8,9),true,(33269/250000)⟩⟩]
def state82 : List Endpoint := [⟨areaIndex (1,8,9),true,(33269/250000)⟩,
    ⟨areaIndex (4,5,7),true,(156569/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(146697/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(196081/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(118893/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(117663/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(14949/125000)⟩,
    ⟨areaIndex (1,4,9),true,(139961/1000000)⟩] ++ state81
theorem checked82 : replayFast facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step := [.regular ⟨.polynomial 27,[74,
    671,
    31,
    682,
    683],⟨areaIndex (2,4,9),true,(28331/250000)⟩⟩,
    .regular ⟨.polynomial 28,[73,
    679,
    696,
    29,
    694],⟨areaIndex (3,5,7),true,(129453/1000000)⟩⟩,
    .regular ⟨.polynomial 79,[692,
    69,
    61,
    27,
    63],⟨areaIndex (5,6,7),true,(23807/250000)⟩⟩,
    .support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [48,
    736] ⟨areaIndex (0,2,3),true,(82583/500000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [37,
    687] ⟨areaIndex (1,3,4),true,(44229/200000)⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [8,
    668] ⟨areaIndex (1,3,6),true,(4349/40000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [37,
    689] ⟨areaIndex (2,3,4),true,(185787/1000000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [32,
    687] ⟨areaIndex (3,5,6),true,(170311/1000000)⟩]
def state83 : List Endpoint := [⟨areaIndex (3,5,6),true,(170311/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(185787/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(4349/40000)⟩,
    ⟨areaIndex (1,3,4),true,(44229/200000)⟩,
    ⟨areaIndex (0,2,3),true,(82583/500000)⟩,
    ⟨areaIndex (5,6,7),true,(23807/250000)⟩,
    ⟨areaIndex (3,5,7),true,(129453/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(28331/250000)⟩] ++ state82
theorem checked83 : replayFast facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step := [.support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [38,
    688] ⟨areaIndex (2,3,5),true,(183339/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[764,
    716,
    26,
    763,
    55,
    32,
    40],⟨areaIndex (2,6,8),true,(218929/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[765,
    717,
    27,
    764,
    55,
    61,
    9],⟨areaIndex (2,6,9),true,(2731/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[766,
    718,
    28,
    765,
    53,
    16,
    40],⟨areaIndex (3,6,8),true,(216213/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[767,
    719,
    29,
    766,
    53,
    62,
    694],⟨areaIndex (3,6,9),true,(164757/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[768,
    720,
    30,
    767,
    50,
    17,
    39],⟨areaIndex (6,7,8),true,(217533/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[769,
    721,
    31,
    768,
    50,
    62,
    29],⟨areaIndex (6,7,9),true,(20447/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[763,
    705,
    27,
    762,
    59,
    8,
    23],⟨areaIndex (3,4,6),true,(97461/500000)⟩⟩]
def state84 : List Endpoint := [⟨areaIndex (3,4,6),true,(97461/500000)⟩,
    ⟨areaIndex (6,7,9),true,(20447/125000)⟩,
    ⟨areaIndex (6,7,8),true,(217533/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(164757/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(216213/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(2731/15625)⟩,
    ⟨areaIndex (2,6,8),true,(218929/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(183339/1000000)⟩] ++ state83
theorem checked84 : replayFast facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[764,
    706,
    28,
    763,
    56,
    38,
    17],⟨areaIndex (4,6,7),true,(135819/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[756,
    9,
    29,
    755,
    770,
    728,
    49],⟨areaIndex (1,6,7),true,(23149/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[753,
    6,
    741,
    756,
    770,
    23],⟨areaIndex (1,6,8),false,(110093/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,2,8,true⟩,[754,
    7,
    742,
    757,
    762,
    39],⟨areaIndex (2,6,8),false,(614979/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[749,
    691,
    739,
    33,
    41,
    36,
    698],⟨areaIndex (3,7,9),true,(105313/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[722,
    46,
    24,
    725,
    735,
    31,
    40],⟨areaIndex (2,6,7),true,(97113/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[705,
    693,
    36,
    704,
    65,
    754,
    60],⟨areaIndex (0,5,9),true,(233709/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[706,
    694,
    37,
    705,
    58,
    57,
    725],⟨areaIndex (1,5,9),true,(424423/1000000)⟩⟩]
def state85 : List Endpoint := [⟨areaIndex (1,5,9),true,(424423/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(233709/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(97113/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(105313/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(614979/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(110093/250000)⟩,
    ⟨areaIndex (1,6,7),true,(23149/200000)⟩,
    ⟨areaIndex (4,6,7),true,(135819/1000000)⟩] ++ state84
theorem checked85 : replayFast facts clauses state84 steps85 = some state85 := by decide +kernel

def steps86 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[707,
    695,
    38,
    706,
    17,
    55],⟨areaIndex (2,4,9),true,(28333/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[708,
    696,
    39,
    707,
    16,
    34,
    55],⟨areaIndex (2,5,9),true,(231633/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[709,
    697,
    40,
    708,
    10,
    53],⟨areaIndex (4,6,9),true,(28409/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[710,
    698,
    41,
    709,
    19,
    29,
    52],⟨areaIndex (5,6,9),true,(209203/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[711,
    699,
    42,
    710,
    26,
    29,
    52],⟨areaIndex (5,7,9),true,(48669/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[643,
    694,
    695,
    1,
    465,
    492,
    52],⟨areaIndex (1,2,9),true,(70447/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[644,
    695,
    696,
    2,
    65,
    24,
    35],⟨areaIndex (1,3,9),true,(151131/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[645,
    696,
    697,
    3,
    65,
    738,
    736],⟨areaIndex (1,4,9),false,(111839/250000)⟩⟩]
def state86 : List Endpoint := [⟨areaIndex (1,4,9),false,(111839/250000)⟩,
    ⟨areaIndex (1,3,9),true,(151131/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(70447/500000)⟩,
    ⟨areaIndex (5,7,9),true,(48669/250000)⟩,
    ⟨areaIndex (5,6,9),true,(209203/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(28409/250000)⟩,
    ⟨areaIndex (2,5,9),true,(231633/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(28333/250000)⟩] ++ state85
theorem checked86 : replayFast facts clauses state85 steps86 = some state86 := by decide +kernel

def steps87 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[646,
    697,
    698,
    4,
    64,
    14,
    36],⟨areaIndex (1,7,9),true,(453/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[647,
    698,
    699,
    5,
    25,
    713],⟨areaIndex (3,5,9),false,(76451/200000)⟩⟩,
    .regular ⟨.polynomial 38,[781,
    757,
    24],⟨areaIndex (0,2,8),true,(404929/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[782,
    757,
    24],⟨areaIndex (0,2,9),true,(22549/62500)⟩⟩,
    .regular ⟨.polynomial 40,[53,
    774,
    20],⟨areaIndex (0,3,4),true,(100039/250000)⟩⟩,
    .regular ⟨.polynomial 41,[49,
    775,
    29],⟨areaIndex (0,3,5),true,(189499/500000)⟩⟩,
    .regular ⟨.polynomial 42,[776,
    761,
    26],⟨areaIndex (0,3,8),true,(402213/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[777,
    761,
    26],⟨areaIndex (0,3,9),true,(350757/1000000)⟩⟩]
def state87 : List Endpoint := [⟨areaIndex (0,3,9),true,(350757/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(402213/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(189499/500000)⟩,
    ⟨areaIndex (0,3,4),true,(100039/250000)⟩,
    ⟨areaIndex (0,2,9),true,(22549/62500)⟩,
    ⟨areaIndex (0,2,8),true,(404929/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(76451/200000)⟩,
    ⟨areaIndex (1,7,9),true,(453/3125)⟩] ++ state86
theorem checked87 : replayFast facts clauses state86 steps87 = some state87 := by decide +kernel

def steps88 : List Step := [.regular ⟨.polynomial 44,[57,
    764,
    23],⟨areaIndex (0,4,7),true,(341053/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[760,
    54,
    712],⟨areaIndex (0,4,8),true,(5854/15625)⟩⟩,
    .regular ⟨.polynomial 47,[761,
    19,
    708],⟨areaIndex (0,5,8),true,(419709/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[767,
    766,
    29],⟨areaIndex (0,7,8),true,(403533/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[768,
    766,
    29],⟨areaIndex (0,7,9),true,(43697/125000)⟩⟩,
    .regular ⟨.polynomial 51,[749,
    39,
    37],⟨areaIndex (1,3,5),true,(93009/250000)⟩⟩,
    .regular ⟨.polynomial 52,[750,
    753,
    48],⟨areaIndex (1,4,5),true,(332697/1000000)⟩⟩,
    .regular ⟨.polynomial 53,[47,
    54,
    718],⟨areaIndex (1,4,8),true,(366037/1000000)⟩⟩]
def state88 : List Endpoint := [⟨areaIndex (1,4,8),true,(366037/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(332697/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(93009/250000)⟩,
    ⟨areaIndex (0,7,9),true,(43697/125000)⟩,
    ⟨areaIndex (0,7,8),true,(403533/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(419709/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(5854/15625)⟩,
    ⟨areaIndex (0,4,7),true,(341053/1000000)⟩] ++ state87
theorem checked88 : replayFast facts clauses state87 steps88 = some state88 := by decide +kernel

def steps89 : List Step := [.regular ⟨.polynomial 54,[752,
    30,
    45],⟨areaIndex (1,5,7),true,(303973/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[67,
    24,
    720],⟨areaIndex (2,4,8),true,(38429/125000)⟩⟩,
    .regular ⟨.polynomial 56,[68,
    24,
    716],⟨areaIndex (2,5,8),true,(425733/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[65,
    733,
    722],⟨areaIndex (3,4,8),true,(283279/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[66,
    58,
    718],⟨areaIndex (3,5,8),true,(309871/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[724,
    26,
    718],⟨areaIndex (4,6,8),true,(74909/250000)⟩⟩,
    .regular ⟨.polynomial 60,[725,
    69,
    65],⟨areaIndex (4,7,8),true,(142539/500000)⟩⟩,
    .regular ⟨.polynomial 61,[721,
    27,
    720],⟨areaIndex (5,6,8),true,(395203/1000000)⟩⟩]
def state89 : List Endpoint := [⟨areaIndex (5,6,8),true,(395203/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(142539/500000)⟩,
    ⟨areaIndex (4,6,8),true,(74909/250000)⟩,
    ⟨areaIndex (3,5,8),true,(309871/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(283279/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(425733/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(38429/125000)⟩,
    ⟨areaIndex (1,5,7),true,(303973/1000000)⟩] ++ state88
theorem checked89 : replayFast facts clauses state88 steps89 = some state89 := by decide +kernel

def steps90 : List Step := [.regular ⟨.polynomial 62,[722,
    27,
    67],⟨areaIndex (5,7,8),true,(385363/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[813,
    76,
    22,
    771,
    802],⟨areaIndex (1,2,8),true,(3501/31250)⟩⟩,
    .regular ⟨.polynomial 78,[804,
    74,
    17,
    753,
    795],⟨areaIndex (2,4,7),true,(23511/250000)⟩⟩,
    .regular ⟨.polynomial 12,[55,
    737,
    20,
    754,
    752],⟨areaIndex (0,3,7),true,(149061/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[56,
    738,
    21,
    755,
    797],⟨areaIndex (2,3,8),true,(22961/200000)⟩⟩,
    .regular ⟨.polynomial 13,[807,
    739,
    17,
    756,
    798],⟨areaIndex (2,7,8),true,(100469/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[27,
    733,
    781,
    12,
    791],⟨areaIndex (2,8,9),true,(101113/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[26,
    786,
    801,
    21,
    798],⟨areaIndex (0,4,6),true,(56141/500000)⟩⟩]
def state90 : List Endpoint := [⟨areaIndex (0,4,6),true,(56141/500000)⟩,
    ⟨areaIndex (2,8,9),true,(101113/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(100469/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(22961/200000)⟩,
    ⟨areaIndex (0,3,7),true,(149061/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(23511/250000)⟩,
    ⟨areaIndex (1,2,8),true,(3501/31250)⟩,
    ⟨areaIndex (5,7,8),true,(385363/1000000)⟩] ++ state89
theorem checked90 : replayFast facts clauses state89 steps90 = some state90 := by decide +kernel

def steps91 : List Step := [.regular ⟨.polynomial 80,[27,
    742,
    4,
    12,
    799],⟨areaIndex (3,4,7),true,(61893/500000)⟩⟩,
    .regular ⟨.polynomial 76,[78,
    44,
    20,
    747,
    798],⟨areaIndex (4,7,9),true,(94441/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[27,
    737,
    785,
    14,
    795],⟨areaIndex (3,8,9),true,(973/10000)⟩⟩,
    .regular ⟨.polynomial 18,[27,
    738,
    786,
    749,
    726],⟨areaIndex (0,4,9),true,(5897/31250)⟩⟩,
    .regular ⟨.polynomial 63,[30,
    791,
    806,
    25,
    803],⟨areaIndex (0,5,6),true,(3617/31250)⟩⟩,
    .regular ⟨.polynomial 19,[25,
    740,
    788,
    14,
    798],⟨areaIndex (7,8,9),true,(48871/500000)⟩⟩,
    .regular ⟨.polynomial 77,[506,
    765,
    784,
    61,
    787],⟨areaIndex (2,5,7),true,(110489/1000000)⟩⟩,
    .regular ⟨.polynomial 72,[507,
    747,
    24,
    20,
    772],⟨areaIndex (2,4,5),true,(42497/250000)⟩⟩]
def state91 : List Endpoint := [⟨areaIndex (2,4,5),true,(42497/250000)⟩,
    ⟨areaIndex (2,5,7),true,(110489/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(48871/500000)⟩,
    ⟨areaIndex (0,5,6),true,(3617/31250)⟩,
    ⟨areaIndex (0,4,9),true,(5897/31250)⟩,
    ⟨areaIndex (3,8,9),true,(973/10000)⟩,
    ⟨areaIndex (4,7,9),true,(94441/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(61893/500000)⟩] ++ state90
theorem checked91 : replayFast facts clauses state90 steps91 = some state91 := by decide +kernel

def steps92 : List Step := [.regular ⟨.polynomial 22,[67,
    748,
    25,
    20,
    777],⟨areaIndex (3,4,5),true,(39347/250000)⟩⟩,
    .regular ⟨.polynomial 64,[42,
    748,
    49,
    755,
    39],⟨areaIndex (1,4,9),true,(35007/250000)⟩⟩,
    .regular ⟨.polynomial 64,[43,
    749,
    50,
    756,
    42],⟨areaIndex (3,5,9),true,(2393/20000)⟩⟩,
    .regular ⟨.polynomial 81,[29,
    753,
    786,
    22,
    756],⟨areaIndex (1,3,8),true,(23543/200000)⟩⟩,
    .regular ⟨.polynomial 66,[787,
    19,
    27,
    754,
    757],⟨areaIndex (1,7,8),true,(118997/1000000)⟩⟩,
    .regular ⟨.polynomial 67,[784,
    21,
    781,
    23,
    738],⟨areaIndex (1,6,8),true,(196131/1000000)⟩⟩,
    .regular ⟨.polynomial 67,[785,
    22,
    782,
    24,
    59],⟨areaIndex (4,5,6),true,(146739/1000000)⟩⟩,
    .regular ⟨.polynomial 73,[32,
    22,
    30,
    755,
    780],⟨areaIndex (4,5,7),true,(156763/1000000)⟩⟩]
def state92 : List Endpoint := [⟨areaIndex (4,5,7),true,(156763/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(146739/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(196131/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(118997/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(23543/200000)⟩,
    ⟨areaIndex (3,5,9),true,(2393/20000)⟩,
    ⟨areaIndex (1,4,9),true,(35007/250000)⟩,
    ⟨areaIndex (3,4,5),true,(39347/250000)⟩] ++ state91
theorem checked92 : replayFast facts clauses state91 steps92 = some state92 := by decide +kernel

def steps93 : List Step := [.regular ⟨.polynomial 68,[782,
    745,
    2,
    746,
    694],⟨areaIndex (1,8,9),true,(33271/250000)⟩⟩,
    .regular ⟨.polynomial 27,[74,
    752,
    31,
    763,
    764],⟨areaIndex (2,4,9),true,(56671/500000)⟩⟩,
    .regular ⟨.polynomial 28,[73,
    760,
    777,
    29,
    775],⟨areaIndex (3,5,7),true,(5183/40000)⟩⟩,
    .regular ⟨.polynomial 79,[773,
    69,
    61,
    27,
    63],⟨areaIndex (5,6,7),true,(95303/1000000)⟩⟩,
    .support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [48,
    817] ⟨areaIndex (0,2,3),true,(82593/500000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [37,
    768] ⟨areaIndex (1,3,4),true,(13827/62500)⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [8,
    749] ⟨areaIndex (1,3,6),true,(108753/1000000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [37,
    770] ⟨areaIndex (2,3,4),true,(46453/250000)⟩]
def state93 : List Endpoint := [⟨areaIndex (2,3,4),true,(46453/250000)⟩,
    ⟨areaIndex (1,3,6),true,(108753/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(13827/62500)⟩,
    ⟨areaIndex (0,2,3),true,(82593/500000)⟩,
    ⟨areaIndex (5,6,7),true,(95303/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(5183/40000)⟩,
    ⟨areaIndex (2,4,9),true,(56671/500000)⟩,
    ⟨areaIndex (1,8,9),true,(33271/250000)⟩] ++ state92
theorem checked93 : replayFast facts clauses state92 steps93 = some state93 := by decide +kernel

def steps94 : List Step := [.support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [32,
    768] ⟨areaIndex (3,5,6),true,(85181/500000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [38,
    769] ⟨areaIndex (2,3,5),true,(183523/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[845,
    797,
    26,
    844,
    55,
    32,
    40],⟨areaIndex (2,6,8),true,(54741/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[846,
    798,
    27,
    845,
    55,
    61,
    9],⟨areaIndex (2,6,9),true,(87407/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[847,
    799,
    28,
    846,
    53,
    16,
    40],⟨areaIndex (3,6,8),true,(108137/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[848,
    800,
    29,
    847,
    53,
    62,
    775],⟨areaIndex (3,6,9),true,(10301/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[849,
    801,
    30,
    848,
    50,
    17,
    39],⟨areaIndex (6,7,8),true,(108839/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[850,
    802,
    31,
    849,
    50,
    62,
    29],⟨areaIndex (6,7,9),true,(16367/100000)⟩⟩]
def state94 : List Endpoint := [⟨areaIndex (6,7,9),true,(16367/100000)⟩,
    ⟨areaIndex (6,7,8),true,(108839/500000)⟩,
    ⟨areaIndex (3,6,9),true,(10301/62500)⟩,
    ⟨areaIndex (3,6,8),true,(108137/500000)⟩,
    ⟨areaIndex (2,6,9),true,(87407/500000)⟩,
    ⟨areaIndex (2,6,8),true,(54741/250000)⟩,
    ⟨areaIndex (2,3,5),true,(183523/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(85181/500000)⟩] ++ state93
theorem checked94 : replayFast facts clauses state93 steps94 = some state94 := by decide +kernel

def steps95 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[844,
    786,
    27,
    843,
    59,
    8,
    23],⟨areaIndex (3,4,6),true,(195009/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[845,
    787,
    28,
    844,
    56,
    38,
    17],⟨areaIndex (4,6,7),true,(135937/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[837,
    9,
    29,
    836,
    851,
    809,
    49],⟨areaIndex (1,6,7),true,(57881/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[834,
    6,
    822,
    837,
    851,
    23],⟨areaIndex (1,6,8),false,(88073/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,2,8,true⟩,[835,
    7,
    823,
    838,
    843,
    39],⟨areaIndex (2,6,8),false,(24599/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[830,
    772,
    820,
    33,
    41,
    36,
    779],⟨areaIndex (3,7,9),true,(105327/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[803,
    46,
    24,
    806,
    816,
    31,
    40],⟨areaIndex (2,6,7),true,(24283/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[786,
    774,
    36,
    785,
    65,
    835,
    60],⟨areaIndex (0,5,9),true,(1169/5000)⟩⟩]
def state95 : List Endpoint := [⟨areaIndex (0,5,9),true,(1169/5000)⟩,
    ⟨areaIndex (2,6,7),true,(24283/250000)⟩,
    ⟨areaIndex (3,7,9),true,(105327/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(24599/40000)⟩,
    ⟨areaIndex (1,6,8),false,(88073/200000)⟩,
    ⟨areaIndex (1,6,7),true,(57881/500000)⟩,
    ⟨areaIndex (4,6,7),true,(135937/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(195009/1000000)⟩] ++ state94
theorem checked95 : replayFast facts clauses state94 steps95 = some state95 := by decide +kernel

def steps96 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[787,
    775,
    37,
    786,
    58,
    57,
    806],⟨areaIndex (1,5,9),true,(849/2000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[788,
    776,
    38,
    787,
    17,
    55],⟨areaIndex (2,4,9),true,(113347/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[789,
    777,
    39,
    788,
    16,
    34,
    55],⟨areaIndex (2,5,9),true,(57967/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[790,
    778,
    40,
    789,
    10,
    53],⟨areaIndex (4,6,9),true,(113669/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[791,
    779,
    41,
    790,
    19,
    29,
    52],⟨areaIndex (5,6,9),true,(13079/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[792,
    780,
    42,
    791,
    26,
    29,
    52],⟨areaIndex (5,7,9),true,(48723/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[724,
    775,
    776,
    1,
    546,
    573,
    52],⟨areaIndex (1,2,9),true,(140913/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[725,
    776,
    777,
    2,
    65,
    24,
    35],⟨areaIndex (1,3,9),true,(75593/500000)⟩⟩]
def state96 : List Endpoint := [⟨areaIndex (1,3,9),true,(75593/500000)⟩,
    ⟨areaIndex (1,2,9),true,(140913/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(48723/250000)⟩,
    ⟨areaIndex (5,6,9),true,(13079/62500)⟩,
    ⟨areaIndex (4,6,9),true,(113669/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(57967/250000)⟩,
    ⟨areaIndex (2,4,9),true,(113347/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(849/2000)⟩] ++ state95
theorem checked96 : replayFast facts clauses state95 steps96 = some state96 := by decide +kernel

def steps97 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[726,
    777,
    778,
    3,
    65,
    819,
    817],⟨areaIndex (1,4,9),false,(27959/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[727,
    778,
    779,
    4,
    64,
    14,
    36],⟨areaIndex (1,7,9),true,(145027/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[728,
    779,
    780,
    5,
    25,
    794],⟨areaIndex (3,5,9),false,(382247/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[862,
    838,
    24],⟨areaIndex (0,2,8),true,(101241/250000)⟩⟩,
    .regular ⟨.polynomial 39,[863,
    838,
    24],⟨areaIndex (0,2,9),true,(180407/500000)⟩⟩,
    .regular ⟨.polynomial 40,[53,
    855,
    20],⟨areaIndex (0,3,4),true,(400291/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[49,
    856,
    29],⟨areaIndex (0,3,5),true,(189553/500000)⟩⟩,
    .regular ⟨.polynomial 42,[857,
    842,
    26],⟨areaIndex (0,3,8),true,(201137/500000)⟩⟩]
def state97 : List Endpoint := [⟨areaIndex (0,3,8),true,(201137/500000)⟩,
    ⟨areaIndex (0,3,5),true,(189553/500000)⟩,
    ⟨areaIndex (0,3,4),true,(400291/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(180407/500000)⟩,
    ⟨areaIndex (0,2,8),true,(101241/250000)⟩,
    ⟨areaIndex (3,5,9),false,(382247/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(145027/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(27959/62500)⟩] ++ state96
theorem checked97 : replayFast facts clauses state96 steps97 = some state97 := by decide +kernel

def steps98 : List Step := [.regular ⟨.polynomial 43,[858,
    842,
    26],⟨areaIndex (0,3,9),true,(10963/31250)⟩⟩,
    .regular ⟨.polynomial 44,[57,
    845,
    23],⟨areaIndex (0,4,7),true,(341219/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[841,
    54,
    793],⟨areaIndex (0,4,8),true,(23419/62500)⟩⟩,
    .regular ⟨.polynomial 47,[842,
    19,
    789],⟨areaIndex (0,5,8),true,(2099/5000)⟩⟩,
    .regular ⟨.polynomial 48,[848,
    847,
    29],⟨areaIndex (0,7,8),true,(201839/500000)⟩⟩,
    .regular ⟨.polynomial 49,[849,
    847,
    29],⟨areaIndex (0,7,9),true,(34967/100000)⟩⟩,
    .regular ⟨.polynomial 51,[830,
    39,
    37],⟨areaIndex (1,3,5),true,(74423/200000)⟩⟩,
    .regular ⟨.polynomial 52,[831,
    834,
    48],⟨areaIndex (1,4,5),true,(332739/1000000)⟩⟩]
def state98 : List Endpoint := [⟨areaIndex (1,4,5),true,(332739/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(74423/200000)⟩,
    ⟨areaIndex (0,7,9),true,(34967/100000)⟩,
    ⟨areaIndex (0,7,8),true,(201839/500000)⟩,
    ⟨areaIndex (0,5,8),true,(2099/5000)⟩,
    ⟨areaIndex (0,4,8),true,(23419/62500)⟩,
    ⟨areaIndex (0,4,7),true,(341219/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(10963/31250)⟩] ++ state97
theorem checked98 : replayFast facts clauses state97 steps98 = some state98 := by decide +kernel

def steps99 : List Step := [.regular ⟨.polynomial 53,[47,
    54,
    799],⟨areaIndex (1,4,8),true,(11441/31250)⟩⟩,
    .regular ⟨.polynomial 54,[833,
    30,
    45],⟨areaIndex (1,5,7),true,(60813/200000)⟩⟩,
    .regular ⟨.polynomial 55,[67,
    24,
    801],⟨areaIndex (2,4,8),true,(15373/50000)⟩⟩,
    .regular ⟨.polynomial 56,[68,
    24,
    797],⟨areaIndex (2,5,8),true,(425981/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[65,
    814,
    803],⟨areaIndex (3,4,8),true,(2833/10000)⟩⟩,
    .regular ⟨.polynomial 58,[66,
    58,
    799],⟨areaIndex (3,5,8),true,(6199/20000)⟩⟩,
    .regular ⟨.polynomial 59,[805,
    26,
    799],⟨areaIndex (4,6,8),true,(299669/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[806,
    69,
    65],⟨areaIndex (4,7,8),true,(285183/1000000)⟩⟩]
def state99 : List Endpoint := [⟨areaIndex (4,7,8),true,(285183/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(299669/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(6199/20000)⟩,
    ⟨areaIndex (3,4,8),true,(2833/10000)⟩,
    ⟨areaIndex (2,5,8),true,(425981/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(15373/50000)⟩,
    ⟨areaIndex (1,5,7),true,(60813/200000)⟩,
    ⟨areaIndex (1,4,8),true,(11441/31250)⟩] ++ state98
theorem checked99 : replayFast facts clauses state98 steps99 = some state99 := by decide +kernel

def steps100 : List Step := [.regular ⟨.polynomial 61,[802,
    27,
    801],⟨areaIndex (5,6,8),true,(6176/15625)⟩⟩,
    .regular ⟨.polynomial 62,[803,
    27,
    67],⟨areaIndex (5,7,8),true,(192817/500000)⟩⟩,
    .regular ⟨.polynomial 8,[894,
    76,
    22,
    852,
    883],⟨areaIndex (1,2,8),true,(2241/20000)⟩⟩,
    .regular ⟨.polynomial 78,[885,
    74,
    17,
    834,
    876],⟨areaIndex (2,4,7),true,(9409/100000)⟩⟩,
    .regular ⟨.polynomial 12,[55,
    818,
    20,
    835,
    833],⟨areaIndex (0,3,7),true,(74541/500000)⟩⟩,
    .regular ⟨.polynomial 12,[56,
    819,
    21,
    836,
    878],⟨areaIndex (2,3,8),true,(114821/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[888,
    820,
    17,
    837,
    879],⟨areaIndex (2,7,8),true,(100499/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[27,
    814,
    862,
    12,
    872],⟨areaIndex (2,8,9),true,(50561/500000)⟩⟩]
def state100 : List Endpoint := [⟨areaIndex (2,8,9),true,(50561/500000)⟩,
    ⟨areaIndex (2,7,8),true,(100499/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(114821/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(74541/500000)⟩,
    ⟨areaIndex (2,4,7),true,(9409/100000)⟩,
    ⟨areaIndex (1,2,8),true,(2241/20000)⟩,
    ⟨areaIndex (5,7,8),true,(192817/500000)⟩,
    ⟨areaIndex (5,6,8),true,(6176/15625)⟩] ++ state99
theorem checked100 : replayFast facts clauses state99 steps100 = some state100 := by decide +kernel

def steps101 : List Step := [.regular ⟨.polynomial 16,[26,
    867,
    882,
    21,
    879],⟨areaIndex (0,4,6),true,(28077/250000)⟩⟩,
    .regular ⟨.polynomial 80,[27,
    823,
    4,
    12,
    880],⟨areaIndex (3,4,7),true,(6191/50000)⟩⟩,
    .regular ⟨.polynomial 76,[78,
    44,
    20,
    828,
    879],⟨areaIndex (4,7,9),true,(9447/100000)⟩⟩,
    .regular ⟨.polynomial 17,[27,
    818,
    866,
    14,
    876],⟨areaIndex (3,8,9),true,(97311/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[27,
    819,
    867,
    830,
    807],⟨areaIndex (0,4,9),true,(188729/1000000)⟩⟩,
    .regular ⟨.polynomial 63,[30,
    872,
    887,
    25,
    884],⟨areaIndex (0,5,6),true,(115773/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[25,
    821,
    869,
    14,
    879],⟨areaIndex (7,8,9),true,(48889/500000)⟩⟩,
    .regular ⟨.polynomial 77,[587,
    846,
    865,
    61,
    868],⟨areaIndex (2,5,7),true,(110531/1000000)⟩⟩]
def state101 : List Endpoint := [⟨areaIndex (2,5,7),true,(110531/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(48889/500000)⟩,
    ⟨areaIndex (0,5,6),true,(115773/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(188729/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(97311/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(9447/100000)⟩,
    ⟨areaIndex (3,4,7),true,(6191/50000)⟩,
    ⟨areaIndex (0,4,6),true,(28077/250000)⟩] ++ state100
theorem checked101 : replayFast facts clauses state100 steps101 = some state101 := by decide +kernel

def steps102 : List Step := [.regular ⟨.polynomial 72,[588,
    828,
    24,
    20,
    853],⟨areaIndex (2,4,5),true,(21261/125000)⟩⟩,
    .regular ⟨.polynomial 22,[67,
    829,
    25,
    20,
    858],⟨areaIndex (3,4,5),true,(6297/40000)⟩⟩,
    .regular ⟨.polynomial 64,[42,
    829,
    49,
    836,
    39],⟨areaIndex (1,4,9),true,(140063/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[43,
    830,
    50,
    837,
    42],⟨areaIndex (3,5,9),true,(119681/1000000)⟩⟩,
    .regular ⟨.polynomial 81,[29,
    834,
    867,
    22,
    837],⟨areaIndex (1,3,8),true,(58871/500000)⟩⟩,
    .regular ⟨.polynomial 66,[868,
    19,
    27,
    835,
    838],⟨areaIndex (1,7,8),true,(5953/50000)⟩⟩,
    .regular ⟨.polynomial 67,[865,
    21,
    862,
    23,
    819],⟨areaIndex (1,6,8),true,(98079/500000)⟩⟩,
    .regular ⟨.polynomial 67,[866,
    22,
    863,
    24,
    59],⟨areaIndex (4,5,6),true,(146761/1000000)⟩⟩]
def state102 : List Endpoint := [⟨areaIndex (4,5,6),true,(146761/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(98079/500000)⟩,
    ⟨areaIndex (1,7,8),true,(5953/50000)⟩,
    ⟨areaIndex (1,3,8),true,(58871/500000)⟩,
    ⟨areaIndex (3,5,9),true,(119681/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(140063/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(6297/40000)⟩,
    ⟨areaIndex (2,4,5),true,(21261/125000)⟩] ++ state101
theorem checked102 : replayFast facts clauses state101 steps102 = some state102 := by decide +kernel

def steps103 : List Step := [.regular ⟨.polynomial 73,[32,
    22,
    30,
    836,
    861],⟨areaIndex (4,5,7),true,(78439/500000)⟩⟩,
    .regular ⟨.polynomial 68,[863,
    826,
    2,
    827,
    775],⟨areaIndex (1,8,9),true,(4159/31250)⟩⟩,
    .regular ⟨.polynomial 27,[74,
    833,
    31,
    844,
    845],⟨areaIndex (2,4,9),true,(56677/500000)⟩⟩,
    .regular ⟨.polynomial 28,[73,
    841,
    858,
    29,
    856],⟨areaIndex (3,5,7),true,(32411/250000)⟩⟩,
    .regular ⟨.polynomial 79,[854,
    69,
    61,
    27,
    63],⟨areaIndex (5,6,7),true,(23837/250000)⟩⟩,
    .support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [48,
    898] ⟨areaIndex (0,2,3),true,(165199/1000000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [37,
    849] ⟨areaIndex (1,3,4),true,(110639/500000)⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [8,
    830] ⟨areaIndex (1,3,6),true,(3399/31250)⟩]
def state103 : List Endpoint := [⟨areaIndex (1,3,6),true,(3399/31250)⟩,
    ⟨areaIndex (1,3,4),true,(110639/500000)⟩,
    ⟨areaIndex (0,2,3),true,(165199/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(23837/250000)⟩,
    ⟨areaIndex (3,5,7),true,(32411/250000)⟩,
    ⟨areaIndex (2,4,9),true,(56677/500000)⟩,
    ⟨areaIndex (1,8,9),true,(4159/31250)⟩,
    ⟨areaIndex (4,5,7),true,(78439/500000)⟩] ++ state102
theorem checked103 : replayFast facts clauses state102 steps103 = some state103 := by decide +kernel

def steps104 : List Step := [.support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [37,
    851] ⟨areaIndex (2,3,4),true,(185829/1000000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [32,
    849] ⟨areaIndex (3,5,6),true,(42597/250000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [38,
    850] ⟨areaIndex (2,3,5),true,(18363/100000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[926,
    878,
    26,
    925,
    55,
    32,
    40],⟨areaIndex (2,6,8),true,(54747/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[927,
    879,
    27,
    926,
    55,
    61,
    9],⟨areaIndex (2,6,9),true,(174833/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[928,
    880,
    28,
    927,
    53,
    16,
    40],⟨areaIndex (3,6,8),true,(216307/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[929,
    881,
    29,
    928,
    53,
    62,
    856],⟨areaIndex (3,6,9),true,(164847/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[930,
    882,
    30,
    929,
    50,
    17,
    39],⟨areaIndex (6,7,8),true,(27221/125000)⟩⟩]
def state104 : List Endpoint := [⟨areaIndex (6,7,8),true,(27221/125000)⟩,
    ⟨areaIndex (3,6,9),true,(164847/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(216307/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(174833/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(54747/250000)⟩,
    ⟨areaIndex (2,3,5),true,(18363/100000)⟩,
    ⟨areaIndex (3,5,6),true,(42597/250000)⟩,
    ⟨areaIndex (2,3,4),true,(185829/1000000)⟩] ++ state103
theorem checked104 : replayFast facts clauses state103 steps104 = some state104 := by decide +kernel

def steps105 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[931,
    883,
    31,
    930,
    50,
    62,
    29],⟨areaIndex (6,7,9),true,(81863/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[925,
    867,
    27,
    924,
    59,
    8,
    23],⟨areaIndex (3,4,6),true,(195057/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[926,
    868,
    28,
    925,
    56,
    38,
    17],⟨areaIndex (4,6,7),true,(136009/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[918,
    9,
    29,
    917,
    932,
    890,
    49],⟨areaIndex (1,6,7),true,(115771/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[915,
    6,
    903,
    918,
    932,
    23],⟨areaIndex (1,6,8),false,(440361/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,2,8,true⟩,[916,
    7,
    904,
    919,
    924,
    39],⟨areaIndex (2,6,8),false,(614973/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[911,
    853,
    901,
    33,
    41,
    36,
    860],⟨areaIndex (3,7,9),true,(21067/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[884,
    46,
    24,
    887,
    897,
    31,
    40],⟨areaIndex (2,6,7),true,(97143/1000000)⟩⟩]
def state105 : List Endpoint := [⟨areaIndex (2,6,7),true,(97143/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(21067/200000)⟩,
    ⟨areaIndex (2,6,8),false,(614973/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(440361/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(115771/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(136009/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(195057/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(81863/500000)⟩] ++ state104
theorem checked105 : replayFast facts clauses state104 steps105 = some state105 := by decide +kernel

def steps106 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[867,
    855,
    36,
    866,
    65,
    916,
    60],⟨areaIndex (0,5,9),true,(116923/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[868,
    856,
    37,
    867,
    58,
    57,
    887],⟨areaIndex (1,5,9),true,(424541/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[869,
    857,
    38,
    868,
    17,
    55],⟨areaIndex (2,4,9),true,(56679/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[870,
    858,
    39,
    869,
    16,
    34,
    55],⟨areaIndex (2,5,9),true,(58001/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[871,
    859,
    40,
    870,
    10,
    53],⟨areaIndex (4,6,9),true,(14211/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[872,
    860,
    41,
    871,
    19,
    29,
    52],⟨areaIndex (5,6,9),true,(13081/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[873,
    861,
    42,
    872,
    26,
    29,
    52],⟨areaIndex (5,7,9),true,(195019/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[805,
    856,
    857,
    1,
    627,
    654,
    52],⟨areaIndex (1,2,9),true,(70463/500000)⟩⟩]
def state106 : List Endpoint := [⟨areaIndex (1,2,9),true,(70463/500000)⟩,
    ⟨areaIndex (5,7,9),true,(195019/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(13081/62500)⟩,
    ⟨areaIndex (4,6,9),true,(14211/125000)⟩,
    ⟨areaIndex (2,5,9),true,(58001/250000)⟩,
    ⟨areaIndex (2,4,9),true,(56679/500000)⟩,
    ⟨areaIndex (1,5,9),true,(424541/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(116923/500000)⟩] ++ state105
theorem checked106 : replayFast facts clauses state105 steps106 = some state106 := by decide +kernel

def steps107 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[806,
    857,
    858,
    2,
    65,
    24,
    35],⟨areaIndex (1,3,9),true,(30243/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[807,
    858,
    859,
    3,
    65,
    900,
    898],⟨areaIndex (1,4,9),false,(447337/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[808,
    859,
    860,
    4,
    64,
    14,
    36],⟨areaIndex (1,7,9),true,(145067/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[809,
    860,
    861,
    5,
    25,
    875],⟨areaIndex (3,5,9),false,(382243/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[943,
    919,
    24],⟨areaIndex (0,2,8),true,(101247/250000)⟩⟩,
    .regular ⟨.polynomial 39,[944,
    919,
    24],⟨areaIndex (0,2,9),true,(360833/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[53,
    936,
    20],⟨areaIndex (0,3,4),true,(80073/200000)⟩⟩,
    .regular ⟨.polynomial 41,[49,
    937,
    29],⟨areaIndex (0,3,5),true,(379161/1000000)⟩⟩]
def state107 : List Endpoint := [⟨areaIndex (0,3,5),true,(379161/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(80073/200000)⟩,
    ⟨areaIndex (0,2,9),true,(360833/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(101247/250000)⟩,
    ⟨areaIndex (3,5,9),false,(382243/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(145067/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(447337/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(30243/200000)⟩] ++ state106
theorem checked107 : replayFast facts clauses state106 steps107 = some state107 := by decide +kernel

def steps108 : List Step := [.regular ⟨.polynomial 42,[938,
    923,
    26],⟨areaIndex (0,3,8),true,(402307/1000000)⟩⟩,
    .regular ⟨.polynomial 43,[939,
    923,
    26],⟨areaIndex (0,3,9),true,(350847/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[57,
    926,
    23],⟨areaIndex (0,4,7),true,(341317/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[922,
    54,
    874],⟨areaIndex (0,4,8),true,(374729/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[923,
    19,
    870],⟨areaIndex (0,5,8),true,(209923/500000)⟩⟩,
    .regular ⟨.polynomial 48,[929,
    928,
    29],⟨areaIndex (0,7,8),true,(50471/125000)⟩⟩,
    .regular ⟨.polynomial 49,[930,
    928,
    29],⟨areaIndex (0,7,9),true,(174863/500000)⟩⟩,
    .regular ⟨.polynomial 51,[911,
    39,
    37],⟨areaIndex (1,3,5),true,(93039/250000)⟩⟩]
def state108 : List Endpoint := [⟨areaIndex (1,3,5),true,(93039/250000)⟩,
    ⟨areaIndex (0,7,9),true,(174863/500000)⟩,
    ⟨areaIndex (0,7,8),true,(50471/125000)⟩,
    ⟨areaIndex (0,5,8),true,(209923/500000)⟩,
    ⟨areaIndex (0,4,8),true,(374729/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(341317/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(350847/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(402307/1000000)⟩] ++ state107
theorem checked108 : replayFast facts clauses state107 steps108 = some state108 := by decide +kernel

def steps109 : List Step := [.regular ⟨.polynomial 52,[912,
    915,
    48],⟨areaIndex (1,4,5),true,(332761/1000000)⟩⟩,
    .regular ⟨.polynomial 53,[47,
    54,
    880],⟨areaIndex (1,4,8),true,(366151/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[914,
    30,
    45],⟨areaIndex (1,5,7),true,(304119/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[67,
    24,
    882],⟨areaIndex (2,4,8),true,(7687/25000)⟩⟩,
    .regular ⟨.polynomial 56,[68,
    24,
    878],⟨areaIndex (2,5,8),true,(213063/500000)⟩⟩,
    .regular ⟨.polynomial 57,[65,
    895,
    884],⟨areaIndex (3,4,8),true,(283311/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[66,
    58,
    880],⟨areaIndex (3,5,8),true,(38749/125000)⟩⟩,
    .regular ⟨.polynomial 59,[886,
    26,
    880],⟨areaIndex (4,6,8),true,(37461/125000)⟩⟩]
def state109 : List Endpoint := [⟨areaIndex (4,6,8),true,(37461/125000)⟩,
    ⟨areaIndex (3,5,8),true,(38749/125000)⟩,
    ⟨areaIndex (3,4,8),true,(283311/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(213063/500000)⟩,
    ⟨areaIndex (2,4,8),true,(7687/25000)⟩,
    ⟨areaIndex (1,5,7),true,(304119/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(366151/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(332761/1000000)⟩] ++ state108
theorem checked109 : replayFast facts clauses state108 steps109 = some state109 := by decide +kernel

def steps110 : List Step := [.regular ⟨.polynomial 60,[887,
    69,
    65],⟨areaIndex (4,7,8),true,(4457/15625)⟩⟩,
    .regular ⟨.polynomial 61,[883,
    27,
    882],⟨areaIndex (5,6,8),true,(12353/31250)⟩⟩,
    .regular ⟨.polynomial 62,[884,
    27,
    67],⟨areaIndex (5,7,8),true,(385797/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[975,
    76,
    22,
    933,
    964],⟨areaIndex (1,2,8),true,(56031/500000)⟩⟩,
    .regular ⟨.polynomial 78,[966,
    74,
    17,
    915,
    957],⟨areaIndex (2,4,7),true,(94117/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[55,
    899,
    20,
    916,
    914],⟨areaIndex (0,3,7),true,(74547/500000)⟩⟩,
    .regular ⟨.polynomial 12,[56,
    900,
    21,
    917,
    959],⟨areaIndex (2,3,8),true,(11483/100000)⟩⟩,
    .regular ⟨.polynomial 13,[969,
    901,
    17,
    918,
    960],⟨areaIndex (2,7,8),true,(100517/1000000)⟩⟩]
def state110 : List Endpoint := [⟨areaIndex (2,7,8),true,(100517/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(11483/100000)⟩,
    ⟨areaIndex (0,3,7),true,(74547/500000)⟩,
    ⟨areaIndex (2,4,7),true,(94117/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(56031/500000)⟩,
    ⟨areaIndex (5,7,8),true,(385797/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(12353/31250)⟩,
    ⟨areaIndex (4,7,8),true,(4457/15625)⟩] ++ state109
theorem checked110 : replayFast facts clauses state109 steps110 = some state110 := by decide +kernel

def steps111 : List Step := [.regular ⟨.polynomial 14,[27,
    895,
    943,
    12,
    953],⟨areaIndex (2,8,9),true,(101129/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[26,
    948,
    963,
    21,
    960],⟨areaIndex (0,4,6),true,(112323/1000000)⟩⟩,
    .regular ⟨.polynomial 80,[27,
    904,
    4,
    12,
    961],⟨areaIndex (3,4,7),true,(61919/500000)⟩⟩,
    .regular ⟨.polynomial 76,[78,
    44,
    20,
    909,
    960],⟨areaIndex (4,7,9),true,(94487/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[27,
    899,
    947,
    14,
    957],⟨areaIndex (3,8,9),true,(97317/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[27,
    900,
    948,
    911,
    888],⟨areaIndex (0,4,9),true,(94371/500000)⟩⟩,
    .regular ⟨.polynomial 63,[30,
    953,
    968,
    25,
    965],⟨areaIndex (0,5,6),true,(28947/250000)⟩⟩,
    .regular ⟨.polynomial 19,[25,
    902,
    950,
    14,
    960],⟨areaIndex (7,8,9),true,(489/5000)⟩⟩]
def state111 : List Endpoint := [⟨areaIndex (7,8,9),true,(489/5000)⟩,
    ⟨areaIndex (0,5,6),true,(28947/250000)⟩,
    ⟨areaIndex (0,4,9),true,(94371/500000)⟩,
    ⟨areaIndex (3,8,9),true,(97317/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(94487/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(61919/500000)⟩,
    ⟨areaIndex (0,4,6),true,(112323/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(101129/1000000)⟩] ++ state110
theorem checked111 : replayFast facts clauses state110 steps111 = some state111 := by decide +kernel

def steps112 : List Step := [.regular ⟨.polynomial 77,[668,
    927,
    946,
    61,
    949],⟨areaIndex (2,5,7),true,(22111/200000)⟩⟩,
    .regular ⟨.polynomial 72,[669,
    909,
    24,
    20,
    934],⟨areaIndex (2,4,5),true,(85073/500000)⟩⟩,
    .regular ⟨.polynomial 22,[67,
    910,
    25,
    20,
    939],⟨areaIndex (3,4,5),true,(39361/250000)⟩⟩,
    .regular ⟨.polynomial 64,[42,
    910,
    49,
    917,
    39],⟨areaIndex (1,4,9),true,(140081/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[43,
    911,
    50,
    918,
    42],⟨areaIndex (3,5,9),true,(119697/1000000)⟩⟩,
    .regular ⟨.polynomial 81,[29,
    915,
    948,
    22,
    918],⟨areaIndex (1,3,8),true,(29439/250000)⟩⟩,
    .regular ⟨.polynomial 66,[949,
    19,
    27,
    916,
    919],⟨areaIndex (1,7,8),true,(119097/1000000)⟩⟩,
    .regular ⟨.polynomial 67,[946,
    21,
    943,
    23,
    900],⟨areaIndex (1,6,8),true,(49043/250000)⟩⟩]
def state112 : List Endpoint := [⟨areaIndex (1,6,8),true,(49043/250000)⟩,
    ⟨areaIndex (1,7,8),true,(119097/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(29439/250000)⟩,
    ⟨areaIndex (3,5,9),true,(119697/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(140081/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(39361/250000)⟩,
    ⟨areaIndex (2,4,5),true,(85073/500000)⟩,
    ⟨areaIndex (2,5,7),true,(22111/200000)⟩] ++ state111
theorem checked112 : replayFast facts clauses state111 steps112 = some state112 := by decide +kernel

def steps113 : List Step := [.regular ⟨.polynomial 67,[947,
    22,
    944,
    24,
    59],⟨areaIndex (4,5,6),true,(146773/1000000)⟩⟩,
    .regular ⟨.polynomial 73,[32,
    22,
    30,
    917,
    942],⟨areaIndex (4,5,7),true,(78473/500000)⟩⟩,
    .regular ⟨.polynomial 68,[944,
    907,
    2,
    908,
    856],⟨areaIndex (1,8,9),true,(13309/100000)⟩⟩,
    .regular ⟨.polynomial 27,[74,
    914,
    31,
    925,
    926],⟨areaIndex (2,4,9),true,(56681/500000)⟩⟩,
    .regular ⟨.polynomial 28,[73,
    922,
    939,
    29,
    937],⟨areaIndex (3,5,7),true,(32421/250000)⟩⟩,
    .regular ⟨.polynomial 79,[935,
    69,
    61,
    27,
    63],⟨areaIndex (5,6,7),true,(47687/500000)⟩⟩,
    .support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [48,
    979] ⟨areaIndex (0,2,3),true,(20651/125000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [37,
    930] ⟨areaIndex (1,3,4),true,(221301/1000000)⟩]
def state113 : List Endpoint := [⟨areaIndex (1,3,4),true,(221301/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(20651/125000)⟩,
    ⟨areaIndex (5,6,7),true,(47687/500000)⟩,
    ⟨areaIndex (3,5,7),true,(32421/250000)⟩,
    ⟨areaIndex (2,4,9),true,(56681/500000)⟩,
    ⟨areaIndex (1,8,9),true,(13309/100000)⟩,
    ⟨areaIndex (4,5,7),true,(78473/500000)⟩,
    ⟨areaIndex (4,5,6),true,(146773/1000000)⟩] ++ state112
theorem checked113 : replayFast facts clauses state112 steps113 = some state113 := by decide +kernel

def steps114 : List Step := [.support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [8,
    911] ⟨areaIndex (1,3,6),true,(4351/40000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [37,
    932] ⟨areaIndex (2,3,4),true,(185841/1000000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [32,
    930] ⟨areaIndex (3,5,6),true,(85201/500000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [38,
    931] ⟨areaIndex (2,3,5),true,(45923/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[1007,
    959,
    26,
    1006,
    55,
    32,
    40],⟨areaIndex (2,6,8),true,(54751/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[1008,
    960,
    27,
    1007,
    55,
    61,
    9],⟨areaIndex (2,6,9),true,(87423/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[1009,
    961,
    28,
    1008,
    53,
    16,
    40],⟨areaIndex (3,6,8),true,(8653/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[1010,
    962,
    29,
    1009,
    53,
    62,
    937],⟨areaIndex (3,6,9),true,(164863/1000000)⟩⟩]
def state114 : List Endpoint := [⟨areaIndex (3,6,9),true,(164863/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(8653/40000)⟩,
    ⟨areaIndex (2,6,9),true,(87423/500000)⟩,
    ⟨areaIndex (2,6,8),true,(54751/250000)⟩,
    ⟨areaIndex (2,3,5),true,(45923/250000)⟩,
    ⟨areaIndex (3,5,6),true,(85201/500000)⟩,
    ⟨areaIndex (2,3,4),true,(185841/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(4351/40000)⟩] ++ state113
theorem checked114 : replayFast facts clauses state113 steps114 = some state114 := by decide +kernel

def steps115 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[1011,
    963,
    30,
    1010,
    50,
    17,
    39],⟨areaIndex (6,7,8),true,(108911/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[1012,
    964,
    31,
    1011,
    50,
    62,
    29],⟨areaIndex (6,7,9),true,(2047/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[1006,
    948,
    27,
    1005,
    59,
    8,
    23],⟨areaIndex (3,4,6),true,(195083/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1007,
    949,
    28,
    1006,
    56,
    38,
    17],⟨areaIndex (4,6,7),true,(136051/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[999,
    9,
    29,
    998,
    1013,
    971,
    49],⟨areaIndex (1,6,7),true,(115777/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[996,
    6,
    984,
    999,
    1013,
    23],⟨areaIndex (1,6,8),false,(440359/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,2,8,true⟩,[997,
    7,
    985,
    1000,
    1005,
    39],⟨areaIndex (2,6,8),false,(153743/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[992,
    934,
    982,
    33,
    41,
    36,
    941],⟨areaIndex (3,7,9),true,(105339/1000000)⟩⟩]
def state115 : List Endpoint := [⟨areaIndex (3,7,9),true,(105339/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(153743/250000)⟩,
    ⟨areaIndex (1,6,8),false,(440359/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(115777/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(136051/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(195083/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(2047/12500)⟩,
    ⟨areaIndex (6,7,8),true,(108911/500000)⟩] ++ state114
theorem checked115 : replayFast facts clauses state114 steps115 = some state115 := by decide +kernel

def steps116 : List Step := [.regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[965,
    46,
    24,
    968,
    978,
    31,
    40],⟨areaIndex (2,6,7),true,(1943/20000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[948,
    936,
    36,
    947,
    65,
    997,
    60],⟨areaIndex (0,5,9),true,(233869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[949,
    937,
    37,
    948,
    58,
    57,
    968],⟨areaIndex (1,5,9),true,(212281/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[950,
    938,
    38,
    949,
    17,
    55],⟨areaIndex (2,4,9),true,(22673/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[951,
    939,
    39,
    950,
    16,
    34,
    55],⟨areaIndex (2,5,9),true,(232083/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[952,
    940,
    40,
    951,
    10,
    53],⟨areaIndex (4,6,9),true,(56849/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[953,
    941,
    41,
    952,
    19,
    29,
    52],⟨areaIndex (5,6,9),true,(209313/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[954,
    942,
    42,
    953,
    26,
    29,
    52],⟨areaIndex (5,7,9),true,(97547/500000)⟩⟩]
def state116 : List Endpoint := [⟨areaIndex (5,7,9),true,(97547/500000)⟩,
    ⟨areaIndex (5,6,9),true,(209313/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(56849/500000)⟩,
    ⟨areaIndex (2,5,9),true,(232083/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(22673/200000)⟩,
    ⟨areaIndex (1,5,9),true,(212281/500000)⟩,
    ⟨areaIndex (0,5,9),true,(233869/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(1943/20000)⟩] ++ state115
theorem checked116 : replayFast facts clauses state115 steps116 = some state116 := by decide +kernel

def steps117 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[886,
    937,
    938,
    1,
    708,
    735,
    52],⟨areaIndex (1,2,9),true,(70467/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[887,
    938,
    939,
    2,
    65,
    24,
    35],⟨areaIndex (1,3,9),true,(15123/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[888,
    939,
    940,
    3,
    65,
    981,
    979],⟨areaIndex (1,4,9),false,(223667/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[889,
    940,
    941,
    4,
    64,
    14,
    36],⟨areaIndex (1,7,9),true,(145091/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[890,
    941,
    942,
    5,
    25,
    956],⟨areaIndex (3,5,9),false,(382241/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[1024,
    1000,
    24],⟨areaIndex (0,2,8),true,(101251/250000)⟩⟩,
    .regular ⟨.polynomial 39,[1025,
    1000,
    24],⟨areaIndex (0,2,9),true,(180423/500000)⟩⟩,
    .regular ⟨.polynomial 40,[53,
    1017,
    20],⟨areaIndex (0,3,4),true,(200203/500000)⟩⟩]
def state117 : List Endpoint := [⟨areaIndex (0,3,4),true,(200203/500000)⟩,
    ⟨areaIndex (0,2,9),true,(180423/500000)⟩,
    ⟨areaIndex (0,2,8),true,(101251/250000)⟩,
    ⟨areaIndex (3,5,9),false,(382241/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(145091/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(223667/500000)⟩,
    ⟨areaIndex (1,3,9),true,(15123/100000)⟩,
    ⟨areaIndex (1,2,9),true,(70467/500000)⟩] ++ state116
theorem checked117 : replayFast facts clauses state116 steps117 = some state117 := by decide +kernel

def steps118 : List Step := [.regular ⟨.polynomial 41,[49,
    1018,
    29],⟨areaIndex (0,3,5),true,(37919/100000)⟩⟩,
    .regular ⟨.polynomial 42,[1019,
    1004,
    26],⟨areaIndex (0,3,8),true,(16093/40000)⟩⟩,
    .regular ⟨.polynomial 43,[1020,
    1004,
    26],⟨areaIndex (0,3,9),true,(350863/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[57,
    1007,
    23],⟨areaIndex (0,4,7),true,(170687/500000)⟩⟩,
    .regular ⟨.polynomial 45,[1003,
    54,
    955],⟨areaIndex (0,4,8),true,(187371/500000)⟩⟩,
    .regular ⟨.polynomial 47,[1004,
    19,
    951],⟨areaIndex (0,5,8),true,(419869/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[1010,
    1009,
    29],⟨areaIndex (0,7,8),true,(201911/500000)⟩⟩,
    .regular ⟨.polynomial 49,[1011,
    1009,
    29],⟨areaIndex (0,7,9),true,(1093/3125)⟩⟩]
def state118 : List Endpoint := [⟨areaIndex (0,7,9),true,(1093/3125)⟩,
    ⟨areaIndex (0,7,8),true,(201911/500000)⟩,
    ⟨areaIndex (0,5,8),true,(419869/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(187371/500000)⟩,
    ⟨areaIndex (0,4,7),true,(170687/500000)⟩,
    ⟨areaIndex (0,3,9),true,(350863/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(16093/40000)⟩,
    ⟨areaIndex (0,3,5),true,(37919/100000)⟩] ++ state117
theorem checked118 : replayFast facts clauses state117 steps118 = some state118 := by decide +kernel

def steps119 : List Step := [.regular ⟨.polynomial 51,[992,
    39,
    37],⟨areaIndex (1,3,5),true,(372177/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[993,
    996,
    48],⟨areaIndex (1,4,5),true,(332773/1000000)⟩⟩,
    .regular ⟨.polynomial 53,[47,
    54,
    961],⟨areaIndex (1,4,8),true,(366171/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[995,
    30,
    45],⟨areaIndex (1,5,7),true,(304151/1000000)⟩⟩,
    .regular ⟨.polynomial 55,[67,
    24,
    963],⟨areaIndex (2,4,8),true,(153747/500000)⟩⟩,
    .regular ⟨.polynomial 56,[68,
    24,
    959],⟨areaIndex (2,5,8),true,(106553/250000)⟩⟩,
    .regular ⟨.polynomial 57,[65,
    976,
    965],⟨areaIndex (3,4,8),true,(283317/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[66,
    58,
    961],⟨areaIndex (3,5,8),true,(155007/500000)⟩⟩]
def state119 : List Endpoint := [⟨areaIndex (3,5,8),true,(155007/500000)⟩,
    ⟨areaIndex (3,4,8),true,(283317/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(106553/250000)⟩,
    ⟨areaIndex (2,4,8),true,(153747/500000)⟩,
    ⟨areaIndex (1,5,7),true,(304151/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(366171/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(332773/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(372177/1000000)⟩] ++ state118
theorem checked119 : replayFast facts clauses state118 steps119 = some state119 := by decide +kernel

def steps120 : List Step := [.regular ⟨.polynomial 59,[967,
    26,
    961],⟨areaIndex (4,6,8),true,(149849/500000)⟩⟩,
    .regular ⟨.polynomial 60,[968,
    69,
    65],⟨areaIndex (4,7,8),true,(285287/1000000)⟩⟩,
    .regular ⟨.polynomial 61,[964,
    27,
    963],⟨areaIndex (5,6,8),true,(395313/1000000)⟩⟩,
    .regular ⟨.polynomial 62,[965,
    27,
    67],⟨areaIndex (5,7,8),true,(192947/500000)⟩⟩,
    .regular ⟨.polynomial 8,[1056,
    76,
    22,
    1014,
    1045],⟨areaIndex (1,2,8),true,(112069/1000000)⟩⟩,
    .regular ⟨.polynomial 78,[1047,
    74,
    17,
    996,
    1038],⟨areaIndex (2,4,7),true,(23533/250000)⟩⟩,
    .regular ⟨.polynomial 12,[55,
    980,
    20,
    997,
    995],⟨areaIndex (0,3,7),true,(149101/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[56,
    981,
    21,
    998,
    1040],⟨areaIndex (2,3,8),true,(28709/250000)⟩⟩]
def state120 : List Endpoint := [⟨areaIndex (2,3,8),true,(28709/250000)⟩,
    ⟨areaIndex (0,3,7),true,(149101/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(23533/250000)⟩,
    ⟨areaIndex (1,2,8),true,(112069/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(192947/500000)⟩,
    ⟨areaIndex (5,6,8),true,(395313/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(285287/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(149849/500000)⟩] ++ state119
theorem checked120 : replayFast facts clauses state119 steps120 = some state120 := by decide +kernel

def steps121 : List Step := [.regular ⟨.polynomial 13,[1050,
    982,
    17,
    999,
    1041],⟨areaIndex (2,7,8),true,(6283/62500)⟩⟩,
    .regular ⟨.polynomial 14,[27,
    976,
    1024,
    12,
    1034],⟨areaIndex (2,8,9),true,(101133/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[26,
    1029,
    1044,
    21,
    1041],⟨areaIndex (0,4,6),true,(11233/100000)⟩⟩,
    .regular ⟨.polynomial 80,[27,
    985,
    4,
    12,
    1042],⟨areaIndex (3,4,7),true,(123849/1000000)⟩⟩,
    .regular ⟨.polynomial 76,[78,
    44,
    20,
    990,
    1041],⟨areaIndex (4,7,9),true,(94497/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[27,
    980,
    1028,
    14,
    1038],⟨areaIndex (3,8,9),true,(97321/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[27,
    981,
    1029,
    992,
    969],⟨areaIndex (0,4,9),true,(188749/1000000)⟩⟩,
    .regular ⟨.polynomial 63,[30,
    1034,
    1049,
    25,
    1046],⟨areaIndex (0,5,6),true,(23159/200000)⟩⟩]
def state121 : List Endpoint := [⟨areaIndex (0,5,6),true,(23159/200000)⟩,
    ⟨areaIndex (0,4,9),true,(188749/1000000)⟩,
    ⟨areaIndex (3,8,9),true,(97321/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(94497/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(123849/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(11233/100000)⟩,
    ⟨areaIndex (2,8,9),true,(101133/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(6283/62500)⟩] ++ state120
theorem checked121 : replayFast facts clauses state120 steps121 = some state121 := by decide +kernel

def steps122 : List Step := [.regular ⟨.polynomial 19,[25,
    983,
    1031,
    14,
    1041],⟨areaIndex (7,8,9),true,(97813/1000000)⟩⟩,
    .regular ⟨.polynomial 77,[749,
    1008,
    1027,
    61,
    1030],⟨areaIndex (2,5,7),true,(110569/1000000)⟩⟩,
    .regular ⟨.polynomial 72,[750,
    990,
    24,
    20,
    1015],⟨areaIndex (2,4,5),true,(8509/50000)⟩⟩,
    .regular ⟨.polynomial 22,[67,
    991,
    25,
    20,
    1020],⟨areaIndex (3,4,5),true,(31491/200000)⟩⟩,
    .regular ⟨.polynomial 64,[42,
    991,
    49,
    998,
    39],⟨areaIndex (1,4,9),true,(140091/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[43,
    992,
    50,
    999,
    42],⟨areaIndex (3,5,9),true,(59853/500000)⟩⟩,
    .regular ⟨.polynomial 81,[29,
    996,
    1029,
    22,
    999],⟨areaIndex (1,3,8),true,(29441/250000)⟩⟩,
    .regular ⟨.polynomial 66,[1030,
    19,
    27,
    997,
    1000],⟨areaIndex (1,7,8),true,(119119/1000000)⟩⟩]
def state122 : List Endpoint := [⟨areaIndex (1,7,8),true,(119119/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(29441/250000)⟩,
    ⟨areaIndex (3,5,9),true,(59853/500000)⟩,
    ⟨areaIndex (1,4,9),true,(140091/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(31491/200000)⟩,
    ⟨areaIndex (2,4,5),true,(8509/50000)⟩,
    ⟨areaIndex (2,5,7),true,(110569/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(97813/1000000)⟩] ++ state121
theorem checked122 : replayFast facts clauses state121 steps122 = some state122 := by decide +kernel

def steps123 : List Step := [.regular ⟨.polynomial 67,[1027,
    21,
    1024,
    23,
    981],⟨areaIndex (1,6,8),true,(9809/50000)⟩⟩,
    .regular ⟨.polynomial 67,[1028,
    22,
    1025,
    24,
    59],⟨areaIndex (4,5,6),true,(7339/50000)⟩⟩,
    .regular ⟨.polynomial 73,[32,
    22,
    30,
    998,
    1023],⟨areaIndex (4,5,7),true,(78493/500000)⟩⟩,
    .regular ⟨.polynomial 68,[1025,
    988,
    2,
    989,
    937],⟨areaIndex (1,8,9),true,(133091/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[74,
    995,
    31,
    1006,
    1007],⟨areaIndex (2,4,9),true,(14171/125000)⟩⟩,
    .regular ⟨.polynomial 28,[73,
    1003,
    1020,
    29,
    1018],⟨areaIndex (3,5,7),true,(64853/500000)⟩⟩,
    .regular ⟨.polynomial 79,[1016,
    69,
    61,
    27,
    63],⟨areaIndex (5,6,7),true,(95389/1000000)⟩⟩,
    .support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [48,
    1060] ⟨areaIndex (0,2,3),true,(82607/500000)⟩]
def state123 : List Endpoint := [⟨areaIndex (0,2,3),true,(82607/500000)⟩,
    ⟨areaIndex (5,6,7),true,(95389/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(64853/500000)⟩,
    ⟨areaIndex (2,4,9),true,(14171/125000)⟩,
    ⟨areaIndex (1,8,9),true,(133091/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(78493/500000)⟩,
    ⟨areaIndex (4,5,6),true,(7339/50000)⟩,
    ⟨areaIndex (1,6,8),true,(9809/50000)⟩] ++ state122
theorem checked123 : replayFast facts clauses state122 steps123 = some state123 := by decide +kernel

def steps124 : List Step := [.support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [37,
    1011] ⟨areaIndex (1,3,4),true,(221313/1000000)⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [8,
    992] ⟨areaIndex (1,3,6),true,(5439/50000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [37,
    1013] ⟨areaIndex (2,3,4),true,(185849/1000000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [32,
    1011] ⟨areaIndex (3,5,6),true,(17041/100000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [38,
    1012] ⟨areaIndex (2,3,5),true,(183729/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[1088,
    1040,
    26,
    1087,
    55,
    32,
    40],⟨areaIndex (2,6,8),true,(43803/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[1089,
    1041,
    27,
    1088,
    55,
    61,
    9],⟨areaIndex (2,6,9),true,(87427/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[1090,
    1042,
    28,
    1089,
    53,
    16,
    40],⟨areaIndex (3,6,8),true,(108167/500000)⟩⟩]
def state124 : List Endpoint := [⟨areaIndex (3,6,8),true,(108167/500000)⟩,
    ⟨areaIndex (2,6,9),true,(87427/500000)⟩,
    ⟨areaIndex (2,6,8),true,(43803/200000)⟩,
    ⟨areaIndex (2,3,5),true,(183729/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(17041/100000)⟩,
    ⟨areaIndex (2,3,4),true,(185849/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(5439/50000)⟩,
    ⟨areaIndex (1,3,4),true,(221313/1000000)⟩] ++ state123
theorem checked124 : replayFast facts clauses state123 steps124 = some state124 := by decide +kernel

def steps125 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[1091,
    1043,
    29,
    1090,
    53,
    62,
    1018],⟨areaIndex (3,6,9),true,(164871/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[1092,
    1044,
    30,
    1091,
    50,
    17,
    39],⟨areaIndex (6,7,8),true,(43571/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[1093,
    1045,
    31,
    1092,
    50,
    62,
    29],⟨areaIndex (6,7,9),true,(163779/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[1087,
    1029,
    27,
    1086,
    59,
    8,
    23],⟨areaIndex (3,4,6),true,(97549/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1088,
    1030,
    28,
    1087,
    56,
    38,
    17],⟨areaIndex (4,6,7),true,(5443/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[1080,
    9,
    29,
    1079,
    1094,
    1052,
    49],⟨areaIndex (1,6,7),true,(115781/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[1077,
    6,
    1065,
    1080,
    1094,
    23],⟨areaIndex (1,6,8),false,(220179/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,2,8,true⟩,[1078,
    7,
    1066,
    1081,
    1086,
    39],⟨areaIndex (2,6,8),false,(614971/1000000)⟩⟩]
def state125 : List Endpoint := [⟨areaIndex (2,6,8),false,(614971/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(220179/500000)⟩,
    ⟨areaIndex (1,6,7),true,(115781/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(5443/40000)⟩,
    ⟨areaIndex (3,4,6),true,(97549/500000)⟩,
    ⟨areaIndex (6,7,9),true,(163779/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(43571/200000)⟩,
    ⟨areaIndex (3,6,9),true,(164871/1000000)⟩] ++ state124
theorem checked125 : replayFast facts clauses state124 steps125 = some state125 := by decide +kernel

def steps126 : List Step := [.regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[1073,
    1015,
    1063,
    33,
    41,
    36,
    1022],⟨areaIndex (3,7,9),true,(105341/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[1046,
    46,
    24,
    1049,
    1059,
    31,
    40],⟨areaIndex (2,6,7),true,(48577/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[1029,
    1017,
    36,
    1028,
    65,
    1078,
    60],⟨areaIndex (0,5,9),true,(233881/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1030,
    1018,
    37,
    1029,
    58,
    57,
    1049],⟨areaIndex (1,5,9),true,(212287/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[1031,
    1019,
    38,
    1030,
    17,
    55],⟨areaIndex (2,4,9),true,(11337/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1032,
    1020,
    39,
    1031,
    16,
    34,
    55],⟨areaIndex (2,5,9),true,(232129/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[1033,
    1021,
    40,
    1032,
    10,
    53],⟨areaIndex (4,6,9),true,(14213/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1034,
    1022,
    41,
    1033,
    19,
    29,
    52],⟨areaIndex (5,6,9),true,(209323/1000000)⟩⟩]
def state126 : List Endpoint := [⟨areaIndex (5,6,9),true,(209323/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(14213/125000)⟩,
    ⟨areaIndex (2,5,9),true,(232129/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(11337/100000)⟩,
    ⟨areaIndex (1,5,9),true,(212287/500000)⟩,
    ⟨areaIndex (0,5,9),true,(233881/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(48577/500000)⟩,
    ⟨areaIndex (3,7,9),true,(105341/1000000)⟩] ++ state125
theorem checked126 : replayFast facts clauses state125 steps126 = some state126 := by decide +kernel

def steps127 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1035,
    1023,
    42,
    1034,
    26,
    29,
    52],⟨areaIndex (5,7,9),true,(97569/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[967,
    1018,
    1019,
    1,
    789,
    816,
    52],⟨areaIndex (1,2,9),true,(140939/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[968,
    1019,
    1020,
    2,
    65,
    24,
    35],⟨areaIndex (1,3,9),true,(75619/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[969,
    1020,
    1021,
    3,
    65,
    1062,
    1060],⟨areaIndex (1,4,9),false,(111833/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[970,
    1021,
    1022,
    4,
    64,
    14,
    36],⟨areaIndex (1,7,9),true,(29021/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[971,
    1022,
    1023,
    5,
    25,
    1037],⟨areaIndex (3,5,9),false,(2389/6250)⟩⟩,
    .regular ⟨.polynomial 38,[1105,
    1081,
    24],⟨areaIndex (0,2,8),true,(81003/200000)⟩⟩,
    .regular ⟨.polynomial 39,[1106,
    1081,
    24],⟨areaIndex (0,2,9),true,(180427/500000)⟩⟩]
def state127 : List Endpoint := [⟨areaIndex (0,2,9),true,(180427/500000)⟩,
    ⟨areaIndex (0,2,8),true,(81003/200000)⟩,
    ⟨areaIndex (3,5,9),false,(2389/6250)⟩,
    ⟨areaIndex (1,7,9),true,(29021/200000)⟩,
    ⟨areaIndex (1,4,9),false,(111833/250000)⟩,
    ⟨areaIndex (1,3,9),true,(75619/500000)⟩,
    ⟨areaIndex (1,2,9),true,(140939/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(97569/500000)⟩] ++ state126
theorem checked127 : replayFast facts clauses state126 steps127 = some state127 := by decide +kernel

def steps128 : List Step := [.regular ⟨.polynomial 40,[53,
    1098,
    20],⟨areaIndex (0,3,4),true,(100107/250000)⟩⟩,
    .regular ⟨.polynomial 41,[49,
    1099,
    29],⟨areaIndex (0,3,5),true,(75841/200000)⟩⟩,
    .regular ⟨.polynomial 42,[1100,
    1085,
    26],⟨areaIndex (0,3,8),true,(201167/500000)⟩⟩,
    .regular ⟨.polynomial 43,[1101,
    1085,
    26],⟨areaIndex (0,3,9),true,(350871/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[57,
    1088,
    23],⟨areaIndex (0,4,7),true,(68281/200000)⟩⟩,
    .regular ⟨.polynomial 45,[1084,
    54,
    1036],⟨areaIndex (0,4,8),true,(374749/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[1085,
    19,
    1032],⟨areaIndex (0,5,8),true,(419881/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[1091,
    1090,
    29],⟨areaIndex (0,7,8),true,(80771/200000)⟩⟩]
def state128 : List Endpoint := [⟨areaIndex (0,7,8),true,(80771/200000)⟩,
    ⟨areaIndex (0,5,8),true,(419881/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(374749/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(68281/200000)⟩,
    ⟨areaIndex (0,3,9),true,(350871/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(201167/500000)⟩,
    ⟨areaIndex (0,3,5),true,(75841/200000)⟩,
    ⟨areaIndex (0,3,4),true,(100107/250000)⟩] ++ state127
theorem checked128 : replayFast facts clauses state127 steps128 = some state128 := by decide +kernel

def steps129 : List Step := [.regular ⟨.polynomial 49,[1092,
    1090,
    29],⟨areaIndex (0,7,9),true,(349779/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[1073,
    39,
    37],⟨areaIndex (1,3,5),true,(37219/100000)⟩⟩,
    .regular ⟨.polynomial 52,[1074,
    1077,
    48],⟨areaIndex (1,4,5),true,(16639/50000)⟩⟩,
    .regular ⟨.polynomial 53,[47,
    54,
    1042],⟨areaIndex (1,4,8),true,(183091/500000)⟩⟩,
    .regular ⟨.polynomial 54,[1076,
    30,
    45],⟨areaIndex (1,5,7),true,(30417/100000)⟩⟩,
    .regular ⟨.polynomial 55,[67,
    24,
    1044],⟨areaIndex (2,4,8),true,(307503/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[68,
    24,
    1040],⟨areaIndex (2,5,8),true,(213131/500000)⟩⟩,
    .regular ⟨.polynomial 57,[65,
    1057,
    1046],⟨areaIndex (3,4,8),true,(283321/1000000)⟩⟩]
def state129 : List Endpoint := [⟨areaIndex (3,4,8),true,(283321/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(213131/500000)⟩,
    ⟨areaIndex (2,4,8),true,(307503/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(30417/100000)⟩,
    ⟨areaIndex (1,4,8),true,(183091/500000)⟩,
    ⟨areaIndex (1,4,5),true,(16639/50000)⟩,
    ⟨areaIndex (1,3,5),true,(37219/100000)⟩,
    ⟨areaIndex (0,7,9),true,(349779/1000000)⟩] ++ state128
theorem checked129 : replayFast facts clauses state128 steps129 = some state129 := by decide +kernel

def steps130 : List Step := [.regular ⟨.polynomial 58,[66,
    58,
    1042],⟨areaIndex (3,5,8),true,(310027/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[1048,
    26,
    1042],⟨areaIndex (4,6,8),true,(37463/125000)⟩⟩,
    .regular ⟨.polynomial 60,[1049,
    69,
    65],⟨areaIndex (4,7,8),true,(28531/100000)⟩⟩,
    .regular ⟨.polynomial 61,[1045,
    27,
    1044],⟨areaIndex (5,6,8),true,(395323/1000000)⟩⟩,
    .regular ⟨.polynomial 62,[1046,
    27,
    67],⟨areaIndex (5,7,8),true,(385951/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[1137,
    76,
    22,
    1095,
    1126],⟨areaIndex (1,2,8),true,(56037/500000)⟩⟩,
    .regular ⟨.polynomial 78,[1128,
    74,
    17,
    1077,
    1119],⟨areaIndex (2,4,7),true,(4707/50000)⟩⟩,
    .regular ⟨.polynomial 12,[55,
    1061,
    20,
    1078,
    1076],⟨areaIndex (0,3,7),true,(29821/200000)⟩⟩]
def state130 : List Endpoint := [⟨areaIndex (0,3,7),true,(29821/200000)⟩,
    ⟨areaIndex (2,4,7),true,(4707/50000)⟩,
    ⟨areaIndex (1,2,8),true,(56037/500000)⟩,
    ⟨areaIndex (5,7,8),true,(385951/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(395323/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(28531/100000)⟩,
    ⟨areaIndex (4,6,8),true,(37463/125000)⟩,
    ⟨areaIndex (3,5,8),true,(310027/1000000)⟩] ++ state129
theorem checked130 : replayFast facts clauses state129 steps130 = some state130 := by decide +kernel

def steps131 : List Step := [.regular ⟨.polynomial 12,[56,
    1062,
    21,
    1079,
    1121],⟨areaIndex (2,3,8),true,(114839/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[1131,
    1063,
    17,
    1080,
    1122],⟨areaIndex (2,7,8),true,(20107/200000)⟩⟩,
    .regular ⟨.polynomial 14,[27,
    1057,
    1105,
    12,
    1115],⟨areaIndex (2,8,9),true,(6321/62500)⟩⟩,
    .regular ⟨.polynomial 16,[26,
    1110,
    1125,
    21,
    1122],⟨areaIndex (0,4,6),true,(22467/200000)⟩⟩,
    .regular ⟨.polynomial 80,[27,
    1066,
    4,
    12,
    1123],⟨areaIndex (3,4,7),true,(61927/500000)⟩⟩,
    .regular ⟨.polynomial 76,[78,
    44,
    20,
    1071,
    1122],⟨areaIndex (4,7,9),true,(47251/500000)⟩⟩,
    .regular ⟨.polynomial 17,[27,
    1061,
    1109,
    14,
    1119],⟨areaIndex (3,8,9),true,(97323/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[27,
    1062,
    1110,
    1073,
    1050],⟨areaIndex (0,4,9),true,(11797/62500)⟩⟩]
def state131 : List Endpoint := [⟨areaIndex (0,4,9),true,(11797/62500)⟩,
    ⟨areaIndex (3,8,9),true,(97323/1000000)⟩,
    ⟨areaIndex (4,7,9),true,(47251/500000)⟩,
    ⟨areaIndex (3,4,7),true,(61927/500000)⟩,
    ⟨areaIndex (0,4,6),true,(22467/200000)⟩,
    ⟨areaIndex (2,8,9),true,(6321/62500)⟩,
    ⟨areaIndex (2,7,8),true,(20107/200000)⟩,
    ⟨areaIndex (2,3,8),true,(114839/1000000)⟩] ++ state130
theorem checked131 : replayFast facts clauses state130 steps131 = some state131 := by decide +kernel

def steps132 : List Step := [.regular ⟨.polynomial 63,[30,
    1115,
    1130,
    25,
    1127],⟨areaIndex (0,5,6),true,(115799/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[25,
    1064,
    1112,
    14,
    1122],⟨areaIndex (7,8,9),true,(97821/1000000)⟩⟩,
    .regular ⟨.polynomial 77,[830,
    1089,
    1108,
    61,
    1111],⟨areaIndex (2,5,7),true,(55289/500000)⟩⟩,
    .regular ⟨.polynomial 72,[831,
    1071,
    24,
    20,
    1096],⟨areaIndex (2,4,5),true,(170199/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[67,
    1072,
    25,
    20,
    1101],⟨areaIndex (3,4,5),true,(157461/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[42,
    1072,
    49,
    1079,
    39],⟨areaIndex (1,4,9),true,(2189/15625)⟩⟩,
    .regular ⟨.polynomial 64,[43,
    1073,
    50,
    1080,
    42],⟨areaIndex (3,5,9),true,(11971/100000)⟩⟩,
    .regular ⟨.polynomial 81,[29,
    1077,
    1110,
    22,
    1080],⟨areaIndex (1,3,8),true,(14721/125000)⟩⟩]
def state132 : List Endpoint := [⟨areaIndex (1,3,8),true,(14721/125000)⟩,
    ⟨areaIndex (3,5,9),true,(11971/100000)⟩,
    ⟨areaIndex (1,4,9),true,(2189/15625)⟩,
    ⟨areaIndex (3,4,5),true,(157461/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(170199/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(55289/500000)⟩,
    ⟨areaIndex (7,8,9),true,(97821/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(115799/1000000)⟩] ++ state131
theorem checked132 : replayFast facts clauses state131 steps132 = some state132 := by decide +kernel

def steps133 : List Step := [.regular ⟨.polynomial 66,[1111,
    19,
    27,
    1078,
    1081],⟨areaIndex (1,7,8),true,(29783/250000)⟩⟩,
    .regular ⟨.polynomial 67,[1108,
    21,
    1105,
    23,
    1062],⟨areaIndex (1,6,8),true,(24523/125000)⟩⟩,
    .regular ⟨.polynomial 67,[1109,
    22,
    1106,
    24,
    59],⟨areaIndex (4,5,6),true,(4587/31250)⟩⟩,
    .regular ⟨.polynomial 73,[32,
    22,
    30,
    1079,
    1104],⟨areaIndex (4,5,7),true,(15701/100000)⟩⟩,
    .regular ⟨.polynomial 68,[1106,
    1069,
    2,
    1070,
    1018],⟨areaIndex (1,8,9),true,(33273/250000)⟩⟩,
    .regular ⟨.polynomial 27,[74,
    1076,
    31,
    1087,
    1088],⟨areaIndex (2,4,9),true,(28343/250000)⟩⟩,
    .regular ⟨.polynomial 28,[73,
    1084,
    1101,
    29,
    1099],⟨areaIndex (3,5,7),true,(129719/1000000)⟩⟩,
    .regular ⟨.polynomial 79,[1097,
    69,
    61,
    27,
    63],⟨areaIndex (5,6,7),true,(95399/1000000)⟩⟩]
def state133 : List Endpoint := [⟨areaIndex (5,6,7),true,(95399/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(129719/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(28343/250000)⟩,
    ⟨areaIndex (1,8,9),true,(33273/250000)⟩,
    ⟨areaIndex (4,5,7),true,(15701/100000)⟩,
    ⟨areaIndex (4,5,6),true,(4587/31250)⟩,
    ⟨areaIndex (1,6,8),true,(24523/125000)⟩,
    ⟨areaIndex (1,7,8),true,(29783/250000)⟩] ++ state132
theorem checked133 : replayFast facts clauses state132 steps133 = some state133 := by decide +kernel

def steps134 : List Step := [.support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [48,
    1141] ⟨areaIndex (0,2,3),true,(82609/500000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [37,
    1092] ⟨areaIndex (1,3,4),true,(5533/25000)⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [8,
    1073] ⟨areaIndex (1,3,6),true,(54391/500000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [37,
    1094] ⟨areaIndex (2,3,4),true,(92927/500000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [32,
    1092] ⟨areaIndex (3,5,6),true,(85207/500000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [38,
    1093] ⟨areaIndex (2,3,5),true,(183751/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[1169,
    1121,
    26,
    1168,
    55,
    32,
    40],⟨areaIndex (2,6,8),true,(109511/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[1170,
    1122,
    27,
    1169,
    55,
    61,
    9],⟨areaIndex (2,6,9),true,(8743/50000)⟩⟩]
def state134 : List Endpoint := [⟨areaIndex (2,6,9),true,(8743/50000)⟩,
    ⟨areaIndex (2,6,8),true,(109511/500000)⟩,
    ⟨areaIndex (2,3,5),true,(183751/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(85207/500000)⟩,
    ⟨areaIndex (2,3,4),true,(92927/500000)⟩,
    ⟨areaIndex (1,3,6),true,(54391/500000)⟩,
    ⟨areaIndex (1,3,4),true,(5533/25000)⟩,
    ⟨areaIndex (0,2,3),true,(82609/500000)⟩] ++ state133
theorem checked134 : replayFast facts clauses state133 steps134 = some state134 := by decide +kernel

def steps135 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[1171,
    1123,
    28,
    1170,
    53,
    16,
    40],⟨areaIndex (3,6,8),true,(10817/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[1172,
    1124,
    29,
    1171,
    53,
    62,
    1099],⟨areaIndex (3,6,9),true,(41219/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[1173,
    1125,
    30,
    1172,
    50,
    17,
    39],⟨areaIndex (6,7,8),true,(1743/8000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[1174,
    1126,
    31,
    1173,
    50,
    62,
    29],⟨areaIndex (6,7,9),true,(16379/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[1168,
    1110,
    27,
    1167,
    59,
    8,
    23],⟨areaIndex (3,4,6),true,(97553/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1169,
    1111,
    28,
    1168,
    56,
    38,
    17],⟨areaIndex (4,6,7),true,(17011/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[1161,
    9,
    29,
    1160,
    1175,
    1133,
    49],⟨areaIndex (1,6,7),true,(115783/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[1158,
    6,
    1146,
    1161,
    1175,
    23],⟨areaIndex (1,6,8),false,(440357/1000000)⟩⟩]
def state135 : List Endpoint := [⟨areaIndex (1,6,8),false,(440357/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(115783/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(17011/125000)⟩,
    ⟨areaIndex (3,4,6),true,(97553/500000)⟩,
    ⟨areaIndex (6,7,9),true,(16379/100000)⟩,
    ⟨areaIndex (6,7,8),true,(1743/8000)⟩,
    ⟨areaIndex (3,6,9),true,(41219/250000)⟩,
    ⟨areaIndex (3,6,8),true,(10817/50000)⟩] ++ state134
theorem checked135 : replayFast facts clauses state134 steps135 = some state135 := by decide +kernel

def steps136 : List Step := [.regular ⟨.barycentric ⟨(0,3,8),6,2,8,true⟩,[1159,
    7,
    1147,
    1162,
    1167,
    39],⟨areaIndex (2,6,8),false,(61497/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[1154,
    1096,
    1144,
    33,
    41,
    36,
    1103],⟨areaIndex (3,7,9),true,(105343/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[1127,
    46,
    24,
    1130,
    1140,
    31,
    40],⟨areaIndex (2,6,7),true,(24289/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[1110,
    1098,
    36,
    1109,
    65,
    1159,
    60],⟨areaIndex (0,5,9),true,(233887/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1111,
    1099,
    37,
    1110,
    58,
    57,
    1130],⟨areaIndex (1,5,9),true,(21229/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[1112,
    1100,
    38,
    1111,
    17,
    55],⟨areaIndex (2,4,9),true,(113373/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1113,
    1101,
    39,
    1112,
    16,
    34,
    55],⟨areaIndex (2,5,9),true,(58039/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[1114,
    1102,
    40,
    1113,
    10,
    53],⟨areaIndex (4,6,9),true,(113707/1000000)⟩⟩]
def state136 : List Endpoint := [⟨areaIndex (4,6,9),true,(113707/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(58039/250000)⟩,
    ⟨areaIndex (2,4,9),true,(113373/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(21229/50000)⟩,
    ⟨areaIndex (0,5,9),true,(233887/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(24289/250000)⟩,
    ⟨areaIndex (3,7,9),true,(105343/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(61497/100000)⟩] ++ state135
theorem checked136 : replayFast facts clauses state135 steps136 = some state136 := by decide +kernel

def steps137 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1115,
    1103,
    41,
    1114,
    19,
    29,
    52],⟨areaIndex (5,6,9),true,(13083/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1116,
    1104,
    42,
    1115,
    26,
    29,
    52],⟨areaIndex (5,7,9),true,(48791/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[1048,
    1099,
    1100,
    1,
    870,
    897,
    52],⟨areaIndex (1,2,9),true,(70471/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[1049,
    1100,
    1101,
    2,
    65,
    24,
    35],⟨areaIndex (1,3,9),true,(151243/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[1050,
    1101,
    1102,
    3,
    65,
    1143,
    1141],⟨areaIndex (1,4,9),false,(447331/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[1051,
    1102,
    1103,
    4,
    64,
    14,
    36],⟨areaIndex (1,7,9),true,(145113/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,3,5,false⟩,[1052,
    1103,
    1104,
    5,
    25,
    1118],⟨areaIndex (3,5,9),false,(382239/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[1186,
    1162,
    24],⟨areaIndex (0,2,8),true,(202511/500000)⟩⟩]
def state137 : List Endpoint := [⟨areaIndex (0,2,8),true,(202511/500000)⟩,
    ⟨areaIndex (3,5,9),false,(382239/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(145113/1000000)⟩,
    ⟨areaIndex (1,4,9),false,(447331/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(151243/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(70471/500000)⟩,
    ⟨areaIndex (5,7,9),true,(48791/250000)⟩,
    ⟨areaIndex (5,6,9),true,(13083/62500)⟩] ++ state136
theorem checked137 : replayFast facts clauses state136 steps137 = some state137 := by decide +kernel

def steps138 : List Step := [.regular ⟨.polynomial 39,[1187,
    1162,
    24],⟨areaIndex (0,2,9),true,(18043/50000)⟩⟩,
    .regular ⟨.polynomial 40,[53,
    1179,
    20],⟨areaIndex (0,3,4),true,(400441/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[49,
    1180,
    29],⟨areaIndex (0,3,5),true,(379213/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[1181,
    1166,
    26],⟨areaIndex (0,3,8),true,(20117/50000)⟩⟩,
    .regular ⟨.polynomial 43,[1182,
    1166,
    26],⟨areaIndex (0,3,9),true,(87719/250000)⟩⟩,
    .regular ⟨.polynomial 44,[57,
    1169,
    23],⟨areaIndex (0,4,7),true,(341423/1000000)⟩⟩,
    .regular ⟨.polynomial 45,[1165,
    54,
    1117],⟨areaIndex (0,4,8),true,(11711/31250)⟩⟩,
    .regular ⟨.polynomial 47,[1166,
    19,
    1113],⟨areaIndex (0,5,8),true,(419887/1000000)⟩⟩]
def state138 : List Endpoint := [⟨areaIndex (0,5,8),true,(419887/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(11711/31250)⟩,
    ⟨areaIndex (0,4,7),true,(341423/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(87719/250000)⟩,
    ⟨areaIndex (0,3,8),true,(20117/50000)⟩,
    ⟨areaIndex (0,3,5),true,(379213/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(400441/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(18043/50000)⟩] ++ state137
theorem checked138 : replayFast facts clauses state137 steps138 = some state138 := by decide +kernel

def steps139 : List Step := [.regular ⟨.polynomial 48,[1172,
    1171,
    29],⟨areaIndex (0,7,8),true,(3231/8000)⟩⟩,
    .regular ⟨.polynomial 49,[1173,
    1171,
    29],⟨areaIndex (0,7,9),true,(34979/100000)⟩⟩,
    .regular ⟨.polynomial 51,[1154,
    39,
    37],⟨areaIndex (1,3,5),true,(93049/250000)⟩⟩,
    .regular ⟨.polynomial 52,[1155,
    1158,
    48],⟨areaIndex (1,4,5),true,(20799/62500)⟩⟩,
    .regular ⟨.polynomial 53,[47,
    54,
    1123],⟨areaIndex (1,4,8),true,(91547/250000)⟩⟩,
    .regular ⟨.polynomial 54,[1157,
    30,
    45],⟨areaIndex (1,5,7),true,(152091/500000)⟩⟩,
    .regular ⟨.polynomial 55,[67,
    24,
    1125],⟨areaIndex (2,4,8),true,(307509/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[68,
    24,
    1121],⟨areaIndex (2,5,8),true,(106573/250000)⟩⟩]
def state139 : List Endpoint := [⟨areaIndex (2,5,8),true,(106573/250000)⟩,
    ⟨areaIndex (2,4,8),true,(307509/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(152091/500000)⟩,
    ⟨areaIndex (1,4,8),true,(91547/250000)⟩,
    ⟨areaIndex (1,4,5),true,(20799/62500)⟩,
    ⟨areaIndex (1,3,5),true,(93049/250000)⟩,
    ⟨areaIndex (0,7,9),true,(34979/100000)⟩,
    ⟨areaIndex (0,7,8),true,(3231/8000)⟩] ++ state138
theorem checked139 : replayFast facts clauses state138 steps139 = some state139 := by decide +kernel

def steps140 : List Step := [.regular ⟨.polynomial 57,[65,
    1138,
    1127],⟨areaIndex (3,4,8),true,(283323/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[66,
    58,
    1123],⟨areaIndex (3,5,8),true,(310033/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[1129,
    26,
    1123],⟨areaIndex (4,6,8),true,(299707/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[1130,
    69,
    65],⟨areaIndex (4,7,8),true,(285323/1000000)⟩⟩,
    .regular ⟨.polynomial 61,[1126,
    27,
    1125],⟨areaIndex (5,6,8),true,(6177/15625)⟩⟩,
    .regular ⟨.polynomial 62,[1127,
    27,
    67],⟨areaIndex (5,7,8),true,(77197/200000)⟩⟩,
    .regular ⟨.polynomial 8,[1218,
    76,
    22,
    1176,
    1207],⟨areaIndex (1,2,8),true,(112077/1000000)⟩⟩,
    .regular ⟨.polynomial 78,[1209,
    74,
    17,
    1158,
    1200],⟨areaIndex (2,4,7),true,(18829/200000)⟩⟩]
def state140 : List Endpoint := [⟨areaIndex (2,4,7),true,(18829/200000)⟩,
    ⟨areaIndex (1,2,8),true,(112077/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(77197/200000)⟩,
    ⟨areaIndex (5,6,8),true,(6177/15625)⟩,
    ⟨areaIndex (4,7,8),true,(285323/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(299707/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(310033/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(283323/1000000)⟩] ++ state139
theorem checked140 : replayFast facts clauses state139 steps140 = some state140 := by decide +kernel

def steps141 : List Step := [.regular ⟨.polynomial 12,[55,
    1142,
    20,
    1159,
    1157],⟨areaIndex (0,3,7),true,(37277/250000)⟩⟩,
    .regular ⟨.polynomial 13,[1211,
    1143,
    16,
    1160,
    1202],⟨areaIndex (2,7,8),true,(100539/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[26,
    1137,
    1185,
    11,
    1195],⟨areaIndex (2,8,9),true,(50569/500000)⟩⟩,
    .regular ⟨.polynomial 16,[25,
    1190,
    1205,
    20,
    1202],⟨areaIndex (0,4,6),true,(112337/1000000)⟩⟩,
    .regular ⟨.polynomial 80,[26,
    1146,
    3,
    11,
    1203],⟨areaIndex (3,4,7),true,(61929/500000)⟩⟩,
    .regular ⟨.polynomial 76,[77,
    43,
    19,
    1151,
    1202],⟨areaIndex (4,7,9),true,(18901/200000)⟩⟩,
    .regular ⟨.polynomial 17,[26,
    1141,
    1189,
    13,
    1199],⟨areaIndex (3,8,9),true,(24331/250000)⟩⟩,
    .regular ⟨.polynomial 18,[26,
    1142,
    1190,
    1153,
    1130],⟨areaIndex (0,4,9),true,(94377/500000)⟩⟩]
def state141 : List Endpoint := [⟨areaIndex (0,4,9),true,(94377/500000)⟩,
    ⟨areaIndex (3,8,9),true,(24331/250000)⟩,
    ⟨areaIndex (4,7,9),true,(18901/200000)⟩,
    ⟨areaIndex (3,4,7),true,(61929/500000)⟩,
    ⟨areaIndex (0,4,6),true,(112337/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(50569/500000)⟩,
    ⟨areaIndex (2,7,8),true,(100539/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(37277/250000)⟩] ++ state140
theorem checked141 : replayFast facts clauses state140 steps141 = some state141 := by decide +kernel

def steps142 : List Step := [.regular ⟨.polynomial 63,[29,
    1195,
    1210,
    24,
    1207],⟨areaIndex (0,5,6),true,(115801/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[24,
    1144,
    1192,
    13,
    1202],⟨areaIndex (7,8,9),true,(48913/500000)⟩⟩,
    .regular ⟨.polynomial 77,[910,
    1169,
    1188,
    60,
    1191],⟨areaIndex (2,5,7),true,(110583/1000000)⟩⟩,
    .regular ⟨.polynomial 72,[911,
    1151,
    23,
    19,
    1176],⟨areaIndex (2,4,5),true,(170211/1000000)⟩⟩,
    .regular ⟨.polynomial 22,[66,
    1152,
    24,
    19,
    1181],⟨areaIndex (3,4,5),true,(19683/125000)⟩⟩,
    .regular ⟨.polynomial 64,[41,
    1152,
    48,
    1159,
    40],⟨areaIndex (3,5,9),true,(119713/1000000)⟩⟩,
    .regular ⟨.polynomial 81,[27,
    1156,
    1189,
    20,
    1159],⟨areaIndex (1,3,8),true,(11777/100000)⟩⟩,
    .regular ⟨.polynomial 66,[1190,
    17,
    25,
    1157,
    1160],⟨areaIndex (1,7,8),true,(5957/50000)⟩⟩]
def state142 : List Endpoint := [⟨areaIndex (1,7,8),true,(5957/50000)⟩,
    ⟨areaIndex (1,3,8),true,(11777/100000)⟩,
    ⟨areaIndex (3,5,9),true,(119713/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(19683/125000)⟩,
    ⟨areaIndex (2,4,5),true,(170211/1000000)⟩,
    ⟨areaIndex (2,5,7),true,(110583/1000000)⟩,
    ⟨areaIndex (7,8,9),true,(48913/500000)⟩,
    ⟨areaIndex (0,5,6),true,(115801/1000000)⟩] ++ state141
theorem checked142 : replayFast facts clauses state141 steps142 = some state142 := by decide +kernel

def steps143 : List Step := [.regular ⟨.polynomial 67,[1187,
    19,
    1184,
    21,
    1141],⟨areaIndex (1,6,8),true,(98093/500000)⟩⟩,
    .regular ⟨.polynomial 67,[1188,
    20,
    1185,
    22,
    57],⟨areaIndex (4,5,6),true,(73393/500000)⟩⟩,
    .regular ⟨.polynomial 73,[30,
    20,
    28,
    1158,
    1183],⟨areaIndex (4,5,7),true,(4907/31250)⟩⟩,
    .regular ⟨.polynomial 27,[71,
    1154,
    28,
    1165,
    1166],⟨areaIndex (2,4,9),true,(907/8000)⟩⟩,
    .regular ⟨.polynomial 28,[70,
    1162,
    1179,
    26,
    1177],⟨areaIndex (3,5,7),true,(64863/500000)⟩⟩,
    .regular ⟨.polynomial 79,[1175,
    66,
    58,
    24,
    60],⟨areaIndex (5,6,7),true,(23851/250000)⟩⟩,
    .support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [45,
    1219] ⟨areaIndex (0,2,3),true,(8261/50000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [34,
    1170] ⟨areaIndex (1,3,4),true,(55331/250000)⟩]
def state143 : List Endpoint := [⟨areaIndex (1,3,4),true,(55331/250000)⟩,
    ⟨areaIndex (0,2,3),true,(8261/50000)⟩,
    ⟨areaIndex (5,6,7),true,(23851/250000)⟩,
    ⟨areaIndex (3,5,7),true,(64863/500000)⟩,
    ⟨areaIndex (2,4,9),true,(907/8000)⟩,
    ⟨areaIndex (4,5,7),true,(4907/31250)⟩,
    ⟨areaIndex (4,5,6),true,(73393/500000)⟩,
    ⟨areaIndex (1,6,8),true,(98093/500000)⟩] ++ state142
theorem checked143 : replayFast facts clauses state142 steps143 = some state143 := by decide +kernel

def steps144 : List Step := [.support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [7,
    1151] ⟨areaIndex (1,3,6),true,(108783/1000000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [34,
    1172] ⟨areaIndex (2,3,4),true,(92929/500000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [29,
    1170] ⟨areaIndex (3,5,6),true,(10651/62500)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [35,
    1171] ⟨areaIndex (2,3,5),true,(45941/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[1247,
    1199,
    24,
    1246,
    52,
    29,
    37],⟨areaIndex (2,6,8),true,(219027/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[1248,
    1200,
    25,
    1247,
    52,
    58,
    9],⟨areaIndex (2,6,9),true,(10929/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[1249,
    1201,
    26,
    1248,
    50,
    15,
    37],⟨areaIndex (3,6,8),true,(108171/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[1250,
    1202,
    27,
    1249,
    50,
    59,
    1177],⟨areaIndex (3,6,9),true,(164879/1000000)⟩⟩]
def state144 : List Endpoint := [⟨areaIndex (3,6,9),true,(164879/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(108171/500000)⟩,
    ⟨areaIndex (2,6,9),true,(10929/62500)⟩,
    ⟨areaIndex (2,6,8),true,(219027/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(45941/250000)⟩,
    ⟨areaIndex (3,5,6),true,(10651/62500)⟩,
    ⟨areaIndex (2,3,4),true,(92929/500000)⟩,
    ⟨areaIndex (1,3,6),true,(108783/1000000)⟩] ++ state143
theorem checked144 : replayFast facts clauses state143 steps144 = some state144 := by decide +kernel

def steps145 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[1251,
    1203,
    28,
    1250,
    47,
    16,
    36],⟨areaIndex (6,7,8),true,(108943/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[1252,
    1204,
    29,
    1251,
    47,
    59,
    27],⟨areaIndex (6,7,9),true,(163797/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[1246,
    1188,
    25,
    1245,
    56,
    8,
    21],⟨areaIndex (3,4,6),true,(195111/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1247,
    1189,
    26,
    1246,
    53,
    35,
    16],⟨areaIndex (4,6,7),true,(4253/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[1239,
    9,
    27,
    1238,
    1253,
    1211,
    46],⟨areaIndex (1,6,7),true,(14473/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[1230,
    1172,
    1220,
    29,
    36,
    32,
    1179],⟨areaIndex (3,7,9),true,(1646/15625)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[1203,
    41,
    21,
    1206,
    1216,
    27,
    36],⟨areaIndex (2,6,7),true,(48579/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[1186,
    1174,
    32,
    1185,
    60,
    1235,
    55],⟨areaIndex (0,5,9),true,(23389/100000)⟩⟩]
def state145 : List Endpoint := [⟨areaIndex (0,5,9),true,(23389/100000)⟩,
    ⟨areaIndex (2,6,7),true,(48579/500000)⟩,
    ⟨areaIndex (3,7,9),true,(1646/15625)⟩,
    ⟨areaIndex (1,6,7),true,(14473/125000)⟩,
    ⟨areaIndex (4,6,7),true,(4253/31250)⟩,
    ⟨areaIndex (3,4,6),true,(195111/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(163797/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(108943/500000)⟩] ++ state144
theorem checked145 : replayFast facts clauses state144 steps145 = some state145 := by decide +kernel

def steps146 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1187,
    1175,
    33,
    1186,
    53,
    52,
    1206],⟨areaIndex (1,5,9),true,(53073/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[1188,
    1176,
    34,
    1187,
    15,
    50],⟨areaIndex (2,4,9),true,(3543/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1189,
    1177,
    35,
    1188,
    14,
    30,
    50],⟨areaIndex (2,5,9),true,(232173/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[1190,
    1178,
    36,
    1189,
    8,
    48],⟨areaIndex (4,6,9),true,(113709/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1191,
    1179,
    37,
    1190,
    17,
    26,
    47],⟨areaIndex (5,6,9),true,(209331/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1192,
    1180,
    38,
    1191,
    24,
    26,
    47],⟨areaIndex (5,7,9),true,(195179/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[1124,
    1175,
    1176,
    1,
    946,
    973,
    47],⟨areaIndex (1,2,9),true,(28189/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[1125,
    1176,
    1177,
    2,
    60,
    22,
    32],⟨areaIndex (1,3,9),true,(30249/200000)⟩⟩]
def state146 : List Endpoint := [⟨areaIndex (1,3,9),true,(30249/200000)⟩,
    ⟨areaIndex (1,2,9),true,(28189/200000)⟩,
    ⟨areaIndex (5,7,9),true,(195179/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(209331/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(113709/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(232173/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(3543/31250)⟩,
    ⟨areaIndex (1,5,9),true,(53073/125000)⟩] ++ state145
theorem checked146 : replayFast facts clauses state145 steps146 = some state146 := by decide +kernel

def steps147 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[1126,
    1177,
    1178,
    3,
    58,
    11,
    32],⟨areaIndex (1,7,9),true,(72559/500000)⟩⟩,
    .regular ⟨.polynomial 38,[1260,
    1236,
    20],⟨areaIndex (0,2,8),true,(405027/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[1261,
    1236,
    20],⟨areaIndex (0,2,9),true,(11277/31250)⟩⟩,
    .regular ⟨.polynomial 40,[47,
    1253,
    16],⟨areaIndex (0,3,4),true,(6257/15625)⟩⟩,
    .regular ⟨.polynomial 41,[43,
    1254,
    25],⟨areaIndex (0,3,5),true,(379217/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[1255,
    1240,
    22],⟨areaIndex (0,3,8),true,(201171/500000)⟩⟩,
    .regular ⟨.polynomial 43,[1256,
    1240,
    22],⟨areaIndex (0,3,9),true,(350879/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[51,
    1243,
    19],⟨areaIndex (0,4,7),true,(341433/1000000)⟩⟩]
def state147 : List Endpoint := [⟨areaIndex (0,4,7),true,(341433/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(350879/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(201171/500000)⟩,
    ⟨areaIndex (0,3,5),true,(379217/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(6257/15625)⟩,
    ⟨areaIndex (0,2,9),true,(11277/31250)⟩,
    ⟨areaIndex (0,2,8),true,(405027/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(72559/500000)⟩] ++ state146
theorem checked147 : replayFast facts clauses state146 steps147 = some state147 := by decide +kernel

def steps148 : List Step := [.regular ⟨.polynomial 45,[1239,
    48,
    1191],⟨areaIndex (0,4,8),true,(187377/500000)⟩⟩,
    .regular ⟨.polynomial 47,[1240,
    17,
    1187],⟨areaIndex (0,5,8),true,(41989/100000)⟩⟩,
    .regular ⟨.polynomial 48,[1246,
    1245,
    25],⟨areaIndex (0,7,8),true,(201943/500000)⟩⟩,
    .regular ⟨.polynomial 49,[1247,
    1245,
    25],⟨areaIndex (0,7,9),true,(349797/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[1228,
    35,
    33],⟨areaIndex (1,3,5),true,(372199/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[1229,
    1232,
    43],⟨areaIndex (1,4,5),true,(166393/500000)⟩⟩,
    .regular ⟨.polynomial 54,[1230,
    25,
    40],⟨areaIndex (1,5,7),true,(76047/250000)⟩⟩,
    .regular ⟨.polynomial 55,[60,
    21,
    1198],⟨areaIndex (2,4,8),true,(153757/500000)⟩⟩]
def state148 : List Endpoint := [⟨areaIndex (2,4,8),true,(153757/500000)⟩,
    ⟨areaIndex (1,5,7),true,(76047/250000)⟩,
    ⟨areaIndex (1,4,5),true,(166393/500000)⟩,
    ⟨areaIndex (1,3,5),true,(372199/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(349797/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(201943/500000)⟩,
    ⟨areaIndex (0,5,8),true,(41989/100000)⟩,
    ⟨areaIndex (0,4,8),true,(187377/500000)⟩] ++ state147
theorem checked148 : replayFast facts clauses state147 steps148 = some state148 := by decide +kernel

def steps149 : List Step := [.regular ⟨.polynomial 56,[61,
    21,
    1194],⟨areaIndex (2,5,8),true,(426311/1000000)⟩⟩,
    .regular ⟨.polynomial 57,[58,
    1211,
    1200],⟨areaIndex (3,4,8),true,(70831/250000)⟩⟩,
    .regular ⟨.polynomial 58,[59,
    52,
    1196],⟨areaIndex (3,5,8),true,(310037/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[1202,
    23,
    1196],⟨areaIndex (4,6,8),true,(299709/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[1203,
    62,
    58],⟨areaIndex (4,7,8),true,(285331/1000000)⟩⟩,
    .regular ⟨.polynomial 61,[1199,
    24,
    1198],⟨areaIndex (5,6,8),true,(395331/1000000)⟩⟩,
    .regular ⟨.polynomial 62,[1200,
    24,
    60],⟨areaIndex (5,7,8),true,(77201/200000)⟩⟩,
    .regular ⟨.polynomial 8,[1291,
    69,
    21,
    1249,
    1280],⟨areaIndex (1,2,8),true,(112079/1000000)⟩⟩]
def state149 : List Endpoint := [⟨areaIndex (1,2,8),true,(112079/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(77201/200000)⟩,
    ⟨areaIndex (5,6,8),true,(395331/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(285331/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(299709/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(310037/1000000)⟩,
    ⟨areaIndex (3,4,8),true,(70831/250000)⟩,
    ⟨areaIndex (2,5,8),true,(426311/1000000)⟩] ++ state148
theorem checked149 : replayFast facts clauses state148 steps149 = some state149 := by decide +kernel

def steps150 : List Step := [.regular ⟨.polynomial 78,[1282,
    67,
    16,
    1231,
    1273],⟨areaIndex (2,4,7),true,(23537/250000)⟩⟩,
    .regular ⟨.polynomial 12,[50,
    1215,
    19,
    1232,
    1230],⟨areaIndex (0,3,7),true,(149109/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[1284,
    1216,
    15,
    1233,
    1275],⟨areaIndex (2,7,8),true,(100541/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[25,
    1210,
    1258,
    11,
    1268],⟨areaIndex (2,8,9),true,(101139/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[24,
    1263,
    1278,
    19,
    1275],⟨areaIndex (0,4,6),true,(56169/500000)⟩⟩,
    .regular ⟨.polynomial 80,[25,
    1219,
    3,
    11,
    1276],⟨areaIndex (3,4,7),true,(6193/50000)⟩⟩,
    .regular ⟨.polynomial 76,[70,
    40,
    18,
    1224,
    1275],⟨areaIndex (4,7,9),true,(94507/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[24,
    1214,
    1262,
    1225,
    1202],⟨areaIndex (0,4,9),true,(37751/200000)⟩⟩]
def state150 : List Endpoint := [⟨areaIndex (0,4,9),true,(37751/200000)⟩,
    ⟨areaIndex (4,7,9),true,(94507/1000000)⟩,
    ⟨areaIndex (3,4,7),true,(6193/50000)⟩,
    ⟨areaIndex (0,4,6),true,(56169/500000)⟩,
    ⟨areaIndex (2,8,9),true,(101139/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(100541/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(149109/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(23537/250000)⟩] ++ state149
theorem checked150 : replayFast facts clauses state149 steps150 = some state150 := by decide +kernel

def steps151 : List Step := [.regular ⟨.polynomial 63,[27,
    1267,
    1282,
    22,
    1279],⟨areaIndex (0,5,6),true,(57901/500000)⟩⟩,
    .regular ⟨.polynomial 19,[22,
    1216,
    1264,
    12,
    1274],⟨areaIndex (7,8,9),true,(24457/250000)⟩⟩,
    .regular ⟨.polynomial 77,[982,
    1241,
    1260,
    54,
    1263],⟨areaIndex (2,5,7),true,(55293/500000)⟩⟩,
    .regular ⟨.polynomial 72,[983,
    1223,
    21,
    18,
    1248],⟨areaIndex (2,4,5),true,(85109/500000)⟩⟩,
    .regular ⟨.polynomial 22,[60,
    1224,
    22,
    18,
    1253],⟨areaIndex (3,4,5),true,(78733/500000)⟩⟩,
    .regular ⟨.polynomial 64,[37,
    1224,
    44,
    1231,
    110],⟨areaIndex (1,4,9),true,(140101/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[38,
    1225,
    45,
    1232,
    113],⟨areaIndex (3,5,9),true,(59857/500000)⟩⟩,
    .regular ⟨.polynomial 81,[26,
    1229,
    1262,
    20,
    1232],⟨areaIndex (1,3,8),true,(117771/1000000)⟩⟩]
def state151 : List Endpoint := [⟨areaIndex (1,3,8),true,(117771/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(59857/500000)⟩,
    ⟨areaIndex (1,4,9),true,(140101/1000000)⟩,
    ⟨areaIndex (3,4,5),true,(78733/500000)⟩,
    ⟨areaIndex (2,4,5),true,(85109/500000)⟩,
    ⟨areaIndex (2,5,7),true,(55293/500000)⟩,
    ⟨areaIndex (7,8,9),true,(24457/250000)⟩,
    ⟨areaIndex (0,5,6),true,(57901/500000)⟩] ++ state150
theorem checked151 : replayFast facts clauses state150 steps151 = some state151 := by decide +kernel

def steps152 : List Step := [.regular ⟨.polynomial 66,[1263,
    17,
    25,
    1230,
    1233],⟨areaIndex (1,7,8),true,(23829/200000)⟩⟩,
    .regular ⟨.polynomial 67,[1260,
    19,
    1257,
    21,
    1214],⟨areaIndex (1,6,8),true,(49047/250000)⟩⟩,
    .regular ⟨.polynomial 67,[1261,
    20,
    1258,
    22,
    130],⟨areaIndex (4,5,6),true,(146787/1000000)⟩⟩,
    .regular ⟨.polynomial 73,[29,
    20,
    28,
    1231,
    1256],⟨areaIndex (4,5,7),true,(19629/125000)⟩⟩,
    .regular ⟨.polynomial 27,[66,
    1227,
    28,
    1238,
    1239],⟨areaIndex (2,4,9),true,(113377/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[65,
    1235,
    1252,
    26,
    1250],⟨areaIndex (3,5,7),true,(129731/1000000)⟩⟩,
    .regular ⟨.polynomial 79,[1248,
    61,
    55,
    24,
    133],⟨areaIndex (5,6,7),true,(95407/1000000)⟩⟩,
    .regular ⟨.polynomial 82,[60,
    1230,
    1241,
    27,
    1242],⟨areaIndex (4,6,9),true,(11371/100000)⟩⟩]
def state152 : List Endpoint := [⟨areaIndex (4,6,9),true,(11371/100000)⟩,
    ⟨areaIndex (5,6,7),true,(95407/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(129731/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(113377/1000000)⟩,
    ⟨areaIndex (4,5,7),true,(19629/125000)⟩,
    ⟨areaIndex (4,5,6),true,(146787/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(49047/250000)⟩,
    ⟨areaIndex (1,7,8),true,(23829/200000)⟩] ++ state151
theorem checked152 : replayFast facts clauses state151 steps152 = some state152 := by decide +kernel

def steps153 : List Step := [.support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [45,
    1293] ⟨areaIndex (0,2,3),true,(82611/500000)⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [7,
    1224] ⟨areaIndex (1,3,6),true,(6799/62500)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [34,
    1245] ⟨areaIndex (2,3,4),true,(185861/1000000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [29,
    1243] ⟨areaIndex (3,5,6),true,(170417/1000000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [35,
    1244] ⟨areaIndex (2,3,5),true,(45943/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[1320,
    1272,
    24,
    1319,
    51,
    29,
    37],⟨areaIndex (2,6,8),true,(21903/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[1321,
    1273,
    25,
    1320,
    51,
    55,
    9],⟨areaIndex (2,6,9),true,(87433/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[1322,
    1274,
    26,
    1321,
    49,
    15,
    37],⟨areaIndex (3,6,8),true,(27043/125000)⟩⟩]
def state153 : List Endpoint := [⟨areaIndex (3,6,8),true,(27043/125000)⟩,
    ⟨areaIndex (2,6,9),true,(87433/500000)⟩,
    ⟨areaIndex (2,6,8),true,(21903/100000)⟩,
    ⟨areaIndex (2,3,5),true,(45943/250000)⟩,
    ⟨areaIndex (3,5,6),true,(170417/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(185861/1000000)⟩,
    ⟨areaIndex (1,3,6),true,(6799/62500)⟩,
    ⟨areaIndex (0,2,3),true,(82611/500000)⟩] ++ state152
theorem checked153 : replayFast facts clauses state152 steps153 = some state153 := by decide +kernel

def steps154 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[1323,
    1275,
    27,
    1322,
    49,
    56,
    1250],⟨areaIndex (3,6,9),true,(2061/12500)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[1324,
    1276,
    28,
    1323,
    46,
    16,
    36],⟨areaIndex (6,7,8),true,(217893/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[1325,
    1277,
    29,
    1324,
    46,
    57,
    27],⟨areaIndex (6,7,9),true,(163801/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[1319,
    1261,
    26,
    1318,
    55,
    8,
    22],⟨areaIndex (3,4,6),true,(195113/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1320,
    1262,
    27,
    1319,
    52,
    35,
    16],⟨areaIndex (4,6,7),true,(136101/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[1312,
    9,
    28,
    1311,
    1326,
    1284,
    46],⟨areaIndex (1,6,7),true,(23157/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[1275,
    40,
    20,
    1278,
    1288,
    27,
    35],⟨areaIndex (2,6,7),true,(97159/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[1258,
    1246,
    104,
    1257,
    58,
    1307,
    53],⟨areaIndex (0,5,9),true,(58473/250000)⟩⟩]
def state154 : List Endpoint := [⟨areaIndex (0,5,9),true,(58473/250000)⟩,
    ⟨areaIndex (2,6,7),true,(97159/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(23157/200000)⟩,
    ⟨areaIndex (4,6,7),true,(136101/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(195113/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(163801/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(217893/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(2061/12500)⟩] ++ state153
theorem checked154 : replayFast facts clauses state153 steps154 = some state154 := by decide +kernel

def steps155 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1259,
    1247,
    105,
    1258,
    51,
    50,
    1278],⟨areaIndex (1,5,9),true,(212293/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[1260,
    1248,
    106,
    1259,
    14,
    49],⟨areaIndex (2,4,9),true,(56689/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1261,
    1249,
    107,
    1260,
    13,
    30,
    49],⟨areaIndex (2,5,9),true,(232183/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1262,
    1250,
    108,
    1261,
    15,
    24,
    45],⟨areaIndex (5,6,9),true,(52333/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1263,
    1251,
    109,
    1262,
    22,
    24,
    45],⟨areaIndex (5,7,9),true,(48797/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[1195,
    1246,
    1247,
    1,
    1017,
    1044,
    45],⟨areaIndex (1,2,9),true,(70473/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[1196,
    1247,
    1248,
    2,
    57,
    20,
    30],⟨areaIndex (1,3,9),true,(75623/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,4,false⟩,[1197,
    1248,
    1249,
    3,
    57,
    1290,
    1288],⟨areaIndex (1,4,9),false,(44733/100000)⟩⟩]
def state155 : List Endpoint := [⟨areaIndex (1,4,9),false,(44733/100000)⟩,
    ⟨areaIndex (1,3,9),true,(75623/500000)⟩,
    ⟨areaIndex (1,2,9),true,(70473/500000)⟩,
    ⟨areaIndex (5,7,9),true,(48797/250000)⟩,
    ⟨areaIndex (5,6,9),true,(52333/250000)⟩,
    ⟨areaIndex (2,5,9),true,(232183/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(56689/500000)⟩,
    ⟨areaIndex (1,5,9),true,(212293/500000)⟩] ++ state154
theorem checked155 : replayFast facts clauses state154 steps155 = some state155 := by decide +kernel

def steps156 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[1198,
    1249,
    1250,
    4,
    57,
    10,
    31],⟨areaIndex (1,7,9),true,(145121/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[1332,
    1308,
    19],⟨areaIndex (0,2,8),true,(40503/100000)⟩⟩,
    .regular ⟨.polynomial 39,[1333,
    1308,
    19],⟨areaIndex (0,2,9),true,(180433/500000)⟩⟩,
    .regular ⟨.polynomial 40,[46,
    1325,
    15],⟨areaIndex (0,3,4),true,(400451/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[43,
    1326,
    24],⟨areaIndex (0,3,5),true,(379219/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[1327,
    1312,
    21],⟨areaIndex (0,3,8),true,(50293/125000)⟩⟩,
    .regular ⟨.polynomial 43,[1328,
    1312,
    21],⟨areaIndex (0,3,9),true,(2193/6250)⟩⟩,
    .regular ⟨.polynomial 44,[50,
    1315,
    18],⟨areaIndex (0,4,7),true,(341439/1000000)⟩⟩]
def state156 : List Endpoint := [⟨areaIndex (0,4,7),true,(341439/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(2193/6250)⟩,
    ⟨areaIndex (0,3,8),true,(50293/125000)⟩,
    ⟨areaIndex (0,3,5),true,(379219/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(400451/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(180433/500000)⟩,
    ⟨areaIndex (0,2,8),true,(40503/100000)⟩,
    ⟨areaIndex (1,7,9),true,(145121/1000000)⟩] ++ state155
theorem checked156 : replayFast facts clauses state155 steps156 = some state156 := by decide +kernel

def steps157 : List Step := [.regular ⟨.polynomial 45,[1311,
    48,
    1263],⟨areaIndex (0,4,8),true,(74951/200000)⟩⟩,
    .regular ⟨.polynomial 47,[1312,
    17,
    1259],⟨areaIndex (0,5,8),true,(104973/250000)⟩⟩,
    .regular ⟨.polynomial 48,[1318,
    1317,
    24],⟨areaIndex (0,7,8),true,(403893/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[1319,
    1317,
    24],⟨areaIndex (0,7,9),true,(349801/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[1300,
    34,
    32],⟨areaIndex (1,3,5),true,(372201/1000000)⟩⟩,
    .regular ⟨.polynomial 52,[1301,
    1304,
    42],⟨areaIndex (1,4,5),true,(332787/1000000)⟩⟩,
    .regular ⟨.polynomial 53,[193,
    48,
    1269],⟨areaIndex (1,4,8),true,(366193/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[1303,
    25,
    40],⟨areaIndex (1,5,7),true,(4753/15625)⟩⟩]
def state157 : List Endpoint := [⟨areaIndex (1,5,7),true,(4753/15625)⟩,
    ⟨areaIndex (1,4,8),true,(366193/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(332787/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(372201/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(349801/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(403893/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(104973/250000)⟩,
    ⟨areaIndex (0,4,8),true,(74951/200000)⟩] ++ state156
theorem checked157 : replayFast facts clauses state156 steps157 = some state157 := by decide +kernel

def steps158 : List Step := [.regular ⟨.polynomial 55,[60,
    22,
    1271],⟨areaIndex (2,4,8),true,(307517/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[61,
    22,
    1267],⟨areaIndex (2,5,8),true,(213161/500000)⟩⟩,
    .regular ⟨.polynomial 58,[131,
    51,
    1268],⟨areaIndex (3,5,8),true,(155019/500000)⟩⟩,
    .regular ⟨.polynomial 59,[1274,
    43,
    1268],⟨areaIndex (4,6,8),true,(29971/100000)⟩⟩,
    .regular ⟨.polynomial 60,[1275,
    61,
    58],⟨areaIndex (4,7,8),true,(57067/200000)⟩⟩,
    .regular ⟨.polynomial 61,[1271,
    25,
    1270],⟨areaIndex (5,6,8),true,(98833/250000)⟩⟩,
    .regular ⟨.polynomial 62,[1272,
    25,
    60],⟨areaIndex (5,7,8),true,(12063/31250)⟩⟩,
    .regular ⟨.polynomial 8,[1363,
    68,
    21,
    1321,
    1352],⟨areaIndex (1,2,8),true,(1401/12500)⟩⟩]
def state158 : List Endpoint := [⟨areaIndex (1,2,8),true,(1401/12500)⟩,
    ⟨areaIndex (5,7,8),true,(12063/31250)⟩,
    ⟨areaIndex (5,6,8),true,(98833/250000)⟩,
    ⟨areaIndex (4,7,8),true,(57067/200000)⟩,
    ⟨areaIndex (4,6,8),true,(29971/100000)⟩,
    ⟨areaIndex (3,5,8),true,(155019/500000)⟩,
    ⟨areaIndex (2,5,8),true,(213161/500000)⟩,
    ⟨areaIndex (2,4,8),true,(307517/1000000)⟩] ++ state157
theorem checked158 : replayFast facts clauses state157 steps158 = some state158 := by decide +kernel

def steps159 : List Step := [.regular ⟨.polynomial 78,[1354,
    66,
    16,
    1303,
    1345],⟨areaIndex (2,4,7),true,(94149/1000000)⟩⟩,
    .regular ⟨.polynomial 12,[48,
    1287,
    19,
    1304,
    1302],⟨areaIndex (0,3,7),true,(14911/100000)⟩⟩,
    .regular ⟨.polynomial 13,[1356,
    1288,
    15,
    1305,
    1347],⟨areaIndex (2,7,8),true,(50271/500000)⟩⟩,
    .regular ⟨.polynomial 14,[25,
    1282,
    1330,
    10,
    1340],⟨areaIndex (2,8,9),true,(5057/50000)⟩⟩,
    .regular ⟨.polynomial 16,[24,
    1335,
    1350,
    19,
    1347],⟨areaIndex (0,4,6),true,(112339/1000000)⟩⟩,
    .regular ⟨.polynomial 80,[25,
    1291,
    3,
    83,
    1348],⟨areaIndex (3,4,7),true,(123861/1000000)⟩⟩,
    .regular ⟨.polynomial 76,[70,
    112,
    18,
    1296,
    1347],⟨areaIndex (4,7,9),true,(23627/250000)⟩⟩,
    .regular ⟨.polynomial 17,[25,
    1286,
    1334,
    85,
    1344],⟨areaIndex (3,8,9),true,(3893/40000)⟩⟩]
def state159 : List Endpoint := [⟨areaIndex (3,8,9),true,(3893/40000)⟩,
    ⟨areaIndex (4,7,9),true,(23627/250000)⟩,
    ⟨areaIndex (3,4,7),true,(123861/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(112339/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(5057/50000)⟩,
    ⟨areaIndex (2,7,8),true,(50271/500000)⟩,
    ⟨areaIndex (0,3,7),true,(14911/100000)⟩,
    ⟨areaIndex (2,4,7),true,(94149/1000000)⟩] ++ state158
theorem checked159 : replayFast facts clauses state158 steps159 = some state159 := by decide +kernel

def steps160 : List Step := [.regular ⟨.polynomial 18,[25,
    1287,
    1335,
    1298,
    1275],⟨areaIndex (0,4,9),true,(47189/250000)⟩⟩,
    .regular ⟨.polynomial 63,[28,
    1340,
    1355,
    23,
    1352],⟨areaIndex (0,5,6),true,(115803/1000000)⟩⟩,
    .regular ⟨.polynomial 19,[23,
    1289,
    1337,
    13,
    1347],⟨areaIndex (7,8,9),true,(9783/100000)⟩⟩,
    .regular ⟨.polynomial 72,[1055,
    1295,
    21,
    17,
    1320],⟨areaIndex (2,4,5),true,(85111/500000)⟩⟩,
    .regular ⟨.polynomial 64,[37,
    1295,
    43,
    1302,
    36],⟨areaIndex (3,5,9),true,(23943/200000)⟩⟩,
    .regular ⟨.polynomial 81,[24,
    1299,
    1332,
    18,
    1302],⟨areaIndex (1,3,8),true,(29443/250000)⟩⟩,
    .regular ⟨.polynomial 66,[1333,
    15,
    22,
    1300,
    1303],⟨areaIndex (1,7,8),true,(119147/1000000)⟩⟩,
    .regular ⟨.polynomial 73,[25,
    16,
    23,
    1299,
    1324],⟨areaIndex (4,5,7),true,(39259/250000)⟩⟩]
def state160 : List Endpoint := [⟨areaIndex (4,5,7),true,(39259/250000)⟩,
    ⟨areaIndex (1,7,8),true,(119147/1000000)⟩,
    ⟨areaIndex (1,3,8),true,(29443/250000)⟩,
    ⟨areaIndex (3,5,9),true,(23943/200000)⟩,
    ⟨areaIndex (2,4,5),true,(85111/500000)⟩,
    ⟨areaIndex (7,8,9),true,(9783/100000)⟩,
    ⟨areaIndex (0,5,6),true,(115803/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(47189/250000)⟩] ++ state159
theorem checked160 : replayFast facts clauses state159 steps160 = some state160 := by decide +kernel

def steps161 : List Step := [.regular ⟨.polynomial 28,[59,
    1302,
    1319,
    21,
    1317],⟨areaIndex (3,5,7),true,(129733/1000000)⟩⟩,
    .regular ⟨.polynomial 79,[1315,
    55,
    50,
    19,
    200],⟨areaIndex (5,6,7),true,(95409/1000000)⟩⟩,
    .support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [39,
    1359] ⟨areaIndex (0,2,3),true,(165223/1000000)⟩,
    .support 30 ⟨areaIndex (1,4,8),areaIndex (3,4,8),areaIndex (1,3,4),(1023/1000)⟩ [28,
    1310] ⟨areaIndex (1,3,4),true,(221327/1000000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [27,
    1311] ⟨areaIndex (2,3,4),true,(185863/1000000)⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [23,
    1309] ⟨areaIndex (3,5,6),true,(85209/500000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [28,
    1310] ⟨areaIndex (2,3,5),true,(183777/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[1386,
    1338,
    18,
    1385,
    45,
    23,
    30],⟨areaIndex (2,6,8),true,(27379/125000)⟩⟩]
def state161 : List Endpoint := [⟨areaIndex (2,6,8),true,(27379/125000)⟩,
    ⟨areaIndex (2,3,5),true,(183777/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(85209/500000)⟩,
    ⟨areaIndex (2,3,4),true,(185863/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(221327/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(165223/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(95409/1000000)⟩,
    ⟨areaIndex (3,5,7),true,(129733/1000000)⟩] ++ state160
theorem checked161 : replayFast facts clauses state160 steps161 = some state161 := by decide +kernel

def steps162 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[1387,
    1339,
    19,
    1386,
    45,
    50,
    54],⟨areaIndex (2,6,9),true,(43717/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[1388,
    1340,
    20,
    1387,
    43,
    11,
    103],⟨areaIndex (3,6,8),true,(43269/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[1389,
    1341,
    21,
    1388,
    43,
    51,
    1316],⟨areaIndex (3,6,9),true,(164881/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[1390,
    1342,
    22,
    1389,
    40,
    12,
    30],⟨areaIndex (6,7,8),true,(217897/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[1391,
    1343,
    23,
    1390,
    40,
    51,
    21],⟨areaIndex (6,7,9),true,(163803/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[1385,
    1327,
    19,
    1384,
    49,
    8,
    88],⟨areaIndex (3,4,6),true,(97557/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1386,
    1328,
    20,
    1385,
    46,
    29,
    14],⟨areaIndex (4,6,7),true,(136103/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[1322,
    1310,
    23,
    1321,
    50,
    1371,
    45],⟨areaIndex (0,5,9),true,(233893/1000000)⟩⟩]
def state162 : List Endpoint := [⟨areaIndex (0,5,9),true,(233893/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(136103/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(97557/500000)⟩,
    ⟨areaIndex (6,7,9),true,(163803/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(217897/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(164881/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(43269/200000)⟩,
    ⟨areaIndex (2,6,9),true,(43717/250000)⟩] ++ state161
theorem checked162 : replayFast facts clauses state161 steps162 = some state162 := by decide +kernel

def steps163 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1323,
    1311,
    24,
    1322,
    43,
    42,
    1342],⟨areaIndex (1,5,9),true,(424587/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,4,true⟩,[1324,
    1312,
    25,
    1323,
    12,
    40],⟨areaIndex (2,4,9),true,(113379/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1325,
    1313,
    26,
    1324,
    11,
    22,
    40],⟨areaIndex (2,5,9),true,(58047/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1326,
    1314,
    27,
    1325,
    13,
    88,
    37],⟨areaIndex (5,6,9),true,(209333/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1327,
    1315,
    28,
    1326,
    19,
    20,
    37],⟨areaIndex (5,7,9),true,(195193/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[1259,
    1310,
    1311,
    1,
    1081,
    1108,
    37],⟨areaIndex (1,2,9),true,(140947/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[1260,
    1311,
    1312,
    2,
    49,
    84,
    24],⟨areaIndex (1,3,9),true,(151247/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[1261,
    1312,
    1313,
    3,
    47,
    73,
    24],⟨areaIndex (1,7,9),true,(145123/1000000)⟩⟩]
def state163 : List Endpoint := [⟨areaIndex (1,7,9),true,(145123/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(151247/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(140947/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(195193/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(209333/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(58047/250000)⟩,
    ⟨areaIndex (2,4,9),true,(113379/1000000)⟩,
    ⟨areaIndex (1,5,9),true,(424587/1000000)⟩] ++ state162
theorem checked163 : replayFast facts clauses state162 steps163 = some state163 := by decide +kernel

def steps164 : List Step := [.regular ⟨.polynomial 83,[35,
    1402,
    1355],⟨areaIndex (0,1,4),true,(298339/1000000)⟩⟩,
    .regular ⟨.polynomial 38,[1396,
    1372,
    17],⟨areaIndex (0,2,8),true,(50629/125000)⟩⟩,
    .regular ⟨.polynomial 39,[1397,
    1372,
    17],⟨areaIndex (0,2,9),true,(90217/250000)⟩⟩,
    .regular ⟨.polynomial 40,[38,
    1389,
    13],⟨areaIndex (0,3,4),true,(400453/1000000)⟩⟩,
    .regular ⟨.polynomial 41,[34,
    1390,
    22],⟨areaIndex (0,3,5),true,(379221/1000000)⟩⟩,
    .regular ⟨.polynomial 42,[1391,
    1376,
    19],⟨areaIndex (0,3,8),true,(80469/200000)⟩⟩,
    .regular ⟨.polynomial 43,[1392,
    1376,
    19],⟨areaIndex (0,3,9),true,(350881/1000000)⟩⟩,
    .regular ⟨.polynomial 44,[42,
    1379,
    16],⟨areaIndex (0,4,7),true,(170721/500000)⟩⟩]
def state164 : List Endpoint := [⟨areaIndex (0,4,7),true,(170721/500000)⟩,
    ⟨areaIndex (0,3,9),true,(350881/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(80469/200000)⟩,
    ⟨areaIndex (0,3,5),true,(379221/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(400453/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(90217/250000)⟩,
    ⟨areaIndex (0,2,8),true,(50629/125000)⟩,
    ⟨areaIndex (0,1,4),true,(298339/1000000)⟩] ++ state163
theorem checked164 : replayFast facts clauses state163 steps164 = some state164 := by decide +kernel

def steps165 : List Step := [.regular ⟨.polynomial 45,[1375,
    39,
    1327],⟨areaIndex (0,4,8),true,(93689/250000)⟩⟩,
    .regular ⟨.polynomial 47,[1376,
    17,
    1323],⟨areaIndex (0,5,8),true,(419893/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[1382,
    1381,
    22],⟨areaIndex (0,7,8),true,(403897/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[1383,
    1381,
    22],⟨areaIndex (0,7,9),true,(349803/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[1364,
    86,
    34],⟨areaIndex (1,5,7),true,(152097/500000)⟩⟩,
    .regular ⟨.polynomial 55,[49,
    19,
    1332],⟨areaIndex (2,4,8),true,(307519/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[50,
    19,
    1328],⟨areaIndex (2,5,8),true,(53291/125000)⟩⟩,
    .regular ⟨.polynomial 57,[47,
    1345,
    1334],⟨areaIndex (3,4,8),true,(11333/40000)⟩⟩]
def state165 : List Endpoint := [⟨areaIndex (3,4,8),true,(11333/40000)⟩,
    ⟨areaIndex (2,5,8),true,(53291/125000)⟩,
    ⟨areaIndex (2,4,8),true,(307519/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(152097/500000)⟩,
    ⟨areaIndex (0,7,9),true,(349803/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(403897/1000000)⟩,
    ⟨areaIndex (0,5,8),true,(419893/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(93689/250000)⟩] ++ state164
theorem checked165 : replayFast facts clauses state164 steps165 = some state165 := by decide +kernel

def steps166 : List Step := [.regular ⟨.polynomial 58,[48,
    43,
    1330],⟨areaIndex (3,5,8),true,(7751/25000)⟩⟩,
    .regular ⟨.polynomial 60,[1336,
    50,
    46],⟨areaIndex (4,7,8),true,(142669/500000)⟩⟩,
    .regular ⟨.polynomial 61,[1332,
    22,
    1331],⟨areaIndex (5,6,8),true,(395333/1000000)⟩⟩,
    .regular ⟨.polynomial 62,[1333,
    22,
    48],⟨areaIndex (5,7,8),true,(386023/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[1424,
    57,
    18,
    1382,
    1413],⟨areaIndex (1,2,8),true,(112081/1000000)⟩⟩,
    .regular ⟨.polynomial 78,[1415,
    55,
    13,
    1364,
    1406],⟨areaIndex (2,4,7),true,(1883/20000)⟩⟩,
    .regular ⟨.polynomial 12,[43,
    1348,
    16,
    1365,
    1363],⟨areaIndex (0,3,7),true,(149111/1000000)⟩⟩,
    .regular ⟨.polynomial 80,[19,
    1349,
    0,
    7,
    1406],⟨areaIndex (3,4,7),true,(61931/500000)⟩⟩]
def state166 : List Endpoint := [⟨areaIndex (3,4,7),true,(61931/500000)⟩,
    ⟨areaIndex (0,3,7),true,(149111/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(1883/20000)⟩,
    ⟨areaIndex (1,2,8),true,(112081/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(386023/1000000)⟩,
    ⟨areaIndex (5,6,8),true,(395333/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(142669/500000)⟩,
    ⟨areaIndex (3,5,8),true,(7751/25000)⟩] ++ state165
theorem checked166 : replayFast facts clauses state165 steps166 = some state166 := by decide +kernel

def steps167 : List Step := [.regular ⟨.polynomial 19,[13,
    1343,
    1391,
    6,
    1401],⟨areaIndex (7,8,9),true,(97831/1000000)⟩⟩,
    .regular ⟨.polynomial 72,[1109,
    1349,
    75,
    10,
    1374],⟨areaIndex (2,4,5),true,(10639/62500)⟩⟩,
    .regular ⟨.polynomial 22,[46,
    1350,
    76,
    10,
    1379],⟨areaIndex (3,4,5),true,(157467/1000000)⟩⟩,
    .regular ⟨.polynomial 64,[28,
    1350,
    34,
    1357,
    91],⟨areaIndex (3,5,9),true,(29929/250000)⟩⟩,
    .regular ⟨.polynomial 66,[1387,
    8,
    15,
    1354,
    1357],⟨areaIndex (1,7,8),true,(119149/1000000)⟩⟩,
    .regular ⟨.polynomial 67,[1384,
    10,
    1381,
    73,
    1338],⟨areaIndex (1,6,8),true,(196189/1000000)⟩⟩,
    .regular ⟨.polynomial 73,[80,
    10,
    17,
    1354,
    1379],⟨areaIndex (4,5,7),true,(157039/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[48,
    1357,
    1374,
    14,
    1372],⟨areaIndex (3,5,7),true,(25947/200000)⟩⟩]
def state167 : List Endpoint := [⟨areaIndex (3,5,7),true,(25947/200000)⟩,
    ⟨areaIndex (4,5,7),true,(157039/1000000)⟩,
    ⟨areaIndex (1,6,8),true,(196189/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(119149/1000000)⟩,
    ⟨areaIndex (3,5,9),true,(29929/250000)⟩,
    ⟨areaIndex (3,4,5),true,(157467/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(10639/62500)⟩,
    ⟨areaIndex (7,8,9),true,(97831/1000000)⟩] ++ state166
theorem checked167 : replayFast facts clauses state166 steps167 = some state167 := by decide +kernel

def steps168 : List Step := [.regular ⟨.polynomial 79,[1370,
    44,
    105,
    13,
    255],⟨areaIndex (5,6,7),true,(9541/100000)⟩⟩,
    .support 32 ⟨areaIndex (1,6,8),areaIndex (3,6,8),areaIndex (1,3,6),(1023/1000)⟩ [3,
    1344] ⟨areaIndex (1,3,6),true,(21757/200000)⟩,
    .support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [20,
    1365] ⟨areaIndex (2,3,4),true,(23233/125000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [20,
    1363] ⟨areaIndex (2,3,5),true,(183779/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[1439,
    1391,
    71,
    1438,
    34,
    15,
    22],⟨areaIndex (2,6,8),true,(219033/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[1440,
    1392,
    72,
    1439,
    34,
    39,
    43],⟨areaIndex (2,6,9),true,(174869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[1441,
    1393,
    73,
    1440,
    27,
    9,
    20],⟨areaIndex (6,7,8),true,(2179/10000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[1442,
    1394,
    74,
    1441,
    27,
    39,
    72],⟨areaIndex (6,7,9),true,(40951/250000)⟩⟩]
def state168 : List Endpoint := [⟨areaIndex (6,7,9),true,(40951/250000)⟩,
    ⟨areaIndex (6,7,8),true,(2179/10000)⟩,
    ⟨areaIndex (2,6,9),true,(174869/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(219033/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(183779/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(23233/125000)⟩,
    ⟨areaIndex (1,3,6),true,(21757/200000)⟩,
    ⟨areaIndex (5,6,7),true,(9541/100000)⟩] ++ state167
theorem checked168 : replayFast facts clauses state167 steps168 = some state168 := by decide +kernel

def steps169 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[1436,
    1378,
    70,
    1435,
    36,
    5,
    13],⟨areaIndex (3,4,6),true,(39023/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1437,
    1379,
    71,
    1436,
    33,
    19,
    10],⟨areaIndex (4,6,7),true,(17013/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,8,4),9,3,7,true⟩,[1419,
    1361,
    1409,
    73,
    19,
    18,
    1368],⟨areaIndex (3,7,9),true,(21069/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,5,true⟩,[1374,
    1362,
    75,
    1373,
    38,
    1423,
    33],⟨areaIndex (0,5,9),true,(116947/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[1375,
    1363,
    76,
    1374,
    10,
    1399,
    14],⟨areaIndex (1,6,9),true,(6017/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1376,
    1364,
    77,
    1375,
    9,
    19,
    30],⟨areaIndex (2,5,9),true,(232191/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,4,6,false⟩,[1377,
    1365,
    78,
    1376,
    5,
    90],⟨areaIndex (4,6,9),true,(113711/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1378,
    1366,
    79,
    1377,
    15,
    16,
    27],⟨areaIndex (5,7,9),true,(48799/250000)⟩⟩]
def state169 : List Endpoint := [⟨areaIndex (5,7,9),true,(48799/250000)⟩,
    ⟨areaIndex (4,6,9),true,(113711/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(232191/1000000)⟩,
    ⟨areaIndex (1,6,9),true,(6017/50000)⟩,
    ⟨areaIndex (0,5,9),true,(116947/500000)⟩,
    ⟨areaIndex (3,7,9),true,(21069/200000)⟩,
    ⟨areaIndex (4,6,7),true,(17013/125000)⟩,
    ⟨areaIndex (3,4,6),true,(39023/200000)⟩] ++ state168
theorem checked169 : replayFast facts clauses state168 steps169 = some state169 := by decide +kernel

def steps170 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[1310,
    1361,
    1362,
    52,
    35,
    122,
    19],⟨areaIndex (1,7,9),true,(36281/250000)⟩⟩,
    .regular ⟨.polynomial 84,[1451,
    1419,
    4],⟨areaIndex (0,1,9),true,(15317/50000)⟩⟩,
    .regular ⟨.polynomial 38,[1445,
    1421,
    13],⟨areaIndex (0,2,8),true,(405033/1000000)⟩⟩,
    .regular ⟨.polynomial 39,[1446,
    1421,
    13],⟨areaIndex (0,2,9),true,(360869/1000000)⟩⟩,
    .regular ⟨.polynomial 40,[87,
    1438,
    11],⟨areaIndex (0,3,4),true,(200227/500000)⟩⟩,
    .regular ⟨.polynomial 44,[88,
    1425,
    11],⟨areaIndex (0,4,7),true,(341443/1000000)⟩⟩,
    .regular ⟨.polynomial 47,[1421,
    10,
    1368],⟨areaIndex (0,5,8),true,(209947/500000)⟩⟩,
    .regular ⟨.polynomial 48,[1427,
    1426,
    16],⟨areaIndex (0,7,8),true,(4039/10000)⟩⟩]
def state170 : List Endpoint := [⟨areaIndex (0,7,8),true,(4039/10000)⟩,
    ⟨areaIndex (0,5,8),true,(209947/500000)⟩,
    ⟨areaIndex (0,4,7),true,(341443/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(200227/500000)⟩,
    ⟨areaIndex (0,2,9),true,(360869/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(405033/1000000)⟩,
    ⟨areaIndex (0,1,9),true,(15317/50000)⟩,
    ⟨areaIndex (1,7,9),true,(36281/250000)⟩] ++ state169
theorem checked170 : replayFast facts clauses state169 steps170 = some state170 := by decide +kernel

def steps171 : List Step := [.regular ⟨.polynomial 49,[1428,
    1426,
    16],⟨areaIndex (0,7,9),true,(87451/250000)⟩⟩,
    .regular ⟨.polynomial 51,[1409,
    23,
    75],⟨areaIndex (1,3,5),true,(372203/1000000)⟩⟩,
    .regular ⟨.polynomial 54,[1410,
    132,
    25],⟨areaIndex (1,5,7),true,(60839/200000)⟩⟩,
    .regular ⟨.polynomial 56,[95,
    13,
    1373],⟨areaIndex (2,5,8),true,(426331/1000000)⟩⟩,
    .regular ⟨.polynomial 58,[92,
    32,
    1374],⟨areaIndex (3,5,8),true,(310041/1000000)⟩⟩,
    .regular ⟨.polynomial 59,[1380,
    14,
    1374],⟨areaIndex (4,6,8),true,(299711/1000000)⟩⟩,
    .regular ⟨.polynomial 60,[1381,
    95,
    37],⟨areaIndex (4,7,8),true,(285339/1000000)⟩⟩,
    .regular ⟨.polynomial 62,[1377,
    15,
    38],⟨areaIndex (5,7,8),true,(386027/1000000)⟩⟩]
def state171 : List Endpoint := [⟨areaIndex (5,7,8),true,(386027/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(285339/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(299711/1000000)⟩,
    ⟨areaIndex (3,5,8),true,(310041/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(426331/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(60839/200000)⟩,
    ⟨areaIndex (1,3,5),true,(372203/1000000)⟩,
    ⟨areaIndex (0,7,9),true,(87451/250000)⟩] ++ state170
theorem checked171 : replayFast facts clauses state170 steps171 = some state171 := by decide +kernel

def steps172 : List Step := [.regular ⟨.polynomial 78,[1458,
    40,
    10,
    1407,
    1449],⟨areaIndex (2,4,7),true,(94151/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[1459,
    1391,
    9,
    1408,
    1450],⟨areaIndex (2,7,8),true,(1571/15625)⟩⟩,
    .regular ⟨.polynomial 14,[15,
    1385,
    1433,
    52,
    1443],⟨areaIndex (2,8,9),true,(101141/1000000)⟩⟩,
    .regular ⟨.polynomial 76,[98,
    24,
    10,
    1397,
    1448],⟨areaIndex (4,7,9),true,(94509/1000000)⟩⟩,
    .regular ⟨.polynomial 63,[63,
    1439,
    1454,
    13,
    1451],⟨areaIndex (0,5,6),true,(28951/250000)⟩⟩,
    .regular ⟨.polynomial 72,[1153,
    1393,
    119,
    9,
    1418],⟨areaIndex (2,4,5),true,(6809/40000)⟩⟩,
    .regular ⟨.polynomial 81,[12,
    1396,
    1429,
    9,
    1399],⟨areaIndex (1,3,8),true,(117773/1000000)⟩⟩,
    .regular ⟨.polynomial 66,[1430,
    7,
    12,
    1397,
    1400],⟨areaIndex (1,7,8),true,(2383/20000)⟩⟩]
def state172 : List Endpoint := [⟨areaIndex (1,7,8),true,(2383/20000)⟩,
    ⟨areaIndex (1,3,8),true,(117773/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(6809/40000)⟩,
    ⟨areaIndex (0,5,6),true,(28951/250000)⟩,
    ⟨areaIndex (4,7,9),true,(94509/1000000)⟩,
    ⟨areaIndex (2,8,9),true,(101141/1000000)⟩,
    ⟨areaIndex (2,7,8),true,(1571/15625)⟩,
    ⟨areaIndex (2,4,7),true,(94151/1000000)⟩] ++ state171
theorem checked172 : replayFast facts clauses state171 steps172 = some state172 := by decide +kernel

def steps173 : List Step := [.regular ⟨.polynomial 73,[122,
    8,
    13,
    1396,
    1421],⟨areaIndex (4,5,7),true,(1963/12500)⟩⟩,
    .regular ⟨.polynomial 28,[37,
    1399,
    1416,
    12,
    1414],⟨areaIndex (3,5,7),true,(16217/125000)⟩⟩,
    .support 70 ⟨areaIndex (0,2,9),areaIndex (0,3,9),areaIndex (0,2,3),(1023/1000)⟩ [22,
    1455] ⟨areaIndex (0,2,3),true,(6609/40000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [15,
    1403] ⟨areaIndex (2,3,5),true,(183781/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[1479,
    1431,
    111,
    1478,
    25,
    55,
    62],⟨areaIndex (2,6,8),true,(109517/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[1480,
    1432,
    112,
    1479,
    71,
    6,
    61],⟨areaIndex (3,6,8),true,(108173/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[1481,
    1433,
    113,
    1480,
    22,
    6,
    15],⟨areaIndex (6,7,8),true,(217901/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[1482,
    1434,
    114,
    1481,
    22,
    30,
    11],⟨areaIndex (6,7,9),true,(32761/200000)⟩⟩]
def state173 : List Endpoint := [⟨areaIndex (6,7,9),true,(32761/200000)⟩,
    ⟨areaIndex (6,7,8),true,(217901/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(108173/500000)⟩,
    ⟨areaIndex (2,6,8),true,(109517/500000)⟩,
    ⟨areaIndex (2,3,5),true,(183781/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(6609/40000)⟩,
    ⟨areaIndex (3,5,7),true,(16217/125000)⟩,
    ⟨areaIndex (4,5,7),true,(1963/12500)⟩] ++ state172
theorem checked173 : replayFast facts clauses state172 steps173 = some state173 := by decide +kernel

def steps174 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[1476,
    1418,
    11,
    1475,
    27,
    45,
    53],⟨areaIndex (3,4,6),true,(48779/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1477,
    1419,
    12,
    1476,
    27,
    16,
    8],⟨areaIndex (4,6,7),true,(27221/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,8),6,1,8,true⟩,[1465,
    4,
    1453,
    1468,
    1482,
    11],⟨areaIndex (1,6,8),false,(110089/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1414,
    1402,
    115,
    1413,
    7,
    13,
    23],⟨areaIndex (2,5,9),true,(232193/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1415,
    1403,
    116,
    1414,
    10,
    11,
    20],⟨areaIndex (5,7,9),true,(97599/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,3,false⟩,[1347,
    1398,
    1399,
    89,
    27,
    51,
    14],⟨areaIndex (1,3,9),true,(9453/62500)⟩⟩,
    .regular ⟨.polynomial 38,[1481,
    1457,
    9],⟨areaIndex (0,2,8),true,(202517/500000)⟩⟩,
    .regular ⟨.polynomial 40,[122,
    1473,
    6],⟨areaIndex (0,3,4),true,(80091/200000)⟩⟩]
def state174 : List Endpoint := [⟨areaIndex (0,3,4),true,(80091/200000)⟩,
    ⟨areaIndex (0,2,8),true,(202517/500000)⟩,
    ⟨areaIndex (1,3,9),true,(9453/62500)⟩,
    ⟨areaIndex (5,7,9),true,(97599/500000)⟩,
    ⟨areaIndex (2,5,9),true,(232193/1000000)⟩,
    ⟨areaIndex (1,6,8),false,(110089/250000)⟩,
    ⟨areaIndex (4,6,7),true,(27221/200000)⟩,
    ⟨areaIndex (3,4,6),true,(48779/250000)⟩] ++ state173
theorem checked174 : replayFast facts clauses state173 steps174 = some state174 := by decide +kernel

def steps175 : List Step := [.regular ⟨.polynomial 42,[1474,
    1459,
    10],⟨areaIndex (0,3,8),true,(201173/500000)⟩⟩,
    .regular ⟨.polynomial 44,[124,
    1461,
    7],⟨areaIndex (0,4,7),true,(85361/250000)⟩⟩,
    .regular ⟨.polynomial 48,[1462,
    1461,
    11],⟨areaIndex (0,7,8),true,(403901/1000000)⟩⟩,
    .regular ⟨.polynomial 49,[1463,
    1461,
    11],⟨areaIndex (0,7,9),true,(69961/200000)⟩⟩,
    .regular ⟨.polynomial 55,[25,
    98,
    1411],⟨areaIndex (2,4,8),true,(961/3125)⟩⟩,
    .regular ⟨.polynomial 56,[26,
    9,
    1407],⟨areaIndex (2,5,8),true,(213167/500000)⟩⟩,
    .regular ⟨.polynomial 60,[1413,
    26,
    69],⟨areaIndex (4,7,8),true,(14267/50000)⟩⟩,
    .regular ⟨.polynomial 62,[1409,
    10,
    70],⟨areaIndex (5,7,8),true,(386029/1000000)⟩⟩]
def state175 : List Endpoint := [⟨areaIndex (5,7,8),true,(386029/1000000)⟩,
    ⟨areaIndex (4,7,8),true,(14267/50000)⟩,
    ⟨areaIndex (2,5,8),true,(213167/500000)⟩,
    ⟨areaIndex (2,4,8),true,(961/3125)⟩,
    ⟨areaIndex (0,7,9),true,(69961/200000)⟩,
    ⟨areaIndex (0,7,8),true,(403901/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(85361/250000)⟩,
    ⟨areaIndex (0,3,8),true,(201173/500000)⟩] ++ state174
theorem checked175 : replayFast facts clauses state174 steps175 = some state175 := by decide +kernel

def steps176 : List Step := [.regular ⟨.polynomial 8,[1500,
    30,
    9,
    1458,
    1489],⟨areaIndex (1,2,8),true,(56041/500000)⟩⟩,
    .regular ⟨.polynomial 19,[6,
    1416,
    1464,
    2,
    1474],⟨areaIndex (7,8,9),true,(12229/125000)⟩⟩,
    .regular ⟨.polynomial 77,[1182,
    1441,
    1460,
    22,
    1463],⟨areaIndex (2,5,7),true,(11059/100000)⟩⟩,
    .regular ⟨.polynomial 72,[1183,
    1423,
    149,
    5,
    1448],⟨areaIndex (2,4,5),true,(85113/500000)⟩⟩,
    .regular ⟨.polynomial 67,[1455,
    81,
    1452,
    38,
    17],⟨areaIndex (4,5,6),true,(36697/250000)⟩⟩,
    .regular ⟨.polynomial 73,[151,
    5,
    42,
    1425,
    1450],⟨areaIndex (4,5,7),true,(157041/1000000)⟩⟩,
    .regular ⟨.polynomial 27,[67,
    1421,
    9,
    1432,
    1433],⟨areaIndex (2,4,9),true,(5669/50000)⟩⟩,
    .regular ⟨.polynomial 79,[1441,
    24,
    176,
    84,
    326],⟨areaIndex (5,6,7),true,(95411/1000000)⟩⟩]
def state176 : List Endpoint := [⟨areaIndex (5,6,7),true,(95411/1000000)⟩,
    ⟨areaIndex (2,4,9),true,(5669/50000)⟩,
    ⟨areaIndex (4,5,7),true,(157041/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(36697/250000)⟩,
    ⟨areaIndex (2,4,5),true,(85113/500000)⟩,
    ⟨areaIndex (2,5,7),true,(11059/100000)⟩,
    ⟨areaIndex (7,8,9),true,(12229/125000)⟩,
    ⟨areaIndex (1,2,8),true,(56041/500000)⟩] ++ state175
theorem checked176 : replayFast facts clauses state175 steps176 = some state176 := by decide +kernel

def steps177 : List Step := [.support 34 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [11,
    1435] ⟨areaIndex (2,3,4),true,(37173/200000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [11,
    1433] ⟨areaIndex (2,3,5),true,(91891/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[1509,
    1461,
    141,
    1508,
    19,
    9,
    13],⟨areaIndex (2,6,8),true,(43807/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[1510,
    1462,
    142,
    1509,
    55,
    109,
    4],⟨areaIndex (2,6,9),true,(17487/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[1511,
    1463,
    143,
    1510,
    17,
    36,
    13],⟨areaIndex (6,7,8),true,(108951/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[1505,
    1447,
    40,
    1504,
    19,
    44,
    7],⟨areaIndex (4,6,7),true,(68053/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,5),6,2,7,false⟩,[1459,
    91,
    80,
    1462,
    1472,
    11,
    44],⟨areaIndex (2,6,7),true,(2429/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1442,
    1430,
    143,
    1441,
    5,
    11,
    17],⟨areaIndex (2,5,9),true,(46439/200000)⟩⟩]
def state177 : List Endpoint := [⟨areaIndex (2,5,9),true,(46439/200000)⟩,
    ⟨areaIndex (2,6,7),true,(2429/25000)⟩,
    ⟨areaIndex (4,6,7),true,(68053/500000)⟩,
    ⟨areaIndex (6,7,8),true,(108951/500000)⟩,
    ⟨areaIndex (2,6,9),true,(17487/100000)⟩,
    ⟨areaIndex (2,6,8),true,(43807/200000)⟩,
    ⟨areaIndex (2,3,5),true,(91891/500000)⟩,
    ⟨areaIndex (2,3,4),true,(37173/200000)⟩] ++ state176
theorem checked177 : replayFast facts clauses state176 steps177 = some state177 := by decide +kernel

def steps178 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,6,false⟩,[1443,
    1431,
    144,
    1442,
    130,
    11,
    93],⟨areaIndex (5,6,9),true,(104667/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(5,6,8),9,1,2,false⟩,[1375,
    1426,
    1427,
    0,
    1197,
    1224,
    16],⟨areaIndex (1,2,9),true,(35237/250000)⟩⟩,
    .regular ⟨.polynomial 38,[1509,
    1485,
    7],⟨areaIndex (0,2,8),true,(81007/200000)⟩⟩,
    .regular ⟨.polynomial 39,[1510,
    1485,
    7],⟨areaIndex (0,2,9),true,(36087/100000)⟩⟩,
    .regular ⟨.polynomial 44,[151,
    1488,
    6],⟨areaIndex (0,4,7),true,(68289/200000)⟩⟩,
    .regular ⟨.polynomial 48,[1489,
    1488,
    8],⟨areaIndex (0,7,8),true,(201951/500000)⟩⟩,
    .regular ⟨.polynomial 52,[1470,
    1473,
    17],⟨areaIndex (1,4,5),true,(83197/250000)⟩⟩,
    .regular ⟨.polynomial 54,[1471,
    193,
    15],⟨areaIndex (1,5,7),true,(76049/250000)⟩⟩]
def state178 : List Endpoint := [⟨areaIndex (1,5,7),true,(76049/250000)⟩,
    ⟨areaIndex (1,4,5),true,(83197/250000)⟩,
    ⟨areaIndex (0,7,8),true,(201951/500000)⟩,
    ⟨areaIndex (0,4,7),true,(68289/200000)⟩,
    ⟨areaIndex (0,2,9),true,(36087/100000)⟩,
    ⟨areaIndex (0,2,8),true,(81007/200000)⟩,
    ⟨areaIndex (1,2,9),true,(35237/250000)⟩,
    ⟨areaIndex (5,6,9),true,(104667/500000)⟩] ++ state177
theorem checked178 : replayFast facts clauses state177 steps178 = some state178 := by decide +kernel

def steps179 : List Step := [.regular ⟨.polynomial 55,[53,
    17,
    1439],⟨areaIndex (2,4,8),true,(307521/1000000)⟩⟩,
    .regular ⟨.polynomial 56,[54,
    9,
    1435],⟨areaIndex (2,5,8),true,(13323/31250)⟩⟩,
    .regular ⟨.polynomial 60,[1441,
    54,
    24],⟨areaIndex (4,7,8),true,(285341/1000000)⟩⟩,
    .regular ⟨.polynomial 61,[1437,
    10,
    1436],⟨areaIndex (5,6,8),true,(197667/500000)⟩⟩,
    .regular ⟨.polynomial 62,[1438,
    39,
    26],⟨areaIndex (5,7,8),true,(38603/100000)⟩⟩,
    .regular ⟨.polynomial 72,[1209,
    1449,
    6,
    3,
    1474],⟨areaIndex (2,4,5),true,(42557/250000)⟩⟩,
    .regular ⟨.polynomial 66,[1485,
    1,
    6,
    1452,
    1455],⟨areaIndex (1,7,8),true,(119151/1000000)⟩⟩,
    .regular ⟨.polynomial 73,[8,
    2,
    7,
    1451,
    1476],⟨areaIndex (4,5,7),true,(78521/500000)⟩⟩]
def state179 : List Endpoint := [⟨areaIndex (4,5,7),true,(78521/500000)⟩,
    ⟨areaIndex (1,7,8),true,(119151/1000000)⟩,
    ⟨areaIndex (2,4,5),true,(42557/250000)⟩,
    ⟨areaIndex (5,7,8),true,(38603/100000)⟩,
    ⟨areaIndex (5,6,8),true,(197667/500000)⟩,
    ⟨areaIndex (4,7,8),true,(285341/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(13323/31250)⟩,
    ⟨areaIndex (2,4,8),true,(307521/1000000)⟩] ++ state178
theorem checked179 : replayFast facts clauses state178 steps179 = some state179 := by decide +kernel

def steps180 : List Step := [.regular ⟨.polynomial 79,[1466,
    19,
    17,
    4,
    351],⟨areaIndex (5,6,7),true,(23853/250000)⟩⟩,
    .support 35 ⟨areaIndex (5,6,8),areaIndex (3,5,8),areaIndex (3,5,6),(1023/1000)⟩ [5,
    1457] ⟨areaIndex (3,5,6),true,(170419/1000000)⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [8,
    1458] ⟨areaIndex (2,3,5),true,(183783/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[1534,
    1486,
    166,
    1533,
    13,
    4,
    8],⟨areaIndex (6,7,8),true,(217903/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,3,5),6,1,7,false⟩,[1519,
    2,
    63,
    1518,
    1533,
    1491,
    12],⟨areaIndex (1,6,7),true,(57893/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,5,true⟩,[1464,
    1452,
    165,
    1463,
    75,
    14,
    1483],⟨areaIndex (1,5,9),true,(106147/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1465,
    1453,
    166,
    1464,
    3,
    8,
    12],⟨areaIndex (2,5,9),true,(58049/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1466,
    1454,
    167,
    1465,
    61,
    7,
    10],⟨areaIndex (5,7,9),true,(195199/1000000)⟩⟩]
def state180 : List Endpoint := [⟨areaIndex (5,7,9),true,(195199/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(58049/250000)⟩,
    ⟨areaIndex (1,5,9),true,(106147/250000)⟩,
    ⟨areaIndex (1,6,7),true,(57893/500000)⟩,
    ⟨areaIndex (6,7,8),true,(217903/1000000)⟩,
    ⟨areaIndex (2,3,5),true,(183783/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(170419/1000000)⟩,
    ⟨areaIndex (5,6,7),true,(23853/250000)⟩] ++ state179
theorem checked180 : replayFast facts clauses state179 steps180 = some state180 := by decide +kernel

def steps181 : List Step := [.regular ⟨.barycentric ⟨(5,6,8),9,1,7,false⟩,[1398,
    1449,
    1450,
    23,
    16,
    3,
    9],⟨areaIndex (1,7,9),true,(1161/8000)⟩⟩,
    .regular ⟨.polynomial 41,[68,
    1523,
    7],⟨areaIndex (0,3,5),true,(379223/1000000)⟩⟩,
    .regular ⟨.polynomial 48,[1510,
    1509,
    6],⟨areaIndex (0,7,8),true,(403903/1000000)⟩⟩,
    .regular ⟨.polynomial 51,[1491,
    105,
    9],⟨areaIndex (1,3,5),true,(93051/250000)⟩⟩,
    .regular ⟨.polynomial 54,[1492,
    7,
    11],⟨areaIndex (1,5,7),true,(152099/500000)⟩⟩,
    .regular ⟨.polynomial 56,[74,
    6,
    1455],⟨areaIndex (2,5,8),true,(426337/1000000)⟩⟩,
    .regular ⟨.polynomial 62,[1456,
    6,
    44],⟨areaIndex (5,7,8),true,(386031/1000000)⟩⟩,
    .regular ⟨.polynomial 28,[12,
    1469,
    1486,
    82,
    1484],⟨areaIndex (3,5,7),true,(129737/1000000)⟩⟩]
def state181 : List Endpoint := [⟨areaIndex (3,5,7),true,(129737/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(386031/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(426337/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(152099/500000)⟩,
    ⟨areaIndex (1,3,5),true,(93051/250000)⟩,
    ⟨areaIndex (0,7,8),true,(403903/1000000)⟩,
    ⟨areaIndex (0,3,5),true,(379223/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(1161/8000)⟩] ++ state180
theorem checked181 : replayFast facts clauses state180 steps181 = some state181 := by decide +kernel

def steps182 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[1475,
    1463,
    176,
    1474,
    13,
    18,
    2],⟨areaIndex (2,5,9),true,(232197/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[1476,
    1464,
    177,
    1475,
    1,
    17,
    2],⟨areaIndex (5,7,9),true,(122/625)⟩⟩,
    .regular ⟨.polynomial 56,[79,
    1,
    1460],⟨areaIndex (2,5,8),true,(213169/500000)⟩⟩,
    .regular ⟨.polynomial 62,[1461,
    1,
    49],⟨areaIndex (5,7,8),true,(24127/62500)⟩⟩,
    .support 36 ⟨areaIndex (2,5,8),areaIndex (3,5,8),areaIndex (2,3,5),(1023/1000)⟩ [1,
    1476] ⟨areaIndex (2,3,5),true,(22973/125000)⟩]
def state182 : List Endpoint := [⟨areaIndex (2,3,5),true,(22973/125000)⟩,
    ⟨areaIndex (5,7,8),true,(24127/62500)⟩,
    ⟨areaIndex (2,5,8),true,(213169/500000)⟩,
    ⟨areaIndex (5,7,9),true,(122/625)⟩,
    ⟨areaIndex (2,5,9),true,(232197/1000000)⟩] ++ state181
theorem checked182 : replayFast facts clauses state181 steps182 = some state182 := by decide +kernel

def bounds : List Endpoint := state182

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage25Coordinates.final_holds S ht hg
  have hs := Context9.facts_hold S ht hg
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
      clause55_holds S hs,
      clause56_holds S hs,
      clause57_holds S hs,
      clause58_holds S hs,
      clause59_holds S hs,
      clause60_holds S hs,
      clause61_holds S hs,
      clause62_holds S hs,
      clause63_holds S hs,
      clause64_holds S hs,
      clause65_holds S hs,
      clause66_holds S hs,
      clause67_holds S hs,
      clause68_holds S hs,
      clause69_holds S hs,
      clause70_holds S hs,
      clause71_holds S hs,
      clause72_holds S hs,
      clause73_holds S hs,
      clause74_holds S hs,
      clause75_holds S hs,
      clause76_holds S hs,
      clause77_holds S hs,
      clause78_holds S hs,
      clause79_holds S hs,
      clause80_holds S hs,
      clause81_holds S hs,
      clause82_holds S hs,
      clause83_holds S hs,
      clause84_holds S hs,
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
  have h163 := replayFast_sound hs S.domain.area_vars hc h162 checked162
  have h164 := replayFast_sound hs S.domain.area_vars hc h163 checked163
  have h165 := replayFast_sound hs S.domain.area_vars hc h164 checked164
  have h166 := replayFast_sound hs S.domain.area_vars hc h165 checked165
  have h167 := replayFast_sound hs S.domain.area_vars hc h166 checked166
  have h168 := replayFast_sound hs S.domain.area_vars hc h167 checked167
  have h169 := replayFast_sound hs S.domain.area_vars hc h168 checked168
  have h170 := replayFast_sound hs S.domain.area_vars hc h169 checked169
  have h171 := replayFast_sound hs S.domain.area_vars hc h170 checked170
  have h172 := replayFast_sound hs S.domain.area_vars hc h171 checked171
  have h173 := replayFast_sound hs S.domain.area_vars hc h172 checked172
  have h174 := replayFast_sound hs S.domain.area_vars hc h173 checked173
  have h175 := replayFast_sound hs S.domain.area_vars hc h174 checked174
  have h176 := replayFast_sound hs S.domain.area_vars hc h175 checked175
  have h177 := replayFast_sound hs S.domain.area_vars hc h176 checked176
  have h178 := replayFast_sound hs S.domain.area_vars hc h177 checked177
  have h179 := replayFast_sound hs S.domain.area_vars hc h178 checked178
  have h180 := replayFast_sound hs S.domain.area_vars hc h179 checked179
  have h181 := replayFast_sound hs S.domain.area_vars hc h180 checked180
  have h182 := replayFast_sound hs S.domain.area_vars hc h181 checked181
  have h183 := replayFast_sound hs S.domain.area_vars hc h182 checked182
  exact h183

theorem bound673 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (1,2,5),true,(150747/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2217 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (3,8,9),true,(3893/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2241 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (3,6,9),true,(164881/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2267 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,1,4),true,(298339/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2275 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,3,9),true,(350881/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2277 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,4,8),true,(93689/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2286 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (3,4,8),true,(11333/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2296 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (3,4,7),true,(61931/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2300 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (3,4,5),true,(157467/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2331 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,1,9),true,(15317/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2337 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,5,8),true,(209947/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2344 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (3,5,8),true,(310041/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2345 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (4,6,8),true,(299711/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2350 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (2,7,8),true,(1571/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2362 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,2,3),true,(6609/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2377 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (1,3,9),true,(9453/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2382 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,3,4),true,(80091/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2384 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,3,8),true,(201173/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2388 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,7,9),true,(69961/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2402 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (2,3,4),true,(37173/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2412 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (1,2,9),true,(35237/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2413 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,2,8),true,(81007/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2414 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,2,9),true,(36087/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2415 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,4,7),true,(68289/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2418 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (1,4,5),true,(83197/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2420 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (2,4,8),true,(307521/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2422 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (4,7,8),true,(285341/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2423 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (5,6,8),true,(197667/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2430 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (5,6,7),true,(23853/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2431 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (3,5,6),true,(170419/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2436 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (1,5,9),true,(106147/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2439 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (1,7,9),true,(1161/8000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2442 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,3,5),true,(379223/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2444 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (0,7,8),true,(403903/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2445 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (1,3,5),true,(93051/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2446 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (1,5,7),true,(152099/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2453 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (2,5,8),true,(213169/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2454 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (5,7,8),true,(24127/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound2455 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context9.given) :
    (⟨areaIndex (2,3,5),true,(22973/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage25Areas
