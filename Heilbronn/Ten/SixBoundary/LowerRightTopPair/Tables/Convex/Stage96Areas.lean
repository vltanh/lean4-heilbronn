module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage95Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage96Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 96 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage96Areas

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
local notation "facts" => Context30.facts

theorem previous95 (hg : AllHold (SFact.Holds W) Context30.given) :
    AllHold (SFact.Holds W) Context29.given := by
  have hn : Context29.given.all (Context30.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(18223/31250)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (18223/31250)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(36207/100000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (36207/100000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),false,(3765806533/6250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,9) true false [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12])] (3765806533/6250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),false,(52008179377/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,7) true false [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8])] (52008179377/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage95Areas.bound36 S ht (previous95 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(22363/50000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (22363/50000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(97273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage95Areas.bound38 S ht (previous95 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage95Areas.bound46 S ht (previous95 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage95Areas.bound66 S ht (previous95 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage95Areas.bound68 S ht (previous95 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(37679/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage95Areas.bound76 S ht (previous95 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(136889/200000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (136889/200000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(14429/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage95Areas.bound78 S ht (previous95 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,7),false,(19956226851/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,7) false false [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3])] (19956226851/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),false,(321293/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage95Areas.bound125 S ht (previous95 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,7),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage95Areas.bound180 S ht (previous95 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage95Areas.bound200 S ht (previous95 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage95Areas.bound224 S ht (previous95 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hbox : Box.Holds Stage96Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage95Areas.bound226 S ht (previous95 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,9),true,(61123/500000)⟩,
    ⟨areaIndex (6,7,8),true,(61123/500000)⟩,
    ⟨areaIndex (4,6,7),true,(61123/500000)⟩,
    ⟨areaIndex (3,6,7),true,(61123/500000)⟩,
    ⟨areaIndex (3,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),false,(321293/1000000)⟩,
    ⟨areaIndex (2,3,4),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,7),false,(19956226851/50000000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(14429/125000)⟩,
    ⟨areaIndex (1,2,5),false,(136889/200000)⟩,
    ⟨areaIndex (1,2,5),true,(37679/125000)⟩,
    ⟨areaIndex (0,7,9),true,(154123/500000)⟩,
    ⟨areaIndex (0,7,8),true,(154123/500000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(154123/500000)⟩,
    ⟨areaIndex (0,3,8),true,(97273/1000000)⟩,
    ⟨areaIndex (0,3,7),false,(22363/50000)⟩,
    ⟨areaIndex (0,3,7),true,(154123/500000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,7),false,(52008179377/125000000000)⟩,
    ⟨areaIndex (0,1,9),false,(3765806533/6250000000)⟩,
    ⟨areaIndex (0,1,4),false,(36207/100000)⟩,
    ⟨areaIndex (0,1,3),false,(18223/31250)⟩,
    ⟨areaIndex (0,1,3),true,(279/1000)⟩]

def terms0 : SignedPoly := [((-1),[(0,1,3),
    (0,3,7)]),
    ((-1023/1000),[(0,1,3)]),
    ((1023/1000),[(0,1,7)])]
def clause0 : Clause := [(terms0.index facts).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms1 : SignedPoly := [((1),[(0,1,3),
    (0,1,4)]),
    ((-1023/1000),[(0,1,3)]),
    ((1023/1000),[(1,3,4)])]
def clause1 : Clause := [(terms1.index facts).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 3) (c := 8) (d := 4) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms2 : SignedPoly := [((1),[(0,1,3),
    (0,1,9)]),
    ((-1023/1000),[(0,1,3)]),
    ((1023/1000),[(1,3,9)])]
def clause2 : Clause := [(terms2.index facts).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 := by
  apply UpperPairSidePair.signed_clause hs terms2 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 3) (c := 8) (d := 9) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms2,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation3 : Relation := .plucker ⟨7,0,1,2,3⟩
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2,
    clause3]

def steps0 : List Step := [.support 0 ⟨areaIndex (0,1,3),areaIndex (0,3,7),areaIndex (0,1,7),(1023/1000)⟩ [27,
    20] ⟨areaIndex (0,1,7),true,(7851/50000)⟩,
    .support 1 ⟨areaIndex (0,1,3),areaIndex (0,1,4),areaIndex (1,3,4),(1023/1000)⟩ [28,
    26] ⟨areaIndex (1,3,4),true,(180253/1000000)⟩,
    .support 2 ⟨areaIndex (0,1,3),areaIndex (0,1,9),areaIndex (1,3,9),(1023/1000)⟩ [29,
    26] ⟨areaIndex (1,3,9),true,(114673/1000000)⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,3,4,false⟩,[16,
    8,
    12,
    15,
    1,
    11,
    7],⟨areaIndex (3,4,6),true,(20971/200000)⟩⟩,
    .regular ⟨.polynomial 3,[3,
    10,
    25,
    15,
    14],⟨areaIndex (0,2,7),true,(108411/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[4,
    11,
    26,
    16,
    28],⟨areaIndex (1,3,7),true,(103997/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,1,3,true⟩,[26,
    9,
    23,
    28,
    32,
    0],⟨areaIndex (1,3,6),false,(159503/500000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,3,6),false,(159503/500000)⟩,
    ⟨areaIndex (1,3,7),true,(103997/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(108411/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(20971/200000)⟩,
    ⟨areaIndex (1,3,9),true,(114673/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(180253/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(7851/50000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def bounds : List Endpoint := state0

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage96Coordinates.final_holds S ht hg
  have hs := Context30.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed27 S ht hg hbox hs,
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
      List.forall_mem_nil _⟩
  have h1 := replayFast_sound hs S.domain.area_vars hc h0 checked0
  exact h1

theorem bound36 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,3,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound38 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,3,8),true,(97273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound46 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,4,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound66 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,7,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound68 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,7,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound76 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,2,5),true,(37679/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound78 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,2,6),true,(14429/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound127 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (2,3,6),false,(321293/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound202 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (4,6,7),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound226 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (6,7,8),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound228 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (6,7,9),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound239 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,1,7),true,(7851/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound241 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,3,9),true,(114673/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound246 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (3,4,6),true,(20971/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound249 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (0,2,7),true,(108411/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound250 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,3,7),true,(103997/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound257 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) :
    (⟨areaIndex (1,3,6),false,(159503/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage96Areas
