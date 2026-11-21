module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage37Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 37 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage37Areas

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
local notation "facts" => Context13.facts

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (42777810527/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),false,(7821834417/25000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,5) true false [((1),[4,5]),
    ((-1),[0,4])] (7821834417/25000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,7)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),false,(216031/250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,7) false false [((1),[5,8]),
    ((-1),[0,8])] (216031/250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),false,(6691992287/10000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,9) false false [((1),[5,12]),
    ((-1),[0,12])] (6691992287/10000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,5)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage37Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,7,9),true,(93/1000)⟩,
    ⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (2,7,9),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(279/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),false,(6691992287/10000000000)⟩,
    ⟨areaIndex (0,5,7),false,(216031/250000)⟩,
    ⟨areaIndex (0,5,7),true,(279/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,5),false,(7821834417/25000000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(42777810527/62500000000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def terms0 : SignedPoly := [((-1),[(0,5,7),
    (0,4,5)]),
    ((1023/1000),[(0,5,7)]),
    ((-1023/1000),[(0,4,7)])]
def clause0 : Clause := [(terms0.index facts).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms1 : SignedPoly := [((1),[(0,5,7),
    (0,5,9)]),
    ((1023/1000),[(0,5,7)]),
    ((1023/1000),[(0,7,9)])]
def clause1 : Clause := [(terms1.index facts).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 3) (d := 9) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation2 : Relation := .affine (1,2,5,6)
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2]

def steps0 : List Step := [.support 0 ⟨areaIndex (0,5,7),areaIndex (0,4,5),areaIndex (0,4,7),(1023/1000)⟩ [12,
    14] ⟨areaIndex (0,4,7),true,(19367/100000)⟩,
    .support 1 ⟨areaIndex (0,5,7),areaIndex (0,5,9),areaIndex (0,7,9),(1023/1000)⟩ [13,
    11] ⟨areaIndex (0,7,9),true,(96491/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[18,
    6,
    15,
    17,
    1,
    7,
    4],⟨areaIndex (4,6,7),true,(53339/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,7,9,false⟩,[19,
    7,
    16,
    18,
    1,
    6,
    3],⟨areaIndex (6,7,9),true,(46737/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[15,
    5,
    13,
    17,
    21,
    12,
    11],⟨areaIndex (1,2,6),true,(113017/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[11,
    0,
    9],⟨areaIndex (1,2,5),true,(299017/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[17,
    7,
    15,
    19,
    23,
    0,
    13],⟨areaIndex (1,2,6),true,(28793/250000)⟩⟩,
    .regular ⟨.polynomial 2,[13,
    0,
    11],⟨areaIndex (1,2,5),true,(75293/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (1,2,5),true,(75293/250000)⟩,
    ⟨areaIndex (1,2,6),true,(28793/250000)⟩,
    ⟨areaIndex (1,2,5),true,(299017/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(113017/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(46737/500000)⟩,
    ⟨areaIndex (4,6,7),true,(53339/500000)⟩,
    ⟨areaIndex (0,7,9),true,(96491/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(19367/100000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[19,
    9,
    17,
    21,
    25,
    0,
    15],⟨areaIndex (1,2,6),true,(28851/250000)⟩⟩,
    .regular ⟨.polynomial 2,[15,
    0,
    13],⟨areaIndex (1,2,5),true,(75351/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[21,
    11,
    19,
    23,
    27,
    0,
    17],⟨areaIndex (1,2,6),true,(115429/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[17,
    0,
    15],⟨areaIndex (1,2,5),true,(301429/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[23,
    13,
    21,
    25,
    29,
    0,
    19],⟨areaIndex (1,2,6),true,(115431/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[19,
    0,
    17],⟨areaIndex (1,2,5),true,(301431/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[25,
    15,
    23,
    27,
    31,
    0,
    21],⟨areaIndex (1,2,6),true,(14429/125000)⟩⟩,
    .regular ⟨.polynomial 2,[21,
    0,
    19],⟨areaIndex (1,2,5),true,(37679/125000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,2,5),true,(37679/125000)⟩,
    ⟨areaIndex (1,2,6),true,(14429/125000)⟩,
    ⟨areaIndex (1,2,5),true,(301431/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(115431/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(301429/1000000)⟩,
    ⟨areaIndex (1,2,6),true,(115429/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(75351/250000)⟩,
    ⟨areaIndex (1,2,6),true,(28851/250000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def bounds : List Endpoint := state1

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage37Coordinates.final_holds S ht hg
  have hs := Context13.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed17 S ht hg hbox hs,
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
      List.forall_mem_nil _⟩
  have h1 := replayFast_sound hs S.domain.area_vars hc h0 checked0
  have h2 := replayFast_sound hs S.domain.area_vars hc h1 checked1
  exact h2

theorem bound228 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (4,6,7),true,(53339/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound229 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (6,7,9),true,(46737/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound264 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,2,6),true,(14429/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound267 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,2,5),true,(37679/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage37Areas
