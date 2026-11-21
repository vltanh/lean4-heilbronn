module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage23Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage24Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 24 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage24Areas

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
local notation "facts" => Context10.facts

theorem previous23 (hg : AllHold (SFact.Holds W) Context10.given) :
    AllHold (SFact.Holds W) Context9.given := by
  have hn : Context9.given.all (Context10.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(568123524871/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (568123524871/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),false,(6755133877/12500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,7) true false [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8])] (6755133877/12500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(320615335923/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (320615335923/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(314727/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound24 S ht (previous23 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(95711/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage23Areas.bound234 S ht (previous23 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage24Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(95711/1000000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,7),true,(314727/1000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,8),false,(320615335923/500000000000)⟩,
    ⟨areaIndex (0,1,7),false,(6755133877/12500000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(568123524871/1000000000000)⟩]

def relation0 : Relation := .fan (1,8,9) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def terms1 : SignedPoly := [((1),[(1,8,9),
    (0,1,8)]),
    ((-1023/1000),[(1,8,9)]),
    ((1023/1000),[(0,8,9)])]
def clause1 : Clause := [(terms1.index facts).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 9) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation2 : Relation := .affine (0,2,6,7)
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .affine (1,6,8,9)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2,
    clause3]

def steps0 : List Step := [.regular ⟨.polynomial 0,[4,
    1,
    3],⟨areaIndex (1,8,9),true,(281711/1000000)⟩⟩,
    .support 1 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    13] ⟨areaIndex (0,8,9),true,(10513/100000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[17,
    8,
    11,
    16,
    12,
    9,
    4],⟨areaIndex (2,6,7),true,(25859/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[16,
    8,
    11,
    17,
    1,
    2,
    3],⟨areaIndex (6,8,9),true,(63781/500000)⟩⟩,
    .regular ⟨.polynomial 2,[15,
    12,
    1],⟨areaIndex (0,2,7),true,(63059/200000)⟩⟩,
    .regular ⟨.polynomial 3,[9,
    8,
    1],⟨areaIndex (1,8,9),true,(156781/500000)⟩⟩,
    .support 1 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    18] ⟨areaIndex (0,8,9),true,(14627/125000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[22,
    13,
    16,
    21,
    2,
    14,
    9],⟨areaIndex (2,6,7),true,(32347/250000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (2,6,7),true,(32347/250000)⟩,
    ⟨areaIndex (0,8,9),true,(14627/125000)⟩,
    ⟨areaIndex (1,8,9),true,(156781/500000)⟩,
    ⟨areaIndex (0,2,7),true,(63059/200000)⟩,
    ⟨areaIndex (6,8,9),true,(63781/500000)⟩,
    ⟨areaIndex (2,6,7),true,(25859/200000)⟩,
    ⟨areaIndex (0,8,9),true,(10513/100000)⟩,
    ⟨areaIndex (1,8,9),true,(281711/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[21,
    13,
    16,
    22,
    1,
    2,
    8],⟨areaIndex (6,8,9),true,(135089/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[20,
    17,
    1],⟨areaIndex (0,2,7),true,(78847/250000)⟩⟩,
    .regular ⟨.polynomial 3,[14,
    13,
    1],⟨areaIndex (1,8,9),true,(321089/1000000)⟩⟩,
    .support 1 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    23] ⟨areaIndex (0,8,9),true,(4793/40000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[27,
    18,
    21,
    26,
    2,
    19,
    14],⟨areaIndex (2,6,7),true,(32351/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[26,
    18,
    21,
    27,
    1,
    2,
    13],⟨areaIndex (6,8,9),true,(34217/250000)⟩⟩,
    .regular ⟨.polynomial 2,[25,
    22,
    1],⟨areaIndex (0,2,7),true,(78851/250000)⟩⟩,
    .regular ⟨.polynomial 3,[19,
    18,
    1],⟨areaIndex (1,8,9),true,(80717/250000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,8,9),true,(80717/250000)⟩,
    ⟨areaIndex (0,2,7),true,(78851/250000)⟩,
    ⟨areaIndex (6,8,9),true,(34217/250000)⟩,
    ⟨areaIndex (2,6,7),true,(32351/250000)⟩,
    ⟨areaIndex (0,8,9),true,(4793/40000)⟩,
    ⟨areaIndex (1,8,9),true,(321089/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(78847/250000)⟩,
    ⟨areaIndex (6,8,9),true,(135089/1000000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.support 1 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    28] ⟨areaIndex (0,8,9),true,(120489/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[32,
    23,
    26,
    31,
    2,
    24,
    19],⟨areaIndex (2,6,7),true,(64703/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[31,
    23,
    26,
    32,
    1,
    2,
    18],⟨areaIndex (6,8,9),true,(17161/125000)⟩⟩,
    .regular ⟨.polynomial 2,[30,
    27,
    1],⟨areaIndex (0,2,7),true,(157703/500000)⟩⟩,
    .regular ⟨.polynomial 3,[24,
    23,
    1],⟨areaIndex (1,8,9),true,(40411/125000)⟩⟩,
    .support 1 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    33] ⟨areaIndex (0,8,9),true,(60323/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[37,
    28,
    31,
    36,
    2,
    29,
    24],⟨areaIndex (2,6,7),true,(129407/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[36,
    28,
    31,
    37,
    1,
    2,
    23],⟨areaIndex (6,8,9),true,(34347/250000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (6,8,9),true,(34347/250000)⟩,
    ⟨areaIndex (2,6,7),true,(129407/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(60323/500000)⟩,
    ⟨areaIndex (1,8,9),true,(40411/125000)⟩,
    ⟨areaIndex (0,2,7),true,(157703/500000)⟩,
    ⟨areaIndex (6,8,9),true,(17161/125000)⟩,
    ⟨areaIndex (2,6,7),true,(64703/500000)⟩,
    ⟨areaIndex (0,8,9),true,(120489/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 2,[35,
    32,
    1],⟨areaIndex (0,2,7),true,(315407/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[29,
    28,
    1],⟨areaIndex (1,8,9),true,(80847/250000)⟩⟩,
    .support 1 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    38] ⟨areaIndex (0,8,9),true,(120683/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[40,
    32,
    35,
    41,
    0,
    1,
    27],⟨areaIndex (6,8,9),true,(137411/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[32,
    31,
    0],⟨areaIndex (1,8,9),true,(323411/1000000)⟩⟩,
    .support 1 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    41] ⟨areaIndex (0,8,9),true,(30173/250000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[43,
    35,
    38,
    44,
    0,
    1,
    30],⟨areaIndex (6,8,9),true,(137417/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[35,
    34,
    0],⟨areaIndex (1,8,9),true,(323417/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,8,9),true,(323417/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(137417/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(30173/250000)⟩,
    ⟨areaIndex (1,8,9),true,(323411/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(137411/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(120683/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(80847/250000)⟩,
    ⟨areaIndex (0,2,7),true,(315407/1000000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.support 1 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    44] ⟨areaIndex (0,8,9),true,(60347/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[46,
    38,
    41,
    47,
    0,
    1,
    33],⟨areaIndex (6,8,9),true,(68709/500000)⟩⟩,
    .regular ⟨.polynomial 3,[38,
    37,
    0],⟨areaIndex (1,8,9),true,(161709/500000)⟩⟩,
    .support 1 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    47] ⟨areaIndex (0,8,9),true,(24139/200000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[49,
    41,
    44,
    50,
    0,
    1,
    36],⟨areaIndex (6,8,9),true,(137419/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[41,
    40,
    0],⟨areaIndex (1,8,9),true,(323419/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,8,9),true,(323419/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(137419/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(24139/200000)⟩,
    ⟨areaIndex (1,8,9),true,(161709/500000)⟩,
    ⟨areaIndex (6,8,9),true,(68709/500000)⟩,
    ⟨areaIndex (0,8,9),true,(60347/500000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def bounds : List Endpoint := state4

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage24Coordinates.final_holds S ht hg
  have hs := Context10.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed15 S ht hg hbox hs,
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
  have h2 := replayFast_sound hs S.domain.area_vars hc h1 checked1
  have h3 := replayFast_sound hs S.domain.area_vars hc h2 checked2
  have h4 := replayFast_sound hs S.domain.area_vars hc h3 checked3
  have h5 := replayFast_sound hs S.domain.area_vars hc h4 checked4
  exact h5

theorem bound518 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (0,2,7),true,(315407/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound611 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (1,8,9),true,(323419/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage24Areas
