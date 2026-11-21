module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage28Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage29Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 29 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage29Areas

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

theorem previous28 (hg : AllHold (SFact.Holds W) Context10.given) :
    AllHold (SFact.Holds W) Context10.given := by
  have hn : Context10.given.all (Context10.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(33090847/62500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (33090847/62500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),false,(2473946263/5000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,7) true false [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8])] (2473946263/5000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(34602887229/62500000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (34602887229/62500000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(63093/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage28Areas.bound24 S ht (previous28 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(16179/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage28Areas.bound126 S ht (previous28 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given)
    (hbox : Box.Holds Stage29Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(16179/50000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,7),true,(63093/200000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,8),false,(34602887229/62500000000)⟩,
    ⟨areaIndex (0,1,7),false,(2473946263/5000000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(33090847/62500000)⟩]

def terms0 : SignedPoly := [((1),[(1,8,9),
    (0,1,8)]),
    ((-1023/1000),[(1,8,9)]),
    ((1023/1000),[(0,8,9)])]
def clause0 : Clause := [(terms0.index facts).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 9) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation1 : Relation := .affine (0,2,6,7)
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .affine (1,6,8,9)
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2]

def steps0 : List Step := [.support 0 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [2,
    12] ⟨areaIndex (0,8,9),true,(74229/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[16,
    7,
    10,
    15,
    11,
    8,
    2],⟨areaIndex (2,6,7),true,(33019/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[15,
    7,
    10,
    16,
    1,
    4,
    2],⟨areaIndex (6,8,9),true,(146763/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[14,
    11,
    1],⟨areaIndex (0,2,7),true,(79519/250000)⟩⟩,
    .regular ⟨.polynomial 2,[8,
    7,
    1],⟨areaIndex (1,8,9),true,(332763/1000000)⟩⟩,
    .support 0 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    17] ⟨areaIndex (0,8,9),true,(4771/31250)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[21,
    12,
    15,
    20,
    2,
    13,
    7],⟨areaIndex (2,6,7),true,(26507/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[20,
    12,
    15,
    21,
    1,
    2,
    7],⟨areaIndex (6,8,9),true,(149281/1000000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (6,8,9),true,(149281/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(26507/200000)⟩,
    ⟨areaIndex (0,8,9),true,(4771/31250)⟩,
    ⟨areaIndex (1,8,9),true,(332763/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(79519/250000)⟩,
    ⟨areaIndex (6,8,9),true,(146763/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(33019/250000)⟩,
    ⟨areaIndex (0,8,9),true,(74229/500000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 1,[19,
    16,
    1],⟨areaIndex (0,2,7),true,(63707/200000)⟩⟩,
    .regular ⟨.polynomial 2,[13,
    12,
    1],⟨areaIndex (1,8,9),true,(335281/1000000)⟩⟩,
    .support 0 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    22] ⟨areaIndex (0,8,9),true,(153827/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[26,
    17,
    20,
    25,
    2,
    18,
    12],⟨areaIndex (2,6,7),true,(26523/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[25,
    17,
    20,
    26,
    1,
    2,
    12],⟨areaIndex (6,8,9),true,(149971/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[24,
    21,
    1],⟨areaIndex (0,2,7),true,(63723/200000)⟩⟩,
    .regular ⟨.polynomial 2,[18,
    17,
    1],⟨areaIndex (1,8,9),true,(335971/1000000)⟩⟩,
    .support 0 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    27] ⟨areaIndex (0,8,9),true,(154143/1000000)⟩]
def state1 : List Endpoint := [⟨areaIndex (0,8,9),true,(154143/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(335971/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(63723/200000)⟩,
    ⟨areaIndex (6,8,9),true,(149971/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(26523/200000)⟩,
    ⟨areaIndex (0,8,9),true,(153827/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(335281/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(63707/200000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[31,
    22,
    25,
    30,
    2,
    23,
    17],⟨areaIndex (2,6,7),true,(132629/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[30,
    22,
    25,
    31,
    1,
    2,
    17],⟨areaIndex (6,8,9),true,(1877/12500)⟩⟩,
    .regular ⟨.polynomial 1,[29,
    26,
    1],⟨areaIndex (0,2,7),true,(318629/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[23,
    22,
    1],⟨areaIndex (1,8,9),true,(2101/6250)⟩⟩,
    .support 0 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    32] ⟨areaIndex (0,8,9),true,(15423/100000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[36,
    27,
    30,
    35,
    2,
    28,
    22],⟨areaIndex (2,6,7),true,(16579/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[35,
    27,
    30,
    36,
    1,
    2,
    22],⟨areaIndex (6,8,9),true,(37553/250000)⟩⟩,
    .regular ⟨.polynomial 1,[34,
    31,
    1],⟨areaIndex (0,2,7),true,(39829/125000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (0,2,7),true,(39829/125000)⟩,
    ⟨areaIndex (6,8,9),true,(37553/250000)⟩,
    ⟨areaIndex (2,6,7),true,(16579/125000)⟩,
    ⟨areaIndex (0,8,9),true,(15423/100000)⟩,
    ⟨areaIndex (1,8,9),true,(2101/6250)⟩,
    ⟨areaIndex (0,2,7),true,(318629/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(1877/12500)⟩,
    ⟨areaIndex (2,6,7),true,(132629/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.polynomial 2,[28,
    27,
    1],⟨areaIndex (1,8,9),true,(84053/250000)⟩⟩,
    .support 0 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    37] ⟨areaIndex (0,8,9),true,(77127/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[39,
    31,
    34,
    40,
    0,
    1,
    26],⟨areaIndex (6,8,9),true,(150227/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[31,
    30,
    0],⟨areaIndex (1,8,9),true,(336227/1000000)⟩⟩,
    .support 0 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    40] ⟨areaIndex (0,8,9),true,(154261/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[42,
    34,
    37,
    43,
    0,
    1,
    29],⟨areaIndex (6,8,9),true,(150231/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[34,
    33,
    0],⟨areaIndex (1,8,9),true,(336231/1000000)⟩⟩,
    .support 0 ⟨areaIndex (1,8,9),areaIndex (0,1,8),areaIndex (0,8,9),(1023/1000)⟩ [0,
    43] ⟨areaIndex (0,8,9),true,(154263/1000000)⟩]
def state3 : List Endpoint := [⟨areaIndex (0,8,9),true,(154263/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(336231/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(150231/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(154261/1000000)⟩,
    ⟨areaIndex (1,8,9),true,(336227/1000000)⟩,
    ⟨areaIndex (6,8,9),true,(150227/1000000)⟩,
    ⟨areaIndex (0,8,9),true,(77127/500000)⟩,
    ⟨areaIndex (1,8,9),true,(84053/250000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,8,9,false⟩,[45,
    37,
    40,
    46,
    0,
    1,
    32],⟨areaIndex (6,8,9),true,(18779/125000)⟩⟩,
    .regular ⟨.polynomial 2,[37,
    36,
    0],⟨areaIndex (1,8,9),true,(42029/125000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (1,8,9),true,(42029/125000)⟩,
    ⟨areaIndex (6,8,9),true,(18779/125000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def bounds : List Endpoint := state4

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage29Coordinates.final_holds S ht hg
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
      List.forall_mem_nil _⟩
  have h1 := replayFast_sound hs S.domain.area_vars hc h0 checked0
  have h2 := replayFast_sound hs S.domain.area_vars hc h1 checked1
  have h3 := replayFast_sound hs S.domain.area_vars hc h2 checked2
  have h4 := replayFast_sound hs S.domain.area_vars hc h3 checked3
  have h5 := replayFast_sound hs S.domain.area_vars hc h4 checked4
  exact h5

theorem bound601 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (0,2,7),true,(39829/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound743 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context10.given) :
    (⟨areaIndex (1,8,9),true,(42029/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage29Areas
