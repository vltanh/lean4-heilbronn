module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rpmmmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(284131/1000000)), ((21139/200000),(74379/200000)), ((490521/1000000),(881577/1000000)), ((439141/1000000),(907/1000)), ((28237/200000),(561937/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((217129/500000),(6669/8000)), ((356131/1000000),(7137/10000)), ((107761/500000),(31619/62500)), ((29637/62500),(12476/15625)), ((815021/1000000),(1)), ((119863/1000000),(251499/500000))]

def facts : List SFact :=
  [Bracket.fact (0,1,2) true, Bracket.fact (0,1,9) true, Bracket.fact (0,1,3) true,
   Bracket.fact (0,1,4) true, Bracket.fact (0,1,5) true, Bracket.fact (0,2,9) true,
   Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true,
   Bracket.fact (0,3,9) false, Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false,
   Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,4,5) true,
   Bracket.fact (1,2,9) true, Bracket.fact (1,2,3) true, Bracket.fact (1,2,4) true,
   Bracket.fact (1,2,5) true, Bracket.fact (1,3,9) false, Bracket.fact (1,4,9) false,
   Bracket.fact (1,5,9) false, Bracket.fact (1,3,4) true, Bracket.fact (1,3,5) true,
   Bracket.fact (1,4,5) true, Bracket.fact (2,3,9) false, Bracket.fact (2,4,9) false,
   Bracket.fact (2,5,9) false, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true,
   Bracket.fact (2,4,5) true, Bracket.fact (3,4,9) true, Bracket.fact (3,5,9) true,
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (0,3,8) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(104673283739/250000000000)⟩, ⟨areaIndex (2,5,9),false,(378105040979/500000000000)⟩, ⟨areaIndex (2,4,9),false,(42824644333/62500000000)⟩,
   ⟨areaIndex (2,3,9),false,(401029771623/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(954381547/1000000000)⟩, ⟨areaIndex (1,5,9),false,(94746937361/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(89005106213/100000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(83505973557/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(13457899787/100000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(14271112513/125000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(64961167593/250000000000)⟩, ⟨areaIndex (0,2,4),true,(48907976623/125000000000)⟩,
   ⟨areaIndex (0,2,3),true,(138237781919/500000000000)⟩, ⟨areaIndex (0,1,9),true,(97690862123/1000000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) true false
      [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12])] (104673283739/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (378105040979/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (42824644333/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (401029771623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954381547/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (94746937361/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (89005106213/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (83505973557/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (13457899787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (14271112513/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (64961167593/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (48907976623/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (138237781919/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (97690862123/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (5,8,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 3 2 5 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 4 3 5 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 5 0 3 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 7 0 2 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 3 7 2 5 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 8 0 2 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 0 2 3 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 9 2 3 5 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,5,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,5,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (3,7,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation34 : Relation := .fan (0,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,5,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨0,3,5,8,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 10],⟨areaIndex (2,7,8),false,(156361/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 35, 33],⟨areaIndex (3,5,8),false,(486969/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 23, 14],⟨areaIndex (2,7,9),false,(384211/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 23, 14],⟨areaIndex (2,8,9),false,(384211/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 16, 14],⟨areaIndex (5,7,8),false,(116347/500000)⟩⟩, .regular ⟨.polynomial 5,[44, 38, 43, 39, 14],⟨areaIndex (0,2,8),true,(32303/200000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 2, 29, 26, 25],⟨areaIndex (2,3,8),false,(515901/1000000)⟩⟩, .regular ⟨.polynomial 7,[46, 23, 42, 32, 15],⟨areaIndex (2,3,7),true,(20509/200000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 22, 42, 31, 1],⟨areaIndex (0,3,9),true,(49953/250000)⟩⟩, .regular ⟨.polynomial 9,[45, 26, 0, 27, 18],⟨areaIndex (3,5,9),true,(99543/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 21, 41, 30, 11],⟨areaIndex (0,5,8),true,(181217/1000000)⟩⟩, .regular ⟨.polynomial 11,[33, 1, 30, 29, 15],⟨areaIndex (4,5,9),true,(96727/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(96727/1000000)⟩, ⟨areaIndex (0,5,8),true,(181217/1000000)⟩, ⟨areaIndex (3,5,9),true,(99543/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(49953/250000)⟩, ⟨areaIndex (2,3,7),true,(20509/200000)⟩, ⟨areaIndex (2,3,8),false,(515901/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(32303/200000)⟩, ⟨areaIndex (5,7,8),false,(116347/500000)⟩, ⟨areaIndex (2,8,9),false,(384211/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(384211/1000000)⟩, ⟨areaIndex (3,5,8),false,(486969/1000000)⟩, ⟨areaIndex (2,7,8),false,(156361/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4, 25, 33, 27, 11],⟨areaIndex (3,5,7),true,(113467/500000)⟩⟩, .regular ⟨.polynomial 13,[0, 23, 28, 25, 8],⟨areaIndex (3,7,9),true,(63933/500000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 25, 34, 28, 12],⟨areaIndex (2,8,9),true,(21313/100000)⟩⟩, .regular ⟨.polynomial 15,[39, 25, 0, 30, 14],⟨areaIndex (3,8,9),true,(292707/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 35, 47, 45, 21],⟨areaIndex (0,2,9),true,(34919/250000)⟩⟩, .regular ⟨.polynomial 17,[24, 13, 0, 28, 36],⟨areaIndex (0,8,9),false,(107777/250000)⟩⟩,
   .regular ⟨.polynomial 18,[41, 6, 37, 35, 20],⟨areaIndex (3,5,9),true,(107323/1000000)⟩⟩, .regular ⟨.polynomial 19,[39, 10, 30, 58, 38, 53, 27],⟨areaIndex (2,8,9),true,(263/800)⟩⟩,
   .regular ⟨.polynomial 19,[16, 28, 40, 11, 31, 59, 39],⟨areaIndex (0,3,8),false,(43667/125000)⟩⟩, .regular ⟨.polynomial 20,[32, 49, 5, 48, 2, 47, 27],⟨areaIndex (3,5,8),true,(273017/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[56, 41, 6, 59, 13, 42, 26],⟨areaIndex (0,8,9),true,(60409/200000)⟩⟩, .regular ⟨.polynomial 22,[17, 9, 3, 58, 6, 38, 5],⟨areaIndex (2,3,7),true,(29791/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(29791/200000)⟩, ⟨areaIndex (0,8,9),true,(60409/200000)⟩, ⟨areaIndex (3,5,8),true,(273017/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(43667/125000)⟩, ⟨areaIndex (2,8,9),true,(263/800)⟩, ⟨areaIndex (3,5,9),true,(107323/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(107777/250000)⟩, ⟨areaIndex (0,2,9),true,(34919/250000)⟩, ⟨areaIndex (3,8,9),true,(292707/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(21313/100000)⟩, ⟨areaIndex (3,7,9),true,(63933/500000)⟩, ⟨areaIndex (3,5,7),true,(113467/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[44, 10, 35, 0, 43, 39, 20],⟨areaIndex (3,5,7),true,(153551/500000)⟩⟩, .regular ⟨.polynomial 24,[62, 9, 44, 59, 8, 3, 32],⟨areaIndex (2,3,8),true,(349739/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[65, 36, 49, 56, 9, 41, 25],⟨areaIndex (0,3,9),true,(302831/1000000)⟩⟩, .regular ⟨.polynomial 26,[52, 37, 47, 13, 1, 39, 24],⟨areaIndex (3,5,8),true,(35449/125000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 35, 39],⟨areaIndex (0,8,9),false,(5249/12500)⟩⟩, .regular ⟨.polynomial 27,[18, 6, 40],⟨areaIndex (0,5,9),true,(381131/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 51, 5],⟨areaIndex (2,3,5),true,(735057/1000000)⟩⟩, .regular ⟨.polynomial 29,[35, 34, 50],⟨areaIndex (3,5,9),false,(165353/250000)⟩⟩,
   .regular ⟨.polynomial 30,[52, 33, 12],⟨areaIndex (5,8,9),false,(334461/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 17, 0],⟨areaIndex (3,5,9),true,(120919/500000)⟩⟩,
   .regular ⟨.polynomial 32,[49, 20, 44],⟨areaIndex (3,8,9),true,(156933/500000)⟩⟩, .support 33 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [15, 6] ⟨areaIndex (0,2,9),true,(38761/200000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(38761/200000)⟩, ⟨areaIndex (3,8,9),true,(156933/500000)⟩, ⟨areaIndex (3,5,9),true,(120919/500000)⟩,
   ⟨areaIndex (5,8,9),false,(334461/1000000)⟩, ⟨areaIndex (3,5,9),false,(165353/250000)⟩, ⟨areaIndex (2,3,5),true,(735057/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(381131/500000)⟩, ⟨areaIndex (0,8,9),false,(5249/12500)⟩, ⟨areaIndex (3,5,8),true,(35449/125000)⟩,
   ⟨areaIndex (0,3,9),true,(302831/1000000)⟩, ⟨areaIndex (2,3,8),true,(349739/1000000)⟩, ⟨areaIndex (3,5,7),true,(153551/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[44, 8, 25, 70, 9, 6],⟨areaIndex (0,8,9),true,(60797/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[16, 52, 67, 72, 10, 2],⟨areaIndex (3,7,9),true,(10261/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[39, 49, 18, 58, 77, 46, 11],⟨areaIndex (0,3,8),false,(38491/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[40, 50, 19, 59, 76, 9],⟨areaIndex (0,5,8),true,(47403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[41, 51, 20, 60, 4, 47],⟨areaIndex (0,8,9),false,(375671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[42, 52, 21, 61, 10, 7],⟨areaIndex (3,5,8),true,(300937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[43, 53, 22, 62, 45, 10],⟨areaIndex (3,8,9),false,(121001/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,8, true⟩,[0, 53, 5, 58, 77, 6],⟨areaIndex (0,7,8),true,(56009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,8, false⟩,[1, 54, 6, 59, 2, 55],⟨areaIndex (5,7,8),true,(111433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,0,8, false⟩,[12, 55, 57, 0, 5, 4],⟨areaIndex (0,7,8),false,(11403/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,0,9, false⟩,[13, 56, 58, 1, 16, 9],⟨areaIndex (0,7,9),true,(296479/1000000)⟩⟩, .regular ⟨.polynomial 34,[82, 3, 62],⟨areaIndex (0,3,8),true,(149009/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(149009/500000)⟩, ⟨areaIndex (0,7,9),true,(296479/1000000)⟩, ⟨areaIndex (0,7,8),false,(11403/100000)⟩,
   ⟨areaIndex (5,7,8),true,(111433/1000000)⟩, ⟨areaIndex (0,7,8),true,(56009/500000)⟩, ⟨areaIndex (3,8,9),false,(121001/250000)⟩,
   ⟨areaIndex (3,5,8),true,(300937/1000000)⟩, ⟨areaIndex (0,8,9),false,(375671/1000000)⟩, ⟨areaIndex (0,5,8),true,(47403/250000)⟩,
   ⟨areaIndex (0,3,8),false,(38491/125000)⟩, ⟨areaIndex (3,7,9),true,(10261/62500)⟩, ⟨areaIndex (0,8,9),true,(60797/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[9, 4, 63],⟨areaIndex (0,3,7),false,(10291/100000)⟩⟩, .regular ⟨.polynomial 35,[9, 5, 4],⟨areaIndex (0,5,7),true,(413063/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 3, 62],⟨areaIndex (0,5,9),true,(401271/500000)⟩⟩, .regular ⟨.polynomial 37,[3, 1, 59, 5, 2],⟨areaIndex (0,5,8),true,(27619/125000)⟩⟩,
   .regular ⟨.polynomial 38,[60, 11, 4, 1, 0],⟨areaIndex (0,3,9),false,(206991/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 12, 0, 7, 6],⟨areaIndex (0,3,8),false,(144811/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(144811/500000)⟩, ⟨areaIndex (0,3,9),false,(206991/500000)⟩, ⟨areaIndex (0,5,8),true,(27619/125000)⟩,
   ⟨areaIndex (0,5,9),true,(401271/500000)⟩, ⟨areaIndex (0,5,7),true,(413063/1000000)⟩, ⟨areaIndex (0,3,7),false,(10291/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  exact false_of_endpoints (l := 6) (u := 0)
    (index := areaIndex (0,3,8)) (low := (149009/500000))
    (high := (144811/500000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmppStage0
