module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppppmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((96917/250000),(168467/200000)), ((75939/500000),(589857/1000000)), ((558911/1000000),(440339/500000)), ((576859/1000000),(907/1000)), ((558911/1000000),(440339/500000)), ((576859/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((75939/500000),(298121/500000)), ((8011/62500),(10958/15625)), ((89479/250000),(393839/500000)), ((71373/250000),(146819/200000)), ((180841/250000),(1)), ((127601/1000000),(105227/200000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (5,8,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(147030327797/200000000000)⟩, ⟨areaIndex (2,4,9),false,(441089/1000000)⟩, ⟨areaIndex (2,4,5),false,(440339/500000)⟩,
   ⟨areaIndex (2,3,9),false,(343784325511/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(948021277/1000000000)⟩, ⟨areaIndex (1,5,9),false,(92803033153/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(796184182167/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩, ⟨areaIndex (0,2,9),false,(3328036709/5000000000)⟩,
   ⟨areaIndex (0,2,4),false,(440339/500000)⟩, ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(59661/500000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(10071595713/100000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (147030327797/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (441089/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (343784325511/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (948021277/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (92803033153/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (796184182167/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492937673/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (3328036709/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (89928404287/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59661/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (10071595713/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨9,1,2,3,7⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 2 5 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 4 2 3 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 4 2 5 7 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 4 5 7 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 5 1 3 7 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 7 1 2 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 3 8 1 2 5 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 0 2 3 4

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 8 1 2 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 8 2 3 5 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 8 9 2 3 5 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 8 9 2 4 5 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,5,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,5,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (5,7,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((1),[(2,8,9),(2,3,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(2,3,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 8) (c := 4) (d := 3) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (1,3,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,7) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 11],⟨areaIndex (2,7,8),false,(67651/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 25, 23],⟨areaIndex (4,5,7),false,(254339/500000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 24, 15],⟨areaIndex (2,7,9),false,(22697/62500)⟩⟩, .regular ⟨.polynomial 3,[3, 24, 15],⟨areaIndex (2,8,9),false,(22697/62500)⟩⟩,
   .regular ⟨.polynomial 4,[50, 30, 49, 41, 12],⟨areaIndex (1,2,3),true,(109961/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 25, 48, 42, 13],⟨areaIndex (1,2,5),true,(109961/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 29, 48, 35, 15],⟨areaIndex (2,3,8),true,(6943/62500)⟩⟩, .regular ⟨.polynomial 7,[36, 27, 33, 32, 11],⟨areaIndex (2,4,9),true,(15543/100000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 5, 34, 30, 28],⟨areaIndex (2,3,7),false,(483613/1000000)⟩⟩, .regular ⟨.polynomial 9,[33, 29, 1, 31, 11],⟨areaIndex (2,7,9),true,(236273/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 7, 2, 32, 30],⟨areaIndex (2,4,7),false,(55001/125000)⟩⟩, .regular ⟨.polynomial 10,[34, 31, 3, 32, 13],⟨areaIndex (2,8,9),true,(122527/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(122527/1000000)⟩, ⟨areaIndex (2,4,7),false,(55001/125000)⟩, ⟨areaIndex (2,7,9),true,(236273/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(483613/1000000)⟩, ⟨areaIndex (2,4,9),true,(15543/100000)⟩, ⟨areaIndex (2,3,8),true,(6943/62500)⟩,
   ⟨areaIndex (1,2,5),true,(109961/1000000)⟩, ⟨areaIndex (1,2,3),true,(109961/1000000)⟩, ⟨areaIndex (2,8,9),false,(22697/62500)⟩,
   ⟨areaIndex (2,7,9),false,(22697/62500)⟩, ⟨areaIndex (4,5,7),false,(254339/500000)⟩, ⟨areaIndex (2,7,8),false,(67651/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[6, 25, 43, 34, 12],⟨areaIndex (1,5,7),true,(5181/40000)⟩⟩, .regular ⟨.polynomial 12,[51, 24, 43, 3, 12],⟨areaIndex (1,7,9),true,(113163/500000)⟩⟩,
   .regular ⟨.polynomial 13,[41, 27, 36, 29, 11],⟨areaIndex (3,5,7),true,(285797/1000000)⟩⟩, .regular ⟨.polynomial 14,[42, 26, 5, 31, 14],⟨areaIndex (3,7,9),true,(354173/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 14, 38, 30, 40],⟨areaIndex (5,7,8),false,(107843/500000)⟩⟩, .regular ⟨.polynomial 16,[41, 28, 7, 31, 16],⟨areaIndex (4,7,9),true,(354173/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[40, 29, 37, 31, 15],⟨areaIndex (5,7,8),true,(19053/200000)⟩⟩, .regular ⟨.polynomial 18,[12, 0, 40, 35, 18],⟨areaIndex (3,5,8),true,(269987/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 31, 8, 36, 19],⟨areaIndex (3,8,9),true,(6423/40000)⟩⟩, .regular ⟨.polynomial 20,[44, 2, 42, 35, 20],⟨areaIndex (4,5,8),true,(257251/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 33, 36, 34, 5],⟨areaIndex (4,8,9),true,(75511/500000)⟩⟩, .regular ⟨.polynomial 22,[60, 7, 9, 49, 20],⟨areaIndex (1,3,9),true,(7433/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(7433/50000)⟩, ⟨areaIndex (4,8,9),true,(75511/500000)⟩, ⟨areaIndex (4,5,8),true,(257251/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(6423/40000)⟩, ⟨areaIndex (3,5,8),true,(269987/1000000)⟩, ⟨areaIndex (5,7,8),true,(19053/200000)⟩,
   ⟨areaIndex (4,7,9),true,(354173/1000000)⟩, ⟨areaIndex (5,7,8),false,(107843/500000)⟩, ⟨areaIndex (3,7,9),true,(354173/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(285797/1000000)⟩, ⟨areaIndex (1,7,9),true,(113163/500000)⟩, ⟨areaIndex (1,5,7),true,(5181/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[46, 0, 37, 19, 44, 59, 31],⟨areaIndex (2,7,9),true,(120771/500000)⟩⟩, .regular ⟨.polynomial 24,[9, 64, 0, 61, 51, 58, 16],⟨areaIndex (1,4,9),true,(90389/250000)⟩⟩,
   .regular ⟨.polynomial 25,[48, 0, 39, 65, 46, 59, 23],⟨areaIndex (1,4,5),true,(242333/500000)⟩⟩, .regular ⟨.polynomial 26,[38, 0, 39, 60, 40, 59, 33],⟨areaIndex (5,7,8),true,(3127/31250)⟩⟩,
   .regular ⟨.polynomial 27,[63, 48, 12, 22, 4, 50, 32],⟨areaIndex (1,7,9),true,(129953/500000)⟩⟩, .regular ⟨.polynomial 28,[23, 13, 49, 64, 66, 14, 34],⟨areaIndex (2,3,7),true,(279247/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 9, 50, 64, 67, 10, 35],⟨areaIndex (2,3,8),true,(115629/1000000)⟩⟩, .regular ⟨.polynomial 30,[60, 71, 72, 50, 75, 47, 41],⟨areaIndex (4,7,8),true,(3781/40000)⟩⟩,
   .regular ⟨.polynomial 31,[37, 31, 26, 43, 69, 4, 52],⟨areaIndex (1,7,8),false,(9549/62500)⟩⟩, .regular ⟨.polynomial 32,[61, 44, 53, 49, 36, 16, 32],⟨areaIndex (3,5,9),true,(203007/500000)⟩⟩,
   .regular ⟨.polynomial 33,[62, 45, 56, 13, 4, 46, 30],⟨areaIndex (3,5,7),true,(290361/1000000)⟩⟩, .regular ⟨.polynomial 34,[60, 46, 57, 12, 59, 47, 33],⟨areaIndex (2,8,9),true,(205501/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(205501/1000000)⟩, ⟨areaIndex (3,5,7),true,(290361/1000000)⟩, ⟨areaIndex (3,5,9),true,(203007/500000)⟩,
   ⟨areaIndex (1,7,8),false,(9549/62500)⟩, ⟨areaIndex (4,7,8),true,(3781/40000)⟩, ⟨areaIndex (2,3,8),true,(115629/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(279247/1000000)⟩, ⟨areaIndex (1,7,9),true,(129953/500000)⟩, ⟨areaIndex (5,7,8),true,(3127/31250)⟩,
   ⟨areaIndex (1,4,5),true,(242333/500000)⟩, ⟨areaIndex (1,4,9),true,(90389/250000)⟩, ⟨areaIndex (2,7,9),true,(120771/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[40, 56, 2],⟨areaIndex (2,3,9),true,(18999/125000)⟩⟩, .regular ⟨.polynomial 35,[41, 40, 57],⟨areaIndex (3,5,9),false,(298903/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 57, 54],⟨areaIndex (2,3,7),true,(301629/1000000)⟩⟩, .regular ⟨.polynomial 37,[41, 40, 59],⟨areaIndex (4,5,9),false,(627767/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 52, 51],⟨areaIndex (5,7,9),true,(17879/62500)⟩⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (2,3,9), areaIndex (2,3,8), (1023/1000)⟩ [5, 44] ⟨areaIndex (2,3,8),true,(136441/1000000)⟩,
   .regular ⟨.polynomial 40,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[50, 8, 30, 78, 80, 6, 63],⟨areaIndex (2,7,9),true,(270831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[49, 3, 15, 31, 80, 62, 61],⟨areaIndex (3,4,7),true,(75167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[34, 13, 64, 68, 8, 62, 29],⟨areaIndex (3,8,9),true,(80437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, false⟩,[46, 5, 2, 68, 49, 8],⟨areaIndex (3,7,9),false,(52917/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, false⟩,[47, 6, 3, 69, 48, 7],⟨areaIndex (4,7,9),false,(7433/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(7433/15625)⟩, ⟨areaIndex (3,7,9),false,(52917/125000)⟩, ⟨areaIndex (3,8,9),true,(80437/500000)⟩,
   ⟨areaIndex (3,4,7),true,(75167/500000)⟩, ⟨areaIndex (2,7,9),true,(270831/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,8),true,(136441/1000000)⟩, ⟨areaIndex (5,7,9),true,(17879/62500)⟩, ⟨areaIndex (4,5,9),false,(627767/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(301629/1000000)⟩, ⟨areaIndex (3,5,9),false,(298903/500000)⟩, ⟨areaIndex (2,3,9),true,(18999/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,1,7, true⟩,[1, 59, 2, 64, 83, 19],⟨areaIndex (1,7,8),true,(29597/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,2,7, true⟩,[2, 60, 3, 65, 10, 5],⟨areaIndex (2,7,8),true,(393/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,4,7, false⟩,[3, 61, 4, 66, 5, 32],⟨areaIndex (4,7,8),true,(110831/1000000)⟩⟩, .regular ⟨.polynomial 0,[1, 62],⟨areaIndex (2,5,9),true,(72561/100000)⟩⟩,
   .regular ⟨.polynomial 41,[86, 3, 68],⟨areaIndex (1,3,7),true,(76097/250000)⟩⟩, .regular ⟨.polynomial 42,[11, 3, 69],⟨areaIndex (2,3,7),true,(355201/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[77, 4, 3],⟨areaIndex (2,4,7),true,(329591/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 3, 18, 77, 12],⟨areaIndex (2,7,9),true,(299749/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[94, 67, 7, 0, 55],⟨areaIndex (1,7,9),true,(326201/1000000)⟩⟩, .regular ⟨.polynomial 44,[4, 68, 0, 73, 24],⟨areaIndex (3,7,9),true,(383841/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 0, 2, 13, 10],⟨areaIndex (2,3,7),true,(72133/200000)⟩⟩, .regular ⟨.polynomial 14,[0, 70, 3, 75, 12],⟨areaIndex (2,7,8),true,(72541/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(72541/500000)⟩, ⟨areaIndex (2,3,7),true,(72133/200000)⟩, ⟨areaIndex (3,7,9),true,(383841/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(326201/1000000)⟩, ⟨areaIndex (2,7,9),true,(299749/1000000)⟩, ⟨areaIndex (2,4,7),true,(329591/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(355201/1000000)⟩, ⟨areaIndex (1,3,7),true,(76097/250000)⟩, ⟨areaIndex (2,5,9),true,(72561/100000)⟩,
   ⟨areaIndex (4,7,8),true,(110831/1000000)⟩, ⟨areaIndex (2,7,8),true,(393/3125)⟩, ⟨areaIndex (1,7,8),true,(29597/250000)⟩] ++ state3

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
  exact false_of_endpoints (l := 0) (u := 59)
    (index := areaIndex (2,7,8)) (low := (72541/500000))
    (high := (67651/500000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmpmpStage0
