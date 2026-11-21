module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rpmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(692393/1000000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((52917/500000),(87253/100000)), ((214453/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((158757/500000),(907/1000)), ((121299/1000000),(396223/500000)), ((52917/500000),(695331/1000000)), ((7721/62500),(34201/40000)), ((156737/200000),(1)), ((177419/1000000),(119149/157000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(434706281/500000000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩,
   ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩, ⟨areaIndex (0,4,9),false,(10909519949/12500000000)⟩,
   ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,3,4),false,(423754219673/500000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(57734733/250000000)⟩, ⟨areaIndex (0,1,9),true,(20199922179/200000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(76245780327/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (434706281/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (76497038633/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495078719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (10909519949/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (423754219673/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (57734733/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (20199922179/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (76245780327/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 4 5 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 4 7 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 5 7 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 3 5 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 5 7 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 5 0 3 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 7 0 1 3 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 7 0 3 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 7 0 4 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 0 2 3 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 0 3 4 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 0 3 4 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 0 4 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 8 9 0 3 4 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 8 9 0 3 5 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,5,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,4,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (2,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 4 3 5 7 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 8 0 3 5 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation44 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,5,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (2,7,8,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (0,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((1),[(2,5,7),(0,5,7)]), ((1023/1000),[(2,5,7)]), ((1023/1000),[(0,2,7)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation49 : Relation := .affine (2,3,4,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 46, 24],⟨areaIndex (0,4,7),false,(661509/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 43, 24],⟨areaIndex (0,3,8),false,(661509/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 48, 23],⟨areaIndex (0,5,7),false,(692701/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 45, 16],⟨areaIndex (0,8,9),false,(343381/500000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 51, 55, 53, 13],⟨areaIndex (0,2,5),true,(13129/125000)⟩⟩, .regular ⟨.polynomial 5,[52, 47, 50, 49, 12],⟨areaIndex (0,5,8),true,(10677/100000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 33, 1, 41, 14],⟨areaIndex (1,2,5),true,(53537/500000)⟩⟩, .regular ⟨.polynomial 7,[56, 29, 55, 40, 8],⟨areaIndex (0,3,9),true,(98939/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 29, 54, 42, 14],⟨areaIndex (2,3,7),true,(97893/1000000)⟩⟩, .regular ⟨.polynomial 9,[60, 36, 48, 2, 11],⟨areaIndex (0,2,5),true,(71243/500000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 21, 49, 22, 7],⟨areaIndex (5,8,9),true,(107509/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 31, 38, 36, 11],⟨areaIndex (4,5,9),true,(93731/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(93731/1000000)⟩, ⟨areaIndex (5,8,9),true,(107509/1000000)⟩, ⟨areaIndex (0,2,5),true,(71243/500000)⟩,
   ⟨areaIndex (2,3,7),true,(97893/1000000)⟩, ⟨areaIndex (0,3,9),true,(98939/1000000)⟩, ⟨areaIndex (1,2,5),true,(53537/500000)⟩,
   ⟨areaIndex (0,5,8),true,(10677/100000)⟩, ⟨areaIndex (0,2,5),true,(13129/125000)⟩, ⟨areaIndex (0,8,9),false,(343381/500000)⟩,
   ⟨areaIndex (0,5,7),false,(692701/1000000)⟩, ⟨areaIndex (0,3,8),false,(661509/1000000)⟩, ⟨areaIndex (0,4,7),false,(661509/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 39, 51, 47, 14],⟨areaIndex (0,2,9),true,(1727/12500)⟩⟩, .regular ⟨.polynomial 13,[28, 5, 2, 61, 1, 58, 19],⟨areaIndex (4,8,9),true,(125143/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 6, 24, 62, 0, 60, 12],⟨areaIndex (4,7,9),true,(12907/100000)⟩⟩, .regular ⟨.polynomial 15,[27, 7, 25, 62, 4, 61, 13],⟨areaIndex (5,7,9),true,(126591/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 64, 34, 60, 36, 59, 21],⟨areaIndex (3,5,7),true,(140301/1000000)⟩⟩, .regular ⟨.polynomial 17,[29, 58, 27, 61, 1, 59, 16],⟨areaIndex (5,8,9),true,(128439/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 45, 36, 8, 10, 47, 18],⟨areaIndex (0,7,9),true,(54587/500000)⟩⟩, .regular ⟨.polynomial 19,[71, 48, 66, 55, 70, 10, 22],⟨areaIndex (0,2,7),true,(58673/500000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 32, 62, 3, 65, 36, 17],⟨areaIndex (3,4,8),true,(37367/250000)⟩⟩, .regular ⟨.polynomial 21,[63, 5, 58, 37, 62, 33, 18],⟨areaIndex (4,8,9),true,(147627/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[71, 6, 68, 49, 2, 42, 26],⟨areaIndex (2,3,7),true,(119141/1000000)⟩⟩, .regular ⟨.polynomial 23,[71, 35, 48, 61, 67, 42, 29],⟨areaIndex (4,7,8),true,(93137/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(93137/1000000)⟩, ⟨areaIndex (2,3,7),true,(119141/1000000)⟩, ⟨areaIndex (4,8,9),true,(147627/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(37367/250000)⟩, ⟨areaIndex (0,2,7),true,(58673/500000)⟩, ⟨areaIndex (0,7,9),true,(54587/500000)⟩,
   ⟨areaIndex (5,8,9),true,(128439/1000000)⟩, ⟨areaIndex (3,5,7),true,(140301/1000000)⟩, ⟨areaIndex (5,7,9),true,(126591/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(12907/100000)⟩, ⟨areaIndex (4,8,9),true,(125143/1000000)⟩, ⟨areaIndex (0,2,9),true,(1727/12500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[72, 34, 46, 62, 16, 0, 29],⟨areaIndex (3,7,8),true,(94419/1000000)⟩⟩, .regular ⟨.polynomial 25,[69, 35, 13, 63, 66, 37, 29],⟨areaIndex (4,7,8),true,(46607/500000)⟩⟩,
   .regular ⟨.polynomial 26,[74, 36, 69, 43, 72, 4, 22],⟨areaIndex (3,4,7),true,(151753/1000000)⟩⟩, .regular ⟨.polynomial 27,[74, 37, 67, 44, 73, 9, 23],⟨areaIndex (3,5,7),true,(74577/500000)⟩⟩,
   .regular ⟨.polynomial 28,[34, 74, 0],⟨areaIndex (0,5,7),false,(636547/1000000)⟩⟩, .regular ⟨.polynomial 29,[75, 67, 4],⟨areaIndex (0,3,8),true,(280419/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[72, 35, 8],⟨areaIndex (0,8,9),false,(126427/200000)⟩⟩, .regular ⟨.polynomial 31,[25, 69, 43],⟨areaIndex (0,5,7),true,(29277/100000)⟩⟩,
   .regular ⟨.polynomial 32,[70, 13, 42],⟨areaIndex (0,8,9),true,(147587/500000)⟩⟩, .regular ⟨.polynomial 33,[10, 59, 8],⟨areaIndex (2,3,8),true,(958/3125)⟩⟩,
   .regular ⟨.polynomial 34,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 35,[67],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,8),true,(958/3125)⟩,
   ⟨areaIndex (0,8,9),true,(147587/500000)⟩, ⟨areaIndex (0,5,7),true,(29277/100000)⟩, ⟨areaIndex (0,8,9),false,(126427/200000)⟩,
   ⟨areaIndex (0,3,8),true,(280419/1000000)⟩, ⟨areaIndex (0,5,7),false,(636547/1000000)⟩, ⟨areaIndex (3,5,7),true,(74577/500000)⟩,
   ⟨areaIndex (3,4,7),true,(151753/1000000)⟩, ⟨areaIndex (4,7,8),true,(46607/500000)⟩, ⟨areaIndex (3,7,8),true,(94419/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,5, true⟩,[43, 15, 78, 6, 83, 80],⟨areaIndex (0,5,8),true,(53463/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[43, 9, 5, 83, 24, 70, 64],⟨areaIndex (2,7,9),true,(82137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[9, 50, 76, 1, 86, 63, 11],⟨areaIndex (3,4,8),true,(7627/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[10, 51, 77, 2, 86, 11],⟨areaIndex (3,5,8),true,(7903/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[11, 52, 78, 3, 81, 28, 25],⟨areaIndex (4,8,9),true,(93683/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[10, 51, 22, 79, 89, 2, 63],⟨areaIndex (3,4,7),true,(12393/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[11, 52, 23, 80, 89, 2, 62],⟨areaIndex (3,5,7),true,(46799/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[8, 3, 71, 9, 8],⟨areaIndex (2,3,8),false,(10743/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 19, 70, 21, 76, 69, 59],⟨areaIndex (4,5,7),true,(59271/500000)⟩⟩, .regular ⟨.polynomial 36,[20, 19],⟨areaIndex (0,3,4),true,(694483/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 58],⟨areaIndex (0,3,5),true,(694269/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 59],⟨areaIndex (2,3,5),true,(694269/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(694269/1000000)⟩, ⟨areaIndex (0,3,5),true,(694269/1000000)⟩, ⟨areaIndex (0,3,4),true,(694483/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(59271/500000)⟩, ⟨areaIndex (2,3,8),false,(10743/15625)⟩, ⟨areaIndex (3,5,7),true,(46799/250000)⟩,
   ⟨areaIndex (3,4,7),true,(12393/62500)⟩, ⟨areaIndex (4,8,9),true,(93683/500000)⟩, ⟨areaIndex (3,5,8),true,(7903/62500)⟩,
   ⟨areaIndex (3,4,8),true,(7627/40000)⟩, ⟨areaIndex (2,7,9),true,(82137/500000)⟩, ⟨areaIndex (0,5,8),true,(53463/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[55, 94, 6],⟨areaIndex (0,4,7),false,(556221/1000000)⟩⟩, .regular ⟨.polynomial 1,[56, 91, 10],⟨areaIndex (0,3,8),false,(281917/500000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 96, 7],⟨areaIndex (0,5,7),false,(119701/200000)⟩⟩, .regular ⟨.polynomial 39,[77, 13, 61],⟨areaIndex (2,8,9),true,(175137/500000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 94, 22, 96, 59],⟨areaIndex (0,5,8),true,(21391/200000)⟩⟩, .regular ⟨.polynomial 6,[106, 80, 43, 88, 61],⟨areaIndex (1,2,5),true,(112093/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[103, 76, 8, 87, 18],⟨areaIndex (0,3,9),true,(119367/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 77, 88, 80, 19],⟨areaIndex (3,5,9),true,(101547/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[107, 83, 95, 2, 58],⟨areaIndex (0,2,5),true,(146061/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 41, 96, 69, 6],⟨areaIndex (5,8,9),true,(6523/50000)⟩⟩,
   .regular ⟨.polynomial 11,[90, 2, 85, 83, 23],⟨areaIndex (4,5,9),true,(25599/250000)⟩⟩, .regular ⟨.polynomial 14,[33, 4, 69, 13, 18, 105, 9],⟨areaIndex (4,7,9),true,(41297/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(41297/250000)⟩, ⟨areaIndex (4,5,9),true,(25599/250000)⟩, ⟨areaIndex (5,8,9),true,(6523/50000)⟩,
   ⟨areaIndex (0,2,5),true,(146061/1000000)⟩, ⟨areaIndex (3,5,9),true,(101547/1000000)⟩, ⟨areaIndex (0,3,9),true,(119367/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(112093/1000000)⟩, ⟨areaIndex (0,5,8),true,(21391/200000)⟩, ⟨areaIndex (2,8,9),true,(175137/500000)⟩,
   ⟨areaIndex (0,5,7),false,(119701/200000)⟩, ⟨areaIndex (0,3,8),false,(281917/500000)⟩, ⟨areaIndex (0,4,7),false,(556221/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[72, 5, 70, 13, 2, 106, 10],⟨areaIndex (5,7,9),true,(155721/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 103, 73, 15, 36, 105, 12],⟨areaIndex (3,5,8),true,(163203/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[74, 103, 72, 106, 1, 104, 13],⟨areaIndex (5,8,9),true,(78811/500000)⟩⟩, .regular ⟨.polynomial 18,[109, 90, 81, 6, 8, 92, 28],⟨areaIndex (0,7,9),true,(61427/500000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 76, 106, 21, 34, 19, 13],⟨areaIndex (3,4,8),true,(96271/500000)⟩⟩, .regular ⟨.polynomial 21,[107, 4, 32, 20, 106, 77, 14],⟨areaIndex (4,8,9),true,(95249/500000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 76, 10, 104, 11, 78, 70],⟨areaIndex (3,7,8),true,(96861/1000000)⟩⟩, .regular ⟨.polynomial 25,[111, 77, 8, 105, 108, 79, 71],⟨areaIndex (4,7,8),true,(94131/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[114, 106, 1],⟨areaIndex (0,3,8),true,(282861/1000000)⟩⟩, .regular ⟨.polynomial 30,[111, 74, 3],⟨areaIndex (0,8,9),false,(36829/62500)⟩⟩,
   .regular ⟨.polynomial 31,[17, 108, 82],⟨areaIndex (0,5,7),true,(58591/200000)⟩⟩, .regular ⟨.polynomial 32,[109, 7, 81],⟨areaIndex (0,8,9),true,(154427/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(154427/500000)⟩, ⟨areaIndex (0,5,7),true,(58591/200000)⟩, ⟨areaIndex (0,8,9),false,(36829/62500)⟩,
   ⟨areaIndex (0,3,8),true,(282861/1000000)⟩, ⟨areaIndex (4,7,8),true,(94131/1000000)⟩, ⟨areaIndex (3,7,8),true,(96861/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(95249/500000)⟩, ⟨areaIndex (3,4,8),true,(96271/500000)⟩, ⟨areaIndex (0,7,9),true,(61427/500000)⟩,
   ⟨areaIndex (5,8,9),true,(78811/500000)⟩, ⟨areaIndex (3,5,8),true,(163203/1000000)⟩, ⟨areaIndex (5,7,9),true,(155721/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 43 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [20, 2] ⟨areaIndex (0,2,9),true,(14851/100000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,5, true⟩,[80, 8, 115, 4, 26, 117],⟨areaIndex (0,5,8),true,(107223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[80, 31, 3, 120, 1, 107, 101],⟨areaIndex (2,7,9),true,(84217/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[80, 9, 3, 117, 79, 16],⟨areaIndex (5,8,9),false,(437877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[25, 88, 114, 2, 30, 101, 34],⟨areaIndex (3,4,8),true,(8213/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[26, 89, 115, 3, 118, 18, 17],⟨areaIndex (4,8,9),true,(51393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[8, 88, 14, 116, 32, 1, 100],⟨areaIndex (3,4,7),true,(105673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[9, 89, 15, 117, 32, 17, 23],⟨areaIndex (3,5,7),true,(207947/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 12],⟨areaIndex (0,3,4),true,(348921/500000)⟩⟩, .regular ⟨.polynomial 37,[14, 93],⟨areaIndex (0,3,5),true,(696711/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 94],⟨areaIndex (2,3,5),true,(696711/1000000)⟩⟩, .regular ⟨.polynomial 0,[90, 129, 4],⟨areaIndex (0,4,7),false,(543163/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(543163/1000000)⟩, ⟨areaIndex (2,3,5),true,(696711/1000000)⟩, ⟨areaIndex (0,3,5),true,(696711/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(348921/500000)⟩, ⟨areaIndex (3,5,7),true,(207947/1000000)⟩, ⟨areaIndex (3,4,7),true,(105673/500000)⟩,
   ⟨areaIndex (4,8,9),true,(51393/250000)⟩, ⟨areaIndex (3,4,8),true,(8213/40000)⟩, ⟨areaIndex (5,8,9),false,(437877/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(84217/500000)⟩, ⟨areaIndex (0,5,8),true,(107223/1000000)⟩, ⟨areaIndex (0,2,9),true,(14851/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 1,[91, 126, 7],⟨areaIndex (0,3,8),false,(8581/15625)⟩⟩, .regular ⟨.polynomial 2,[91, 131, 5],⟨areaIndex (0,5,7),false,(288877/500000)⟩⟩,
   .regular ⟨.polynomial 3,[91, 128, 8],⟨areaIndex (0,8,9),false,(57419/100000)⟩⟩, .regular ⟨.polynomial 39,[113, 12, 97],⟨areaIndex (2,8,9),true,(177217/500000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 130, 19, 132, 95],⟨areaIndex (0,5,8),true,(107491/1000000)⟩⟩, .regular ⟨.polynomial 6,[142, 116, 32, 124, 97],⟨areaIndex (1,2,5),true,(112573/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[139, 112, 9, 123, 54],⟨areaIndex (0,3,9),true,(119801/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 113, 124, 116, 55],⟨areaIndex (3,5,9),true,(50931/500000)⟩⟩,
   .regular ⟨.polynomial 9,[143, 119, 131, 2, 94],⟨areaIndex (0,2,5),true,(146403/1000000)⟩⟩, .regular ⟨.polynomial 11,[125, 1, 120, 118, 58],⟨areaIndex (4,5,9),true,(102493/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[122, 104, 6, 106, 18],⟨areaIndex (2,7,8),true,(95029/1000000)⟩⟩, .regular ⟨.polynomial 14,[27, 4, 105, 14, 17, 141, 10],⟨areaIndex (4,7,9),true,(2169/12500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(2169/12500)⟩, ⟨areaIndex (2,7,8),true,(95029/1000000)⟩, ⟨areaIndex (4,5,9),true,(102493/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(146403/1000000)⟩, ⟨areaIndex (3,5,9),true,(50931/500000)⟩, ⟨areaIndex (0,3,9),true,(119801/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(112573/1000000)⟩, ⟨areaIndex (0,5,8),true,(107491/1000000)⟩, ⟨areaIndex (2,8,9),true,(177217/500000)⟩,
   ⟨areaIndex (0,8,9),false,(57419/100000)⟩, ⟨areaIndex (0,5,7),false,(288877/500000)⟩, ⟨areaIndex (0,3,8),false,(8581/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[108, 5, 106, 14, 33, 142, 11],⟨areaIndex (5,7,9),true,(164961/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 139, 109, 16, 30, 141, 13],⟨areaIndex (3,5,8),true,(171673/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[110, 139, 108, 142, 1, 140, 14],⟨areaIndex (5,8,9),true,(81497/500000)⟩⟩, .regular ⟨.polynomial 18,[145, 126, 117, 6, 8, 128, 64],⟨areaIndex (0,7,9),true,(123023/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 110, 8, 138, 9, 112, 104],⟨areaIndex (3,7,8),true,(48599/500000)⟩⟩, .regular ⟨.polynomial 25,[145, 111, 7, 139, 142, 113, 105],⟨areaIndex (4,7,8),true,(47071/500000)⟩⟩,
   .regular ⟨.polynomial 29,[148, 140, 1],⟨areaIndex (0,3,8),true,(141599/500000)⟩⟩, .regular ⟨.polynomial 31,[14, 141, 115],⟨areaIndex (0,5,7),true,(293491/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[142, 4, 114],⟨areaIndex (0,8,9),true,(309023/1000000)⟩⟩, .regular ⟨.polynomial 45,[133, 10, 117],⟨areaIndex (2,5,7),true,(281029/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 31, 116],⟨areaIndex (2,8,9),true,(356463/1000000)⟩⟩, .support 43 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 20] ⟨areaIndex (0,2,9),true,(156387/1000000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(156387/1000000)⟩, ⟨areaIndex (2,8,9),true,(356463/1000000)⟩, ⟨areaIndex (2,5,7),true,(281029/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(309023/1000000)⟩, ⟨areaIndex (0,5,7),true,(293491/1000000)⟩, ⟨areaIndex (0,3,8),true,(141599/500000)⟩,
   ⟨areaIndex (4,7,8),true,(47071/500000)⟩, ⟨areaIndex (3,7,8),true,(48599/500000)⟩, ⟨areaIndex (0,7,9),true,(123023/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(81497/500000)⟩, ⟨areaIndex (3,5,8),true,(171673/1000000)⟩, ⟨areaIndex (5,7,9),true,(164961/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,5, true⟩,[115, 31, 150, 5, 26, 152],⟨areaIndex (0,5,8),true,(13441/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[115, 29, 5, 155, 1, 142, 136],⟨areaIndex (2,7,9),true,(171609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[115, 32, 5, 152, 114, 16],⟨areaIndex (5,8,9),false,(109413/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[25, 123, 149, 2, 30, 136, 32],⟨areaIndex (3,4,8),true,(106193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[26, 124, 150, 3, 153, 18, 16],⟨areaIndex (4,8,9),true,(8437/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[26, 123, 13, 151, 32, 1, 135],⟨areaIndex (3,4,7),true,(216543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[27, 124, 14, 152, 32, 16, 22],⟨areaIndex (3,5,7),true,(42633/200000)⟩⟩, .regular ⟨.polynomial 36,[14, 13],⟨areaIndex (0,3,4),true,(69819/100000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 128],⟨areaIndex (0,3,5),true,(87131/125000)⟩⟩, .regular ⟨.polynomial 38,[16, 129],⟨areaIndex (2,3,5),true,(87131/125000)⟩⟩,
   .regular ⟨.polynomial 0,[125, 164, 4],⟨areaIndex (0,4,7),false,(268983/500000)⟩⟩, .regular ⟨.polynomial 1,[126, 161, 7],⟨areaIndex (0,3,8),false,(542123/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(542123/1000000)⟩, ⟨areaIndex (0,4,7),false,(268983/500000)⟩, ⟨areaIndex (2,3,5),true,(87131/125000)⟩,
   ⟨areaIndex (0,3,5),true,(87131/125000)⟩, ⟨areaIndex (0,3,4),true,(69819/100000)⟩, ⟨areaIndex (3,5,7),true,(42633/200000)⟩,
   ⟨areaIndex (3,4,7),true,(216543/1000000)⟩, ⟨areaIndex (4,8,9),true,(8437/40000)⟩, ⟨areaIndex (3,4,8),true,(106193/500000)⟩,
   ⟨areaIndex (5,8,9),false,(109413/250000)⟩, ⟨areaIndex (2,7,9),true,(171609/1000000)⟩, ⟨areaIndex (0,5,8),true,(13441/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 2,[126, 166, 5],⟨areaIndex (0,5,7),false,(71567/125000)⟩⟩, .regular ⟨.polynomial 3,[126, 163, 8],⟨areaIndex (0,8,9),false,(568837/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[27, 12, 132],⟨areaIndex (2,8,9),true,(179819/500000)⟩⟩, .regular ⟨.polynomial 5,[6, 165, 20, 167, 130],⟨areaIndex (0,5,8),true,(21513/200000)⟩⟩,
   .regular ⟨.polynomial 6,[177, 151, 31, 159, 132],⟨areaIndex (1,2,5),true,(56309/500000)⟩⟩, .regular ⟨.polynomial 7,[174, 147, 9, 158, 89],⟨areaIndex (0,3,9),true,(59923/500000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 148, 159, 151, 90],⟨areaIndex (3,5,9),true,(50953/500000)⟩⟩, .regular ⟨.polynomial 9,[178, 154, 166, 2, 129],⟨areaIndex (0,2,5),true,(29287/200000)⟩⟩,
   .regular ⟨.polynomial 11,[160, 1, 155, 153, 93],⟨areaIndex (4,5,9),true,(51253/500000)⟩⟩, .regular ⟨.polynomial 44,[157, 139, 6, 141, 18],⟨areaIndex (2,7,8),true,(12023/125000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 4, 140, 14, 17, 176, 10],⟨areaIndex (4,7,9),true,(2762/15625)⟩⟩, .regular ⟨.polynomial 15,[143, 5, 141, 14, 32, 177, 11],⟨areaIndex (5,7,9),true,(168097/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(168097/1000000)⟩, ⟨areaIndex (4,7,9),true,(2762/15625)⟩, ⟨areaIndex (2,7,8),true,(12023/125000)⟩,
   ⟨areaIndex (4,5,9),true,(51253/500000)⟩, ⟨areaIndex (0,2,5),true,(29287/200000)⟩, ⟨areaIndex (3,5,9),true,(50953/500000)⟩,
   ⟨areaIndex (0,3,9),true,(59923/500000)⟩, ⟨areaIndex (1,2,5),true,(56309/500000)⟩, ⟨areaIndex (0,5,8),true,(21513/200000)⟩,
   ⟨areaIndex (2,8,9),true,(179819/500000)⟩, ⟨areaIndex (0,8,9),false,(568837/1000000)⟩, ⟨areaIndex (0,5,7),false,(71567/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 41,[17, 174, 144, 16, 31, 176, 13],⟨areaIndex (3,5,8),true,(174351/1000000)⟩⟩, .regular ⟨.polynomial 17,[145, 174, 143, 177, 1, 175, 14],⟨areaIndex (5,8,9),true,(16511/100000)⟩⟩,
   .regular ⟨.polynomial 18,[180, 161, 152, 6, 8, 28, 99],⟨areaIndex (0,7,9),true,(30827/250000)⟩⟩, .regular ⟨.polynomial 42,[18, 145, 8, 173, 9, 147, 139],⟨areaIndex (3,7,8),true,(97243/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[180, 146, 7, 174, 177, 148, 140],⟨areaIndex (4,7,8),true,(94143/1000000)⟩⟩, .regular ⟨.polynomial 29,[183, 175, 1],⟨areaIndex (0,3,8),true,(283243/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 176, 150],⟨areaIndex (0,5,7),true,(58713/200000)⟩⟩, .regular ⟨.polynomial 32,[177, 4, 149],⟨areaIndex (0,8,9),true,(77327/250000)⟩⟩,
   .regular ⟨.polynomial 45,[168, 10, 152],⟨areaIndex (2,5,7),true,(35273/125000)⟩⟩, .regular ⟨.polynomial 46,[11, 31, 151],⟨areaIndex (2,8,9),true,(360793/1000000)⟩⟩,
   .support 43 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 20] ⟨areaIndex (0,2,9),true,(80087/500000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,5, true⟩,[150, 31, 185, 5, 26, 187],⟨areaIndex (0,5,8),true,(10757/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(10757/100000)⟩, ⟨areaIndex (0,2,9),true,(80087/500000)⟩, ⟨areaIndex (2,8,9),true,(360793/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(35273/125000)⟩, ⟨areaIndex (0,8,9),true,(77327/250000)⟩, ⟨areaIndex (0,5,7),true,(58713/200000)⟩,
   ⟨areaIndex (0,3,8),true,(283243/1000000)⟩, ⟨areaIndex (4,7,8),true,(94143/1000000)⟩, ⟨areaIndex (3,7,8),true,(97243/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(30827/250000)⟩, ⟨areaIndex (5,8,9),true,(16511/100000)⟩, ⟨areaIndex (3,5,8),true,(174351/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[150, 29, 5, 190, 1, 177, 171],⟨areaIndex (2,7,9),true,(21613/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[150, 32, 5, 187, 152, 19],⟨areaIndex (0,3,8),false,(539607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[151, 33, 6, 188, 150, 17],⟨areaIndex (5,8,9),false,(437327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[26, 159, 185, 3, 31, 172, 33],⟨areaIndex (3,4,8),true,(42903/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[27, 160, 186, 4, 189, 19, 17],⟨areaIndex (4,8,9),true,(106269/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[27, 159, 14, 187, 33, 1, 171],⟨areaIndex (3,4,7),true,(54571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[28, 160, 15, 188, 33, 17, 23],⟨areaIndex (3,5,7),true,(21491/100000)⟩⟩, .regular ⟨.polynomial 36,[15, 14],⟨areaIndex (0,3,4),true,(174559/250000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 164],⟨areaIndex (0,3,5),true,(697093/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 165],⟨areaIndex (2,3,5),true,(697093/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[161, 200, 4],⟨areaIndex (0,4,7),false,(21449/40000)⟩⟩, .regular ⟨.polynomial 2,[161, 201, 4],⟨areaIndex (0,5,7),false,(570791/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(570791/1000000)⟩, ⟨areaIndex (0,4,7),false,(21449/40000)⟩, ⟨areaIndex (2,3,5),true,(697093/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(697093/1000000)⟩, ⟨areaIndex (0,3,4),true,(174559/250000)⟩, ⟨areaIndex (3,5,7),true,(21491/100000)⟩,
   ⟨areaIndex (3,4,7),true,(54571/250000)⟩, ⟨areaIndex (4,8,9),true,(106269/500000)⟩, ⟨areaIndex (3,4,8),true,(42903/200000)⟩,
   ⟨areaIndex (5,8,9),false,(437327/1000000)⟩, ⟨areaIndex (0,3,8),false,(539607/1000000)⟩, ⟨areaIndex (2,7,9),true,(21613/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 3,[161, 198, 7],⟨areaIndex (0,8,9),false,(70903/125000)⟩⟩, .regular ⟨.polynomial 39,[27, 12, 167],⟨areaIndex (2,8,9),true,(45261/125000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 200, 20, 202, 165],⟨areaIndex (0,5,8),true,(4303/40000)⟩⟩, .regular ⟨.polynomial 6,[212, 186, 31, 194, 167],⟨areaIndex (1,2,5),true,(112623/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[209, 182, 8, 193, 124],⟨areaIndex (0,3,9),true,(119851/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 183, 194, 186, 125],⟨areaIndex (3,5,9),true,(12739/125000)⟩⟩,
   .regular ⟨.polynomial 9,[213, 189, 201, 2, 164],⟨areaIndex (0,2,5),true,(73219/500000)⟩⟩, .regular ⟨.polynomial 11,[195, 1, 190, 188, 128],⟨areaIndex (4,5,9),true,(25627/250000)⟩⟩,
   .regular ⟨.polynomial 44,[192, 174, 6, 176, 17],⟨areaIndex (2,7,8),true,(12097/125000)⟩⟩, .regular ⟨.polynomial 14,[28, 4, 175, 13, 16, 211, 19],⟨areaIndex (4,7,9),true,(177879/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[178, 5, 176, 13, 32, 212, 20],⟨areaIndex (5,7,9),true,(84627/500000)⟩⟩, .regular ⟨.polynomial 41,[16, 209, 179, 15, 31, 211, 12],⟨areaIndex (3,5,8),true,(43809/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(43809/250000)⟩, ⟨areaIndex (5,7,9),true,(84627/500000)⟩, ⟨areaIndex (4,7,9),true,(177879/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(12097/125000)⟩, ⟨areaIndex (4,5,9),true,(25627/250000)⟩, ⟨areaIndex (0,2,5),true,(73219/500000)⟩,
   ⟨areaIndex (3,5,9),true,(12739/125000)⟩, ⟨areaIndex (0,3,9),true,(119851/1000000)⟩, ⟨areaIndex (1,2,5),true,(112623/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(4303/40000)⟩, ⟨areaIndex (2,8,9),true,(45261/125000)⟩, ⟨areaIndex (0,8,9),false,(70903/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 17,[180, 209, 178, 212, 1, 210, 13],⟨areaIndex (5,8,9),true,(165847/1000000)⟩⟩, .regular ⟨.polynomial 18,[215, 196, 187, 6, 8, 28, 134],⟨areaIndex (0,7,9),true,(61731/500000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 180, 8, 208, 9, 182, 174],⟨areaIndex (3,7,8),true,(97249/1000000)⟩⟩, .regular ⟨.polynomial 29,[217, 209, 0],⟨areaIndex (0,3,8),true,(283249/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 210, 184],⟨areaIndex (0,5,7),true,(11743/40000)⟩⟩, .regular ⟨.polynomial 32,[211, 3, 183],⟨areaIndex (0,8,9),true,(154731/500000)⟩⟩,
   .regular ⟨.polynomial 45,[202, 9, 186],⟨areaIndex (2,5,7),true,(35347/125000)⟩⟩, .regular ⟨.polynomial 46,[10, 30, 185],⟨areaIndex (2,8,9),true,(9067/25000)⟩⟩,
   .support 43 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 19] ⟨areaIndex (0,2,9),true,(10099/62500)⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,5, true⟩,[184, 29, 219, 5, 24, 221],⟨areaIndex (0,5,8),true,(13447/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[184, 27, 5, 224, 1, 211, 205],⟨areaIndex (2,7,9),true,(86691/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[184, 30, 5, 221, 186, 18],⟨areaIndex (0,3,8),false,(13451/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(13451/25000)⟩, ⟨areaIndex (2,7,9),true,(86691/500000)⟩, ⟨areaIndex (0,5,8),true,(13447/125000)⟩,
   ⟨areaIndex (0,2,9),true,(10099/62500)⟩, ⟨areaIndex (2,8,9),true,(9067/25000)⟩, ⟨areaIndex (2,5,7),true,(35347/125000)⟩,
   ⟨areaIndex (0,8,9),true,(154731/500000)⟩, ⟨areaIndex (0,5,7),true,(11743/40000)⟩, ⟨areaIndex (0,3,8),true,(283249/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(97249/1000000)⟩, ⟨areaIndex (0,7,9),true,(61731/500000)⟩, ⟨areaIndex (5,8,9),true,(165847/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[185, 31, 6, 222, 184, 16],⟨areaIndex (5,8,9),false,(218577/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[25, 193, 219, 3, 29, 206, 31],⟨areaIndex (3,4,8),true,(26903/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[26, 194, 220, 4, 223, 18, 16],⟨areaIndex (4,8,9),true,(42617/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[26, 193, 13, 221, 31, 1, 205],⟨areaIndex (3,4,7),true,(43767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[27, 194, 14, 222, 31, 16, 22],⟨areaIndex (3,5,7),true,(43091/200000)⟩⟩, .regular ⟨.polynomial 36,[14, 48],⟨areaIndex (0,3,4),true,(349121/500000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 198],⟨areaIndex (0,3,5),true,(697099/1000000)⟩⟩, .regular ⟨.polynomial 0,[194, 233, 3],⟨areaIndex (0,4,7),false,(267837/500000)⟩⟩,
   .regular ⟨.polynomial 2,[194, 234, 3],⟨areaIndex (0,5,7),false,(285123/500000)⟩⟩, .regular ⟨.polynomial 3,[194, 231, 6],⟨areaIndex (0,8,9),false,(566677/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 228, 202],⟨areaIndex (0,5,7),true,(36697/125000)⟩⟩, .regular ⟨.polynomial 39,[26, 12, 201],⟨areaIndex (2,8,9),true,(181579/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(181579/500000)⟩, ⟨areaIndex (0,5,7),true,(36697/125000)⟩, ⟨areaIndex (0,8,9),false,(566677/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(285123/500000)⟩, ⟨areaIndex (0,4,7),false,(267837/500000)⟩, ⟨areaIndex (0,3,5),true,(697099/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(349121/500000)⟩, ⟨areaIndex (3,5,7),true,(43091/200000)⟩, ⟨areaIndex (3,4,7),true,(43767/200000)⟩,
   ⟨areaIndex (4,8,9),true,(42617/200000)⟩, ⟨areaIndex (3,4,8),true,(26903/125000)⟩, ⟨areaIndex (5,8,9),false,(218577/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 7,[241, 214, 6, 225, 156],⟨areaIndex (0,3,9),true,(29963/250000)⟩⟩, .regular ⟨.polynomial 44,[221, 203, 1, 205, 12],⟨areaIndex (2,7,8),true,(48521/500000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 1, 204, 8, 11, 240, 14],⟨areaIndex (4,7,9),true,(178493/1000000)⟩⟩, .regular ⟨.polynomial 15,[207, 2, 205, 8, 26, 241, 15],⟨areaIndex (5,7,9),true,(42469/250000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 238, 208, 10, 25, 240, 8],⟨areaIndex (3,5,8),true,(175513/1000000)⟩⟩, .regular ⟨.polynomial 17,[209, 238, 207, 241, 1, 239, 9],⟨areaIndex (5,8,9),true,(83063/500000)⟩⟩,
   .regular ⟨.polynomial 18,[244, 225, 216, 35, 5, 23, 163],⟨areaIndex (0,7,9),true,(123541/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 209, 37, 237, 6, 211, 203],⟨areaIndex (3,7,8),true,(389/4000)⟩⟩,
   .regular ⟨.polynomial 29,[246, 238, 0],⟨areaIndex (0,3,8),true,(1133/4000)⟩⟩, .regular ⟨.polynomial 32,[239, 2, 211],⟨areaIndex (0,8,9),true,(309541/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[230, 8, 214],⟨areaIndex (2,5,7),true,(141521/500000)⟩⟩, .regular ⟨.polynomial 46,[9, 24, 213],⟨areaIndex (2,8,9),true,(11357/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(11357/31250)⟩, ⟨areaIndex (2,5,7),true,(141521/500000)⟩, ⟨areaIndex (0,8,9),true,(309541/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(1133/4000)⟩, ⟨areaIndex (3,7,8),true,(389/4000)⟩, ⟨areaIndex (0,7,9),true,(123541/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(83063/500000)⟩, ⟨areaIndex (3,5,8),true,(175513/1000000)⟩, ⟨areaIndex (5,7,9),true,(42469/250000)⟩,
   ⟨areaIndex (4,7,9),true,(178493/1000000)⟩, ⟨areaIndex (2,7,8),true,(48521/500000)⟩, ⟨areaIndex (0,3,9),true,(29963/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.support 43 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 14] ⟨areaIndex (0,2,9),true,(16211/100000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,5, true⟩,[212, 23, 247, 4, 18, 249],⟨areaIndex (0,5,8),true,(107577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[212, 21, 15, 252, 1, 239, 233],⟨areaIndex (2,7,9),true,(86777/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[212, 24, 5, 249, 214, 14],⟨areaIndex (0,3,8),false,(537509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[213, 25, 6, 250, 212, 44],⟨areaIndex (5,8,9),false,(87413/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[20, 221, 247, 3, 23, 234, 25],⟨areaIndex (3,4,8),true,(107723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[21, 222, 248, 4, 251, 46, 15],⟨areaIndex (4,8,9),true,(213307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[21, 221, 12, 249, 25, 1, 233],⟨areaIndex (3,4,7),true,(219023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[22, 222, 13, 250, 25, 15, 50],⟨areaIndex (3,5,7),true,(53909/250000)⟩⟩, .regular ⟨.polynomial 36,[13, 76],⟨areaIndex (0,3,4),true,(698243/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 226],⟨areaIndex (0,3,5),true,(6971/10000)⟩⟩, .regular ⟨.polynomial 38,[15, 227],⟨areaIndex (2,3,5),true,(6971/10000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(6971/10000)⟩, ⟨areaIndex (0,3,5),true,(6971/10000)⟩, ⟨areaIndex (0,3,4),true,(698243/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(53909/250000)⟩, ⟨areaIndex (3,4,7),true,(219023/1000000)⟩, ⟨areaIndex (4,8,9),true,(213307/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(107723/500000)⟩, ⟨areaIndex (5,8,9),false,(87413/200000)⟩, ⟨areaIndex (0,3,8),false,(537509/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(86777/500000)⟩, ⟨areaIndex (0,5,8),true,(107577/1000000)⟩, ⟨areaIndex (0,2,9),true,(16211/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 0,[223, 262, 4],⟨areaIndex (0,4,7),false,(267743/500000)⟩⟩, .regular ⟨.polynomial 2,[223, 263, 4],⟨areaIndex (0,5,7),false,(114013/200000)⟩⟩,
   .regular ⟨.polynomial 3,[223, 260, 7],⟨areaIndex (0,8,9),false,(113291/200000)⟩⟩, .regular ⟨.polynomial 47,[13, 257, 231],⟨areaIndex (0,5,7),true,(293577/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[26, 13, 230],⟨areaIndex (2,8,9),true,(90899/250000)⟩⟩, .regular ⟨.polynomial 40,[5, 243, 254, 246, 185],⟨areaIndex (3,5,9),true,(101913/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[254, 0, 249, 247, 187],⟨areaIndex (4,5,9),true,(102509/1000000)⟩⟩, .regular ⟨.polynomial 44,[251, 233, 2, 235, 14],⟨areaIndex (2,7,8),true,(19431/200000)⟩⟩,
   .regular ⟨.polynomial 14,[87, 31, 234, 10, 13, 270, 16],⟨areaIndex (4,7,9),true,(44677/250000)⟩⟩, .regular ⟨.polynomial 15,[237, 32, 235, 10, 27, 271, 17],⟨areaIndex (5,7,9),true,(42523/250000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 268, 238, 12, 26, 270, 9],⟨areaIndex (3,5,8),true,(87803/500000)⟩⟩, .regular ⟨.polynomial 17,[239, 268, 237, 271, 1, 269, 10],⟨areaIndex (5,8,9),true,(83111/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(83111/500000)⟩, ⟨areaIndex (3,5,8),true,(87803/500000)⟩, ⟨areaIndex (5,7,9),true,(42523/250000)⟩,
   ⟨areaIndex (4,7,9),true,(44677/250000)⟩, ⟨areaIndex (2,7,8),true,(19431/200000)⟩, ⟨areaIndex (4,5,9),true,(102509/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(101913/1000000)⟩, ⟨areaIndex (2,8,9),true,(90899/250000)⟩, ⟨areaIndex (0,5,7),true,(293577/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(113291/200000)⟩, ⟨areaIndex (0,5,7),false,(114013/200000)⟩, ⟨areaIndex (0,4,7),false,(267743/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 18,[274, 255, 246, 65, 35, 25, 193],⟨areaIndex (0,7,9),true,(15447/125000)⟩⟩, .regular ⟨.polynomial 32,[267, 0, 239],⟨areaIndex (0,8,9),true,(38697/125000)⟩⟩,
   .regular ⟨.polynomial 45,[258, 6, 242],⟨areaIndex (2,5,7),true,(56631/200000)⟩⟩, .regular ⟨.polynomial 46,[7, 24, 241],⟨areaIndex (2,8,9),true,(363709/1000000)⟩⟩,
   .support 43 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 13] ⟨areaIndex (0,2,9),true,(40579/250000)⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[239, 20, 13, 279, 0, 266, 260],⟨areaIndex (2,7,9),true,(173619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[239, 23, 4, 276, 241, 41],⟨areaIndex (0,3,8),false,(268647/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[240, 24, 5, 277, 239, 12],⟨areaIndex (5,8,9),false,(17481/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[18, 248, 274, 30, 22, 261, 24],⟨areaIndex (3,4,8),true,(1347/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[19, 249, 275, 31, 278, 14, 12],⟨areaIndex (4,8,9),true,(213383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[242, 10, 8, 32, 291, 78, 273],⟨areaIndex (1,2,8),true,(99913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[20, 249, 10, 277, 25, 2, 261],⟨areaIndex (3,4,7),true,(27387/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(27387/125000)⟩, ⟨areaIndex (1,2,8),true,(99913/1000000)⟩, ⟨areaIndex (4,8,9),true,(213383/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(1347/6250)⟩, ⟨areaIndex (5,8,9),false,(17481/40000)⟩, ⟨areaIndex (0,3,8),false,(268647/500000)⟩,
   ⟨areaIndex (2,7,9),true,(173619/1000000)⟩, ⟨areaIndex (0,2,9),true,(40579/250000)⟩, ⟨areaIndex (2,8,9),true,(363709/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(56631/200000)⟩, ⟨areaIndex (0,8,9),true,(38697/125000)⟩, ⟨areaIndex (0,7,9),true,(15447/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[21, 250, 11, 278, 25, 13, 18],⟨areaIndex (3,5,7),true,(107853/500000)⟩⟩, .regular ⟨.polynomial 0,[248, 287, 1],⟨areaIndex (0,4,7),false,(535413/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[248, 288, 1],⟨areaIndex (0,5,7),false,(113999/200000)⟩⟩, .regular ⟨.polynomial 3,[248, 285, 5],⟨areaIndex (0,8,9),false,(566379/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 10, 254],⟨areaIndex (2,8,9),true,(181887/500000)⟩⟩, .regular ⟨.polynomial 44,[273, 255, 0, 257, 9],⟨areaIndex (2,7,8),true,(48601/500000)⟩⟩,
   .regular ⟨.polynomial 14,[109, 53, 256, 32, 8, 292, 11],⟨areaIndex (4,7,9),true,(178793/1000000)⟩⟩, .regular ⟨.polynomial 15,[259, 54, 257, 32, 19, 293, 12],⟨areaIndex (5,7,9),true,(170177/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 290, 260, 34, 48, 292, 6],⟨areaIndex (3,5,8),true,(87821/500000)⟩⟩, .regular ⟨.polynomial 17,[261, 290, 259, 293, 1, 291, 7],⟨areaIndex (5,8,9),true,(166259/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[296, 277, 268, 87, 57, 19, 215],⟨areaIndex (0,7,9),true,(123591/1000000)⟩⟩, .regular ⟨.polynomial 32,[289, 0, 261],⟨areaIndex (0,8,9),true,(309591/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(309591/1000000)⟩, ⟨areaIndex (0,7,9),true,(123591/1000000)⟩, ⟨areaIndex (5,8,9),true,(166259/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(87821/500000)⟩, ⟨areaIndex (5,7,9),true,(170177/1000000)⟩, ⟨areaIndex (4,7,9),true,(178793/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(48601/500000)⟩, ⟨areaIndex (2,8,9),true,(181887/500000)⟩, ⟨areaIndex (0,8,9),false,(566379/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(113999/200000)⟩, ⟨areaIndex (0,4,7),false,(535413/1000000)⟩, ⟨areaIndex (3,5,7),true,(107853/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[280, 6, 264],⟨areaIndex (2,5,7),true,(141601/500000)⟩⟩, .regular ⟨.polynomial 46,[7, 19, 263],⟨areaIndex (2,8,9),true,(363821/1000000)⟩⟩,
   .support 43 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 10] ⟨areaIndex (0,2,9),true,(162393/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[261, 14, 35, 301, 0, 288, 282],⟨areaIndex (2,7,9),true,(173643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[261, 18, 4, 298, 263, 63],⟨areaIndex (0,3,8),false,(26861/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[262, 19, 5, 299, 261, 34],⟨areaIndex (5,8,9),false,(27313/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[15, 270, 296, 52, 44, 283, 18],⟨areaIndex (3,4,8),true,(215549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[16, 271, 297, 53, 300, 36, 12],⟨areaIndex (4,8,9),true,(213413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[264, 12, 9, 40, 313, 100, 295],⟨areaIndex (1,2,7),true,(1197/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[17, 271, 10, 299, 47, 2, 283],⟨areaIndex (3,4,7),true,(219123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[18, 272, 11, 300, 47, 13, 40],⟨areaIndex (3,5,7),true,(215731/1000000)⟩⟩, .regular ⟨.polynomial 0,[270, 309, 1],⟨areaIndex (0,4,7),false,(267693/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(267693/500000)⟩, ⟨areaIndex (3,5,7),true,(215731/1000000)⟩, ⟨areaIndex (3,4,7),true,(219123/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1197/12500)⟩, ⟨areaIndex (4,8,9),true,(213413/1000000)⟩, ⟨areaIndex (3,4,8),true,(215549/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(27313/62500)⟩, ⟨areaIndex (0,3,8),false,(26861/50000)⟩, ⟨areaIndex (2,7,9),true,(173643/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(162393/1000000)⟩, ⟨areaIndex (2,8,9),true,(363821/1000000)⟩, ⟨areaIndex (2,5,7),true,(141601/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 2,[270, 310, 1],⟨areaIndex (0,5,7),false,(56997/100000)⟩⟩, .regular ⟨.polynomial 3,[270, 307, 5],⟨areaIndex (0,8,9),false,(566349/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 10, 276],⟨areaIndex (2,8,9),true,(72769/200000)⟩⟩, .regular ⟨.polynomial 44,[295, 277, 0, 279, 9],⟨areaIndex (2,7,8),true,(97221/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[280, 75, 278, 53, 18, 314, 11],⟨areaIndex (5,7,9),true,(170207/1000000)⟩⟩, .regular ⟨.polynomial 17,[281, 310, 279, 313, 0, 311, 5],⟨areaIndex (5,8,9),true,(166273/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[316, 297, 288, 107, 77, 17, 235],⟨areaIndex (0,7,9),true,(123597/1000000)⟩⟩, .regular ⟨.polynomial 32,[309, 0, 281],⟨areaIndex (0,8,9),true,(309597/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[300, 4, 284],⟨areaIndex (2,5,7),true,(283221/1000000)⟩⟩, .regular ⟨.polynomial 46,[5, 17, 283],⟨areaIndex (2,8,9),true,(45483/125000)⟩⟩,
   .support 48 ⟨areaIndex (2,5,7), areaIndex (0,5,7), areaIndex (0,2,7), (1023/1000)⟩ [1, 9] ⟨areaIndex (0,2,7),true,(62711/500000)⟩, .support 43 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 9] ⟨areaIndex (0,2,9),true,(162423/1000000)⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(162423/1000000)⟩, ⟨areaIndex (0,2,7),true,(62711/500000)⟩, ⟨areaIndex (2,8,9),true,(45483/125000)⟩,
   ⟨areaIndex (2,5,7),true,(283221/1000000)⟩, ⟨areaIndex (0,8,9),true,(309597/1000000)⟩, ⟨areaIndex (0,7,9),true,(123597/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(166273/1000000)⟩, ⟨areaIndex (5,7,9),true,(170207/1000000)⟩, ⟨areaIndex (2,7,8),true,(97221/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(72769/200000)⟩, ⟨areaIndex (0,8,9),false,(566349/1000000)⟩, ⟨areaIndex (0,5,7),false,(56997/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[282, 13, 56, 322, 0, 309, 303],⟨areaIndex (2,7,9),true,(43413/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[282, 17, 5, 319, 284, 84],⟨areaIndex (0,3,8),false,(537191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[283, 18, 6, 320, 282, 55],⟨areaIndex (5,8,9),false,(437001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[14, 291, 317, 73, 65, 304, 17],⟨areaIndex (3,4,8),true,(5389/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[14, 290, 9, 318, 66, 0, 302],⟨areaIndex (3,4,7),true,(219133/1000000)⟩⟩, .regular ⟨.polynomial 0,[288, 327, 0],⟨areaIndex (0,4,7),false,(33461/62500)⟩⟩,
   .regular ⟨.polynomial 39,[14, 5, 292],⟨areaIndex (2,8,9),true,(363873/1000000)⟩⟩, .regular ⟨.polynomial 44,[311, 293, 0, 295, 4],⟨areaIndex (2,7,8),true,(97229/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[296, 91, 294, 69, 14, 330, 6],⟨areaIndex (5,7,9),true,(85109/500000)⟩⟩, .regular ⟨.polynomial 17,[297, 326, 295, 329, 0, 327, 3],⟨areaIndex (5,8,9),true,(83139/500000)⟩⟩,
   .regular ⟨.polynomial 18,[332, 313, 304, 123, 93, 13, 251],⟨areaIndex (0,7,9),true,(309/2500)⟩⟩, .regular ⟨.polynomial 22,[336, 2, 333, 314, 12, 65, 291],⟨areaIndex (2,3,7),true,(66367/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(66367/500000)⟩, ⟨areaIndex (0,7,9),true,(309/2500)⟩, ⟨areaIndex (5,8,9),true,(83139/500000)⟩,
   ⟨areaIndex (5,7,9),true,(85109/500000)⟩, ⟨areaIndex (2,7,8),true,(97229/1000000)⟩, ⟨areaIndex (2,8,9),true,(363873/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(33461/62500)⟩, ⟨areaIndex (3,4,7),true,(219133/1000000)⟩, ⟨areaIndex (3,4,8),true,(5389/25000)⟩,
   ⟨areaIndex (5,8,9),false,(437001/1000000)⟩, ⟨areaIndex (0,3,8),false,(537191/1000000)⟩, ⟨areaIndex (2,7,9),true,(43413/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[326, 1, 298],⟨areaIndex (0,8,9),true,(387/1250)⟩⟩, .regular ⟨.polynomial 49,[1, 320, 8],⟨areaIndex (2,3,4),true,(444867/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[318, 6, 302],⟨areaIndex (2,5,7),true,(283229/1000000)⟩⟩, .regular ⟨.polynomial 35,[1],⟨areaIndex (2,4,5),false,(555133/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(555133/1000000)⟩, ⟨areaIndex (2,5,7),true,(283229/1000000)⟩, ⟨areaIndex (2,3,4),true,(444867/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(387/1250)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(698243/1000000)⟩, ⟨areaIndex (0,3,5),true,(6971/10000)⟩,
   ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(1133/4000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(293577/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(107577/1000000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(387/1250)⟩, ⟨areaIndex (1,2,7),true,(1197/12500)⟩, ⟨areaIndex (1,2,8),true,(99913/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(555133/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(283229/1000000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(85109/500000)⟩,
   ⟨areaIndex (5,8,9),true,(83139/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmmmpStage0
