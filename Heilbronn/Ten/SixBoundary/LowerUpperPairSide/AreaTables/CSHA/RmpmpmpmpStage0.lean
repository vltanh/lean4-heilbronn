module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(171341/250000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((52917/500000),(87253/100000)), ((300323/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((158757/500000),(907/1000)), ((121299/1000000),(394829/500000)), ((52917/500000),(695331/1000000)), ((245491/1000000),(85431/100000)), ((156737/200000),(1)), ((177419/1000000),(119149/157000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩,
   ⟨areaIndex (1,4,5),false,(87253/100000)⟩, ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(10909519949/12500000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(28603284870041/39250000000000)⟩,
   ⟨areaIndex (0,1,4),false,(195897724493/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(9391223549/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (87253/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (28603284870041/39250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (195897724493/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (9391223549/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,4,5,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 5 7 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 5 0 1 3 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 1 3 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 7 0 4 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 8 9 2 3 5 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,5,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,5,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,1,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,1,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 3 7 1 2 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 4 8 1 2 5 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 8 0 4 5 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,5,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (2,3,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 45, 15],⟨areaIndex (0,4,7),false,(343381/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 50, 15],⟨areaIndex (0,8,9),false,(343381/500000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 51, 46],⟨areaIndex (4,8,9),false,(250381/500000)⟩⟩, .regular ⟨.polynomial 2,[8, 48, 15],⟨areaIndex (0,5,7),false,(692701/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 28, 15],⟨areaIndex (2,8,9),false,(144863/200000)⟩⟩, .regular ⟨.polynomial 4,[63, 52, 61, 60, 13],⟨areaIndex (0,2,5),true,(2011/20000)⟩⟩,
   .regular ⟨.polynomial 5,[56, 50, 55, 53, 12],⟨areaIndex (0,5,8),true,(103681/1000000)⟩⟩, .regular ⟨.polynomial 6,[65, 30, 1, 50, 14],⟨areaIndex (1,2,5),true,(53237/500000)⟩⟩,
   .regular ⟨.polynomial 7,[57, 45, 56, 46, 17],⟨areaIndex (4,8,9),true,(115479/1000000)⟩⟩, .regular ⟨.polynomial 8,[65, 32, 56, 1, 11],⟨areaIndex (0,2,5),true,(142059/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 22, 57, 23, 6],⟨areaIndex (5,8,9),true,(53547/500000)⟩⟩, .regular ⟨.polynomial 10,[39, 31, 34, 33, 12],⟨areaIndex (4,5,9),true,(93731/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(93731/1000000)⟩, ⟨areaIndex (5,8,9),true,(53547/500000)⟩, ⟨areaIndex (0,2,5),true,(142059/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(115479/1000000)⟩, ⟨areaIndex (1,2,5),true,(53237/500000)⟩, ⟨areaIndex (0,5,8),true,(103681/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(2011/20000)⟩, ⟨areaIndex (2,8,9),false,(144863/200000)⟩, ⟨areaIndex (0,5,7),false,(692701/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(250381/500000)⟩, ⟨areaIndex (0,8,9),false,(343381/500000)⟩, ⟨areaIndex (0,4,7),false,(343381/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[61, 45, 56, 50, 9],⟨areaIndex (0,1,8),true,(10363/100000)⟩⟩, .regular ⟨.polynomial 12,[64, 1, 60, 34, 19],⟨areaIndex (3,5,9),true,(51957/500000)⟩⟩,
   .regular ⟨.polynomial 13,[62, 24, 59, 5, 12],⟨areaIndex (4,7,9),true,(54809/500000)⟩⟩, .regular ⟨.polynomial 14,[62, 25, 60, 4, 13],⟨areaIndex (5,7,9),true,(54241/500000)⟩⟩,
   .regular ⟨.polynomial 15,[29, 64, 26, 66, 0, 65, 15],⟨areaIndex (5,8,9),true,(7579/62500)⟩⟩, .regular ⟨.polynomial 16,[74, 42, 58, 7, 70, 9, 18],⟨areaIndex (0,1,7),true,(26143/250000)⟩⟩,
   .regular ⟨.polynomial 17,[59, 41, 37, 10, 58, 43, 19],⟨areaIndex (1,7,9),true,(25997/250000)⟩⟩, .regular ⟨.polynomial 18,[68, 3, 63, 36, 67, 32, 15],⟨areaIndex (4,8,9),true,(36299/250000)⟩⟩,
   .regular ⟨.polynomial 19,[51, 30, 45, 38, 50, 3, 15],⟨areaIndex (3,5,7),true,(281/2000)⟩⟩, .regular ⟨.polynomial 20,[3, 74, 62],⟨areaIndex (0,1,3),true,(72643/250000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 71, 60],⟨areaIndex (0,1,4),true,(28963/100000)⟩⟩, .regular ⟨.polynomial 22,[72, 29, 3],⟨areaIndex (0,8,9),false,(317283/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(317283/500000)⟩, ⟨areaIndex (0,1,4),true,(28963/100000)⟩, ⟨areaIndex (0,1,3),true,(72643/250000)⟩,
   ⟨areaIndex (3,5,7),true,(281/2000)⟩, ⟨areaIndex (4,8,9),true,(36299/250000)⟩, ⟨areaIndex (1,7,9),true,(25997/250000)⟩,
   ⟨areaIndex (0,1,7),true,(26143/250000)⟩, ⟨areaIndex (5,8,9),true,(7579/62500)⟩, ⟨areaIndex (5,7,9),true,(54241/500000)⟩,
   ⟨areaIndex (4,7,9),true,(54809/500000)⟩, ⟨areaIndex (3,5,9),true,(51957/500000)⟩, ⟨areaIndex (0,1,8),true,(10363/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[17, 70, 37],⟨areaIndex (0,5,7),true,(289681/1000000)⟩⟩, .regular ⟨.polynomial 24,[30, 70, 9],⟨areaIndex (0,5,7),false,(677219/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[61, 28, 9],⟨areaIndex (1,8,9),false,(760221/1000000)⟩⟩, .regular ⟨.polynomial 26,[51, 27, 10],⟨areaIndex (2,8,9),false,(696051/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[61],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[4, 43, 76, 23, 78, 18, 15],⟨areaIndex (4,8,9),true,(44649/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[36, 15, 76, 6, 89, 23, 74],⟨areaIndex (1,2,7),true,(47213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[37, 16, 77, 7, 88, 34],⟨areaIndex (1,5,7),false,(739559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[38, 16, 77, 26, 87, 55, 54],⟨areaIndex (3,4,8),true,(29667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[10, 44, 79, 80, 88, 0, 55],⟨areaIndex (3,4,7),true,(124021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[11, 45, 80, 81, 83, 4],⟨areaIndex (4,7,9),true,(31971/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(31971/250000)⟩, ⟨areaIndex (3,4,7),true,(124021/1000000)⟩, ⟨areaIndex (3,4,8),true,(29667/250000)⟩,
   ⟨areaIndex (1,5,7),false,(739559/1000000)⟩, ⟨areaIndex (1,2,7),true,(47213/500000)⟩, ⟨areaIndex (4,8,9),true,(44649/250000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,8,9),false,(696051/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(760221/1000000)⟩, ⟨areaIndex (0,5,7),false,(677219/1000000)⟩, ⟨areaIndex (0,5,7),true,(289681/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[40, 15, 72, 77, 79, 65, 59],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[40, 53, 72, 75, 5, 64, 62],⟨areaIndex (2,7,8),true,(112977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[5, 51, 72, 73, 80, 17],⟨areaIndex (3,5,8),true,(52469/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[12, 49, 20, 73, 81, 0, 25],⟨areaIndex (3,5,7),true,(2203/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 0, 65, 70, 98, 18, 96],⟨areaIndex (0,1,7),true,(76887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[12, 1, 66, 71, 12],⟨areaIndex (2,5,7),false,(1993/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 58, 66, 68, 100, 19, 98],⟨areaIndex (0,1,8),true,(59181/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 56, 5, 67, 75, 65, 8],⟨areaIndex (3,4,8),true,(62323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 57, 6, 68, 75, 4],⟨areaIndex (3,5,8),true,(1269/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[17, 55, 8, 7, 77, 1, 66],⟨areaIndex (3,4,7),true,(62323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[18, 56, 9, 8, 77, 1, 32],⟨areaIndex (3,5,7),true,(187691/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 100, 88],⟨areaIndex (0,1,3),true,(169887/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(169887/500000)⟩, ⟨areaIndex (3,5,7),true,(187691/1000000)⟩, ⟨areaIndex (3,4,7),true,(62323/500000)⟩,
   ⟨areaIndex (3,5,8),true,(1269/10000)⟩, ⟨areaIndex (3,4,8),true,(62323/500000)⟩, ⟨areaIndex (0,1,8),true,(59181/500000)⟩,
   ⟨areaIndex (2,5,7),false,(1993/3125)⟩, ⟨areaIndex (0,1,7),true,(76887/500000)⟩, ⟨areaIndex (3,5,7),true,(2203/12500)⟩,
   ⟨areaIndex (3,5,8),true,(52469/500000)⟩, ⟨areaIndex (2,7,8),true,(112977/1000000)⟩, ⟨areaIndex (2,7,9),true,(18681/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[5, 97, 86],⟨areaIndex (0,1,4),true,(152181/500000)⟩⟩, .regular ⟨.polynomial 31,[101, 98, 5],⟨areaIndex (0,3,4),true,(155323/500000)⟩⟩,
   .regular ⟨.polynomial 0,[56, 95, 14],⟨areaIndex (0,4,7),false,(325939/500000)⟩⟩, .regular ⟨.polynomial 1,[57, 100, 20],⟨areaIndex (0,8,9),false,(300583/500000)⟩⟩,
   .regular ⟨.polynomial 32,[76, 14, 65],⟨areaIndex (2,5,7),true,(298977/1000000)⟩⟩, .regular ⟨.polynomial 6,[111, 76, 43, 96, 60],⟨areaIndex (1,2,5),true,(28009/250000)⟩⟩,
   .regular ⟨.polynomial 8,[110, 77, 101, 0, 56],⟨areaIndex (0,2,5),true,(7301/50000)⟩⟩, .regular ⟨.polynomial 10,[83, 41, 78, 77, 26],⟨areaIndex (4,5,9),true,(25781/250000)⟩⟩,
   .regular ⟨.polynomial 12,[107, 0, 103, 77, 62],⟨areaIndex (3,5,9),true,(106917/1000000)⟩⟩, .regular ⟨.polynomial 13,[105, 67, 102, 26, 5],⟨areaIndex (4,7,9),true,(13499/100000)⟩⟩,
   .regular ⟨.polynomial 14,[105, 68, 103, 41, 6],⟨areaIndex (5,7,9),true,(3153/25000)⟩⟩, .regular ⟨.polynomial 15,[72, 107, 69, 109, 0, 108, 8],⟨areaIndex (5,8,9),true,(13027/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(13027/100000)⟩, ⟨areaIndex (5,7,9),true,(3153/25000)⟩, ⟨areaIndex (4,7,9),true,(13499/100000)⟩,
   ⟨areaIndex (3,5,9),true,(106917/1000000)⟩, ⟨areaIndex (4,5,9),true,(25781/250000)⟩, ⟨areaIndex (0,2,5),true,(7301/50000)⟩,
   ⟨areaIndex (1,2,5),true,(28009/250000)⟩, ⟨areaIndex (2,5,7),true,(298977/1000000)⟩, ⟨areaIndex (0,8,9),false,(300583/500000)⟩,
   ⟨areaIndex (0,4,7),false,(325939/500000)⟩, ⟨areaIndex (0,3,4),true,(155323/500000)⟩, ⟨areaIndex (0,1,4),true,(152181/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[6, 79, 83, 101, 103, 13, 62],⟨areaIndex (2,3,7),true,(23709/250000)⟩⟩, .regular ⟨.polynomial 34,[7, 30, 84, 99, 104, 77, 63],⟨areaIndex (2,4,8),true,(2391/25000)⟩⟩,
   .regular ⟨.polynomial 35,[112, 72, 6, 108, 110, 75, 67],⟨areaIndex (4,7,8),true,(1472/15625)⟩⟩, .regular ⟨.polynomial 24,[68, 108, 4],⟨areaIndex (0,5,7),false,(659581/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 91, 18],⟨areaIndex (2,3,4),true,(156241/500000)⟩⟩, .regular ⟨.polynomial 37,[36, 4, 18],⟨areaIndex (2,5,7),false,(624473/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 90, 82],⟨areaIndex (2,4,5),true,(7041/25000)⟩⟩, .regular ⟨.polynomial 26,[91, 67, 7],⟨areaIndex (2,8,9),false,(137409/200000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(343759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 82, 115, 62, 19, 91, 23],⟨areaIndex (3,4,8),true,(64331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[6, 83, 116, 63, 118, 14, 12],⟨areaIndex (4,8,9),true,(38289/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[76, 12, 116, 46, 129, 17, 114],⟨areaIndex (1,2,7),true,(47507/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47507/500000)⟩, ⟨areaIndex (4,8,9),true,(38289/200000)⟩, ⟨areaIndex (3,4,8),true,(64331/500000)⟩,
   ⟨areaIndex (2,4,5),false,(343759/500000)⟩, ⟨areaIndex (2,8,9),false,(137409/200000)⟩, ⟨areaIndex (2,4,5),true,(7041/25000)⟩,
   ⟨areaIndex (2,5,7),false,(624473/1000000)⟩, ⟨areaIndex (2,3,4),true,(156241/500000)⟩, ⟨areaIndex (0,5,7),false,(659581/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(1472/15625)⟩, ⟨areaIndex (2,4,8),true,(2391/25000)⟩, ⟨areaIndex (2,3,7),true,(23709/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[20, 82, 117, 118, 22, 2, 93],⟨areaIndex (3,4,7),true,(66093/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[21, 83, 118, 119, 121, 2],⟨areaIndex (4,7,9),true,(136977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[77, 90, 109, 112, 2, 101, 21],⟨areaIndex (2,7,8),true,(115169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[46, 28, 22, 14, 133, 27, 131],⟨areaIndex (0,1,7),true,(21793/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[7, 92, 100, 14, 134, 27, 132],⟨areaIndex (0,1,8),true,(12159/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 90, 2, 101, 12, 99, 4],⟨areaIndex (3,4,8),true,(65761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 91, 3, 102, 109, 31],⟨areaIndex (3,5,8),true,(65653/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[11, 89, 42, 4, 110, 0, 22],⟨areaIndex (3,5,7),true,(191691/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 90],⟨areaIndex (0,4,9),true,(347029/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 134, 122],⟨areaIndex (0,1,3),true,(45043/125000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 131, 120],⟨areaIndex (0,1,4),true,(30759/100000)⟩⟩, .regular ⟨.polynomial 31,[135, 132, 5],⟨areaIndex (0,3,4),true,(158761/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(158761/500000)⟩, ⟨areaIndex (0,1,4),true,(30759/100000)⟩, ⟨areaIndex (0,1,3),true,(45043/125000)⟩,
   ⟨areaIndex (0,4,9),true,(347029/500000)⟩, ⟨areaIndex (3,5,7),true,(191691/1000000)⟩, ⟨areaIndex (3,5,8),true,(65653/500000)⟩,
   ⟨areaIndex (3,4,8),true,(65761/500000)⟩, ⟨areaIndex (0,1,8),true,(12159/100000)⟩, ⟨areaIndex (0,1,7),true,(21793/125000)⟩,
   ⟨areaIndex (2,7,8),true,(115169/1000000)⟩, ⟨areaIndex (4,7,9),true,(136977/1000000)⟩, ⟨areaIndex (3,4,7),true,(66093/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 0,[90, 129, 10],⟨areaIndex (0,4,7),false,(128557/200000)⟩⟩, .regular ⟨.polynomial 1,[91, 134, 14],⟨areaIndex (0,8,9),false,(588317/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[110, 11, 99],⟨areaIndex (2,5,7),true,(301169/1000000)⟩⟩, .regular ⟨.polynomial 6,[145, 110, 32, 130, 94],⟨areaIndex (1,2,5),true,(112567/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[144, 111, 135, 0, 90],⟨areaIndex (0,2,5),true,(73199/500000)⟩⟩, .regular ⟨.polynomial 10,[22, 32, 112, 111, 60],⟨areaIndex (4,5,9),true,(104359/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[141, 0, 137, 111, 96],⟨areaIndex (3,5,9),true,(6707/62500)⟩⟩, .regular ⟨.polynomial 13,[10, 101, 136, 20, 5],⟨areaIndex (4,7,9),true,(69989/500000)⟩⟩,
   .regular ⟨.polynomial 14,[139, 102, 137, 32, 6],⟨areaIndex (5,7,9),true,(65149/500000)⟩⟩, .regular ⟨.polynomial 15,[106, 12, 103, 143, 0, 142, 8],⟨areaIndex (5,8,9),true,(5309/40000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 113, 117, 135, 137, 14, 96],⟨areaIndex (2,3,7),true,(23817/250000)⟩⟩, .regular ⟨.polynomial 34,[7, 24, 118, 133, 138, 111, 97],⟨areaIndex (2,4,8),true,(48611/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(48611/500000)⟩, ⟨areaIndex (2,3,7),true,(23817/250000)⟩, ⟨areaIndex (5,8,9),true,(5309/40000)⟩,
   ⟨areaIndex (5,7,9),true,(65149/500000)⟩, ⟨areaIndex (4,7,9),true,(69989/500000)⟩, ⟨areaIndex (3,5,9),true,(6707/62500)⟩,
   ⟨areaIndex (4,5,9),true,(104359/1000000)⟩, ⟨areaIndex (0,2,5),true,(73199/500000)⟩, ⟨areaIndex (1,2,5),true,(112567/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(301169/1000000)⟩, ⟨areaIndex (0,8,9),false,(588317/1000000)⟩, ⟨areaIndex (0,4,7),false,(128557/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[146, 106, 6, 142, 15, 109, 101],⟨areaIndex (4,7,8),true,(18869/200000)⟩⟩, .regular ⟨.polynomial 24,[102, 142, 4],⟨areaIndex (0,5,7),false,(655403/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 125, 25],⟨areaIndex (2,3,4),true,(160227/500000)⟩⟩, .regular ⟨.polynomial 37,[70, 4, 19],⟨areaIndex (2,5,7),false,(620041/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 124, 116],⟨areaIndex (2,4,5),true,(141611/500000)⟩⟩, .regular ⟨.polynomial 26,[125, 101, 7],⟨areaIndex (2,8,9),false,(68459/100000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(339773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[5, 116, 149, 96, 22, 13, 11],⟨areaIndex (4,8,9),true,(19367/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[109, 11, 149, 79, 162, 16, 147],⟨areaIndex (1,2,7),true,(9507/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[19, 115, 150, 151, 21, 27, 126],⟨areaIndex (3,4,7),true,(134581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[20, 116, 151, 152, 25, 2],⟨areaIndex (4,7,9),true,(14033/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[110, 123, 142, 145, 2, 134, 20],⟨areaIndex (2,7,8),true,(7213/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(7213/62500)⟩, ⟨areaIndex (4,7,9),true,(14033/100000)⟩, ⟨areaIndex (3,4,7),true,(134581/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(9507/100000)⟩, ⟨areaIndex (4,8,9),true,(19367/100000)⟩, ⟨areaIndex (2,4,5),false,(339773/500000)⟩,
   ⟨areaIndex (2,8,9),false,(68459/100000)⟩, ⟨areaIndex (2,4,5),true,(141611/500000)⟩, ⟨areaIndex (2,5,7),false,(620041/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(160227/500000)⟩, ⟨areaIndex (0,5,7),false,(655403/1000000)⟩, ⟨areaIndex (4,7,8),true,(18869/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[79, 28, 21, 13, 166, 26, 164],⟨areaIndex (0,1,7),true,(181771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 125, 133, 13, 167, 26, 165],⟨areaIndex (0,1,8),true,(122367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 123, 2, 134, 11, 132, 4],⟨areaIndex (3,4,8),true,(16669/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 124, 3, 135, 142, 31],⟨areaIndex (3,5,8),true,(33211/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[10, 122, 75, 4, 143, 0, 21],⟨areaIndex (3,5,7),true,(38517/200000)⟩⟩, .regular ⟨.polynomial 39,[16, 123],⟨areaIndex (0,4,9),true,(138839/200000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 167, 155],⟨areaIndex (0,1,3),true,(367771/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 164, 153],⟨areaIndex (0,1,4),true,(308367/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[168, 165, 5],⟨areaIndex (0,3,4),true,(39919/125000)⟩⟩, .regular ⟨.polynomial 0,[123, 162, 10],⟨areaIndex (0,4,7),false,(79929/125000)⟩⟩,
   .regular ⟨.polynomial 1,[124, 167, 14],⟨areaIndex (0,8,9),false,(146523/250000)⟩⟩, .regular ⟨.polynomial 32,[143, 11, 132],⟨areaIndex (2,5,7),true,(9419/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(9419/31250)⟩, ⟨areaIndex (0,8,9),false,(146523/250000)⟩, ⟨areaIndex (0,4,7),false,(79929/125000)⟩,
   ⟨areaIndex (0,3,4),true,(39919/125000)⟩, ⟨areaIndex (0,1,4),true,(308367/1000000)⟩, ⟨areaIndex (0,1,3),true,(367771/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(138839/200000)⟩, ⟨areaIndex (3,5,7),true,(38517/200000)⟩, ⟨areaIndex (3,5,8),true,(33211/250000)⟩,
   ⟨areaIndex (3,4,8),true,(16669/125000)⟩, ⟨areaIndex (0,1,8),true,(122367/1000000)⟩, ⟨areaIndex (0,1,7),true,(181771/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 6,[178, 143, 31, 163, 127],⟨areaIndex (1,2,5),true,(56309/500000)⟩⟩, .regular ⟨.polynomial 8,[177, 144, 168, 0, 123],⟨areaIndex (0,2,5),true,(29287/200000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 31, 145, 144, 93],⟨areaIndex (4,5,9),true,(104669/1000000)⟩⟩, .regular ⟨.polynomial 12,[174, 0, 170, 144, 129],⟨areaIndex (3,5,9),true,(107411/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 134, 169, 20, 5],⟨areaIndex (4,7,9),true,(35221/250000)⟩⟩, .regular ⟨.polynomial 14,[172, 135, 170, 31, 6],⟨areaIndex (5,7,9),true,(131183/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[139, 12, 136, 176, 0, 175, 8],⟨areaIndex (5,8,9),true,(13357/100000)⟩⟩, .regular ⟨.polynomial 33,[6, 146, 150, 168, 170, 14, 129],⟨areaIndex (2,3,7),true,(95359/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 24, 151, 166, 171, 144, 130],⟨areaIndex (2,4,8),true,(97489/1000000)⟩⟩, .regular ⟨.polynomial 35,[179, 139, 6, 175, 15, 142, 134],⟨areaIndex (4,7,8),true,(94393/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[135, 175, 4],⟨areaIndex (0,5,7),false,(327259/500000)⟩⟩, .regular ⟨.polynomial 36,[3, 158, 25],⟨areaIndex (2,3,4),true,(16147/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(16147/50000)⟩, ⟨areaIndex (0,5,7),false,(327259/500000)⟩, ⟨areaIndex (4,7,8),true,(94393/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(97489/1000000)⟩, ⟨areaIndex (2,3,7),true,(95359/1000000)⟩, ⟨areaIndex (5,8,9),true,(13357/100000)⟩,
   ⟨areaIndex (5,7,9),true,(131183/1000000)⟩, ⟨areaIndex (4,7,9),true,(35221/250000)⟩, ⟨areaIndex (3,5,9),true,(107411/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(104669/1000000)⟩, ⟨areaIndex (0,2,5),true,(29287/200000)⟩, ⟨areaIndex (1,2,5),true,(56309/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 37,[103, 4, 19],⟨areaIndex (2,5,7),false,(38691/62500)⟩⟩, .regular ⟨.polynomial 38,[4, 157, 149],⟨areaIndex (2,4,5),true,(283489/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[158, 134, 7],⟨areaIndex (2,8,9),false,(136749/200000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(33853/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[5, 149, 182, 129, 22, 13, 11],⟨areaIndex (4,8,9),true,(194171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[142, 11, 182, 112, 195, 16, 180],⟨areaIndex (1,2,7),true,(23769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[19, 148, 183, 184, 21, 27, 159],⟨areaIndex (3,4,7),true,(3383/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[20, 149, 184, 185, 25, 2],⟨areaIndex (4,7,9),true,(35241/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[143, 156, 175, 178, 2, 167, 20],⟨areaIndex (2,7,8),true,(57717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[112, 28, 21, 13, 199, 26, 197],⟨areaIndex (0,1,7),true,(18431/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 158, 166, 13, 200, 26, 198],⟨areaIndex (0,1,8),true,(61291/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 156, 2, 167, 11, 165, 4],⟨areaIndex (3,4,8),true,(133901/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(133901/1000000)⟩, ⟨areaIndex (0,1,8),true,(61291/500000)⟩, ⟨areaIndex (0,1,7),true,(18431/100000)⟩,
   ⟨areaIndex (2,7,8),true,(57717/500000)⟩, ⟨areaIndex (4,7,9),true,(35241/250000)⟩, ⟨areaIndex (3,4,7),true,(3383/25000)⟩,
   ⟨areaIndex (1,2,7),true,(23769/250000)⟩, ⟨areaIndex (4,8,9),true,(194171/1000000)⟩, ⟨areaIndex (2,4,5),false,(33853/50000)⟩,
   ⟨areaIndex (2,8,9),false,(136749/200000)⟩, ⟨areaIndex (2,4,5),true,(283489/1000000)⟩, ⟨areaIndex (2,5,7),false,(38691/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 157, 3, 168, 175, 31],⟨areaIndex (3,5,8),true,(13319/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[10, 155, 108, 4, 176, 0, 21],⟨areaIndex (3,5,7),true,(19283/100000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 156],⟨areaIndex (0,4,9),true,(694243/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 200, 188],⟨areaIndex (0,1,3),true,(37031/100000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 197, 186],⟨areaIndex (0,1,4),true,(154291/500000)⟩⟩, .regular ⟨.polynomial 31,[201, 198, 5],⟨areaIndex (0,3,4),true,(319901/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[156, 195, 10],⟨areaIndex (0,4,7),false,(319399/500000)⟩⟩, .regular ⟨.polynomial 1,[157, 200, 14],⟨areaIndex (0,8,9),false,(585591/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[176, 11, 165],⟨areaIndex (2,5,7),true,(150717/500000)⟩⟩, .regular ⟨.polynomial 6,[211, 176, 31, 196, 160],⟨areaIndex (1,2,5),true,(112623/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 30, 177, 176, 125],⟨areaIndex (4,5,9),true,(104731/1000000)⟩⟩, .regular ⟨.polynomial 12,[206, 0, 202, 176, 161],⟨areaIndex (3,5,9),true,(107431/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(107431/1000000)⟩, ⟨areaIndex (4,5,9),true,(104731/1000000)⟩, ⟨areaIndex (1,2,5),true,(112623/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(150717/500000)⟩, ⟨areaIndex (0,8,9),false,(585591/1000000)⟩, ⟨areaIndex (0,4,7),false,(319399/500000)⟩,
   ⟨areaIndex (0,3,4),true,(319901/1000000)⟩, ⟨areaIndex (0,1,4),true,(154291/500000)⟩, ⟨areaIndex (0,1,3),true,(37031/100000)⟩,
   ⟨areaIndex (0,4,9),true,(694243/1000000)⟩, ⟨areaIndex (3,5,7),true,(19283/100000)⟩, ⟨areaIndex (3,5,8),true,(13319/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[9, 166, 201, 19, 4],⟨areaIndex (4,7,9),true,(35273/250000)⟩⟩, .regular ⟨.polynomial 14,[204, 167, 202, 30, 5],⟨areaIndex (5,7,9),true,(131429/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[171, 11, 168, 208, 0, 207, 7],⟨areaIndex (5,8,9),true,(26749/200000)⟩⟩, .regular ⟨.polynomial 33,[5, 178, 182, 200, 202, 13, 161],⟨areaIndex (2,3,7),true,(47691/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 23, 183, 198, 203, 176, 162],⟨areaIndex (2,4,8),true,(24387/250000)⟩⟩, .regular ⟨.polynomial 35,[211, 171, 6, 207, 14, 174, 166],⟨areaIndex (4,7,8),true,(23601/250000)⟩⟩,
   .regular ⟨.polynomial 24,[167, 207, 4],⟨areaIndex (0,5,7),false,(10223/15625)⟩⟩, .regular ⟨.polynomial 36,[3, 190, 24],⟨areaIndex (2,3,4),true,(161851/500000)⟩⟩,
   .regular ⟨.polynomial 37,[135, 4, 18],⟨areaIndex (2,5,7),false,(154697/250000)⟩⟩, .regular ⟨.polynomial 38,[4, 189, 181],⟨areaIndex (2,4,5),true,(70887/250000)⟩⟩,
   .regular ⟨.polynomial 26,[190, 166, 7],⟨areaIndex (2,8,9),false,(68357/100000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(338149/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(338149/500000)⟩, ⟨areaIndex (2,8,9),false,(68357/100000)⟩, ⟨areaIndex (2,4,5),true,(70887/250000)⟩,
   ⟨areaIndex (2,5,7),false,(154697/250000)⟩, ⟨areaIndex (2,3,4),true,(161851/500000)⟩, ⟨areaIndex (0,5,7),false,(10223/15625)⟩,
   ⟨areaIndex (4,7,8),true,(23601/250000)⟩, ⟨areaIndex (2,4,8),true,(24387/250000)⟩, ⟨areaIndex (2,3,7),true,(47691/500000)⟩,
   ⟨areaIndex (5,8,9),true,(26749/200000)⟩, ⟨areaIndex (5,7,9),true,(131429/1000000)⟩, ⟨areaIndex (4,7,9),true,(35273/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[5, 181, 214, 161, 21, 13, 11],⟨areaIndex (4,8,9),true,(194287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[17, 179, 214, 215, 19, 25, 190],⟨areaIndex (3,4,7),true,(13553/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[18, 180, 215, 216, 23, 1],⟨areaIndex (4,7,9),true,(14111/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[174, 187, 206, 209, 33, 198, 18],⟨areaIndex (2,7,8),true,(115437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[143, 26, 19, 12, 230, 24, 228],⟨areaIndex (0,1,7),true,(185161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[5, 189, 197, 12, 231, 24, 229],⟨areaIndex (0,1,8),true,(24529/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 187, 2, 198, 10, 196, 4],⟨areaIndex (3,4,8),true,(26813/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 188, 3, 199, 206, 29],⟨areaIndex (3,5,8),true,(26657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[9, 186, 139, 4, 207, 0, 20],⟨areaIndex (3,5,7),true,(96443/500000)⟩⟩, .regular ⟨.polynomial 39,[15, 187],⟨areaIndex (0,4,9),true,(347127/500000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 231, 219],⟨areaIndex (0,1,3),true,(371161/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 228, 217],⟨areaIndex (0,1,4),true,(61729/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(61729/200000)⟩, ⟨areaIndex (0,1,3),true,(371161/1000000)⟩, ⟨areaIndex (0,4,9),true,(347127/500000)⟩,
   ⟨areaIndex (3,5,7),true,(96443/500000)⟩, ⟨areaIndex (3,5,8),true,(26657/200000)⟩, ⟨areaIndex (3,4,8),true,(26813/200000)⟩,
   ⟨areaIndex (0,1,8),true,(24529/200000)⟩, ⟨areaIndex (0,1,7),true,(185161/1000000)⟩, ⟨areaIndex (2,7,8),true,(115437/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(14111/100000)⟩, ⟨areaIndex (3,4,7),true,(13553/100000)⟩, ⟨areaIndex (4,8,9),true,(194287/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[232, 229, 5],⟨areaIndex (0,3,4),true,(64013/200000)⟩⟩, .regular ⟨.polynomial 0,[187, 226, 10],⟨areaIndex (0,4,7),false,(159663/250000)⟩⟩,
   .regular ⟨.polynomial 1,[188, 231, 13],⟨areaIndex (0,8,9),false,(23419/40000)⟩⟩, .regular ⟨.polynomial 32,[207, 11, 196],⟨areaIndex (2,5,7),true,(301437/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 28, 207, 206, 155],⟨areaIndex (4,5,9),true,(20949/200000)⟩⟩, .regular ⟨.polynomial 12,[236, 0, 232, 206, 191],⟨areaIndex (3,5,9),true,(21487/200000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 196, 231, 17, 3],⟨areaIndex (4,7,9),true,(7057/50000)⟩⟩, .regular ⟨.polynomial 14,[234, 197, 232, 28, 4],⟨areaIndex (5,7,9),true,(131483/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[201, 10, 198, 238, 0, 237, 6],⟨areaIndex (5,8,9),true,(26757/200000)⟩⟩, .regular ⟨.polynomial 33,[35, 208, 212, 230, 232, 12, 191],⟨areaIndex (2,3,7),true,(23847/250000)⟩⟩,
   .regular ⟨.polynomial 34,[36, 21, 213, 228, 233, 206, 192],⟨areaIndex (2,4,8),true,(97561/1000000)⟩⟩, .regular ⟨.polynomial 35,[241, 201, 6, 237, 13, 204, 196],⟨areaIndex (4,7,8),true,(94407/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(94407/1000000)⟩, ⟨areaIndex (2,4,8),true,(97561/1000000)⟩, ⟨areaIndex (2,3,7),true,(23847/250000)⟩,
   ⟨areaIndex (5,8,9),true,(26757/200000)⟩, ⟨areaIndex (5,7,9),true,(131483/1000000)⟩, ⟨areaIndex (4,7,9),true,(7057/50000)⟩,
   ⟨areaIndex (3,5,9),true,(21487/200000)⟩, ⟨areaIndex (4,5,9),true,(20949/200000)⟩, ⟨areaIndex (2,5,7),true,(301437/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(23419/40000)⟩, ⟨areaIndex (0,4,7),false,(159663/250000)⟩, ⟨areaIndex (0,3,4),true,(64013/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 24,[197, 237, 4],⟨areaIndex (0,5,7),false,(327109/500000)⟩⟩, .regular ⟨.polynomial 36,[3, 220, 23],⟨areaIndex (2,3,4),true,(161959/500000)⟩⟩,
   .regular ⟨.polynomial 37,[165, 4, 17],⟨areaIndex (2,5,7),false,(309363/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 219, 211],⟨areaIndex (2,4,5),true,(283561/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[220, 196, 7],⟨areaIndex (2,8,9),false,(68353/100000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(338041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[5, 211, 244, 191, 20, 13, 11],⟨areaIndex (4,8,9),true,(97157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[16, 209, 244, 245, 18, 24, 220],⟨areaIndex (3,4,7),true,(135591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[17, 210, 245, 246, 22, 1],⟨areaIndex (4,7,9),true,(17643/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[172, 24, 17, 11, 259, 22, 257],⟨areaIndex (0,1,7),true,(37089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 218, 226, 11, 260, 22, 258],⟨areaIndex (0,1,8),true,(122663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 216, 31, 227, 9, 225, 3],⟨areaIndex (3,4,8),true,(13411/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(13411/100000)⟩, ⟨areaIndex (0,1,8),true,(122663/1000000)⟩, ⟨areaIndex (0,1,7),true,(37089/200000)⟩,
   ⟨areaIndex (4,7,9),true,(17643/125000)⟩, ⟨areaIndex (3,4,7),true,(135591/1000000)⟩, ⟨areaIndex (4,8,9),true,(97157/500000)⟩,
   ⟨areaIndex (2,4,5),false,(338041/500000)⟩, ⟨areaIndex (2,8,9),false,(68353/100000)⟩, ⟨areaIndex (2,4,5),true,(283561/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(309363/500000)⟩, ⟨areaIndex (2,3,4),true,(161959/500000)⟩, ⟨areaIndex (0,5,7),false,(327109/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 217, 32, 228, 235, 27],⟨areaIndex (3,5,8),true,(66653/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[8, 215, 168, 33, 236, 0, 19],⟨areaIndex (3,5,7),true,(96449/500000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 216],⟨areaIndex (0,4,9),true,(694257/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 260, 248],⟨areaIndex (0,1,3),true,(74289/200000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 257, 246],⟨areaIndex (0,1,4),true,(308663/1000000)⟩⟩, .regular ⟨.polynomial 31,[261, 258, 5],⟨areaIndex (0,3,4),true,(32011/100000)⟩⟩,
   .regular ⟨.polynomial 0,[216, 255, 9],⟨areaIndex (0,4,7),false,(319309/500000)⟩⟩, .regular ⟨.polynomial 1,[217, 260, 12],⟨areaIndex (0,8,9),false,(73181/125000)⟩⟩,
   .regular ⟨.polynomial 40,[183, 22, 6],⟨areaIndex (2,5,7),false,(309357/500000)⟩⟩, .regular ⟨.polynomial 10,[17, 27, 236, 235, 184],⟨areaIndex (4,5,9),true,(104747/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[245, 227, 238, 8, 1],⟨areaIndex (3,5,8),true,(133311/1000000)⟩⟩, .regular ⟨.polynomial 12,[266, 1, 262, 236, 221],⟨areaIndex (3,5,9),true,(26859/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(26859/250000)⟩, ⟨areaIndex (3,5,8),true,(133311/1000000)⟩, ⟨areaIndex (4,5,9),true,(104747/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(309357/500000)⟩, ⟨areaIndex (0,8,9),false,(73181/125000)⟩, ⟨areaIndex (0,4,7),false,(319309/500000)⟩,
   ⟨areaIndex (0,3,4),true,(32011/100000)⟩, ⟨areaIndex (0,1,4),true,(308663/1000000)⟩, ⟨areaIndex (0,1,3),true,(74289/200000)⟩,
   ⟨areaIndex (0,4,9),true,(694257/1000000)⟩, ⟨areaIndex (3,5,7),true,(96449/500000)⟩, ⟨areaIndex (3,5,8),true,(66653/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 13,[9, 226, 261, 17, 4],⟨areaIndex (4,7,9),true,(141151/1000000)⟩⟩, .regular ⟨.polynomial 14,[264, 227, 262, 28, 5],⟨areaIndex (5,7,9),true,(26299/200000)⟩⟩,
   .regular ⟨.polynomial 15,[231, 11, 228, 268, 0, 267, 7],⟨areaIndex (5,8,9),true,(26759/200000)⟩⟩, .regular ⟨.polynomial 33,[65, 238, 242, 260, 262, 13, 221],⟨areaIndex (2,3,7),true,(95389/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[66, 21, 243, 258, 263, 236, 222],⟨areaIndex (2,4,8),true,(24391/250000)⟩⟩, .regular ⟨.polynomial 24,[226, 266, 3],⟨areaIndex (0,5,7),false,(327103/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 249, 22],⟨areaIndex (2,3,4),true,(16199/50000)⟩⟩, .regular ⟨.polynomial 37,[194, 3, 17],⟨areaIndex (2,5,7),false,(618713/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 248, 240],⟨areaIndex (2,4,5),true,(70891/250000)⟩⟩, .regular ⟨.polynomial 26,[249, 225, 6],⟨areaIndex (2,8,9),false,(2136/3125)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(33801/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[5, 240, 273, 220, 20, 13, 10],⟨areaIndex (4,8,9),true,(194319/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(194319/1000000)⟩, ⟨areaIndex (2,4,5),false,(33801/50000)⟩, ⟨areaIndex (2,8,9),false,(2136/3125)⟩,
   ⟨areaIndex (2,4,5),true,(70891/250000)⟩, ⟨areaIndex (2,5,7),false,(618713/1000000)⟩, ⟨areaIndex (2,3,4),true,(16199/50000)⟩,
   ⟨areaIndex (0,5,7),false,(327103/500000)⟩, ⟨areaIndex (2,4,8),true,(24391/250000)⟩, ⟨areaIndex (2,3,7),true,(95389/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(26759/200000)⟩, ⟨areaIndex (5,7,9),true,(26299/200000)⟩, ⟨areaIndex (4,7,9),true,(141151/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[16, 238, 273, 274, 18, 24, 249],⟨areaIndex (3,4,7),true,(135607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[17, 239, 274, 275, 22, 1],⟨areaIndex (4,7,9),true,(4411/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[201, 24, 46, 10, 288, 22, 286],⟨areaIndex (0,1,7),true,(185539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 247, 255, 10, 289, 22, 287],⟨areaIndex (0,1,8),true,(30667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 245, 60, 256, 9, 254, 3],⟨areaIndex (3,4,8),true,(134123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[7, 243, 196, 61, 264, 18, 17],⟨areaIndex (3,5,7),true,(192901/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 287, 275],⟨areaIndex (0,1,3),true,(371539/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 284, 273],⟨areaIndex (0,1,4),true,(77167/250000)⟩⟩,
   .regular ⟨.polynomial 31,[288, 285, 3],⟨areaIndex (0,3,4),true,(320123/1000000)⟩⟩, .regular ⟨.polynomial 0,[243, 282, 7],⟨areaIndex (0,4,7),false,(63861/100000)⟩⟩,
   .regular ⟨.polynomial 1,[244, 287, 10],⟨areaIndex (0,8,9),false,(585443/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 266, 10],⟨areaIndex (2,3,4),true,(80999/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(80999/250000)⟩, ⟨areaIndex (0,8,9),false,(585443/1000000)⟩, ⟨areaIndex (0,4,7),false,(63861/100000)⟩,
   ⟨areaIndex (0,3,4),true,(320123/1000000)⟩, ⟨areaIndex (0,1,4),true,(77167/250000)⟩, ⟨areaIndex (0,1,3),true,(371539/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(192901/1000000)⟩, ⟨areaIndex (3,4,8),true,(134123/1000000)⟩, ⟨areaIndex (0,1,8),true,(30667/250000)⟩,
   ⟨areaIndex (0,1,7),true,(185539/1000000)⟩, ⟨areaIndex (4,7,9),true,(4411/31250)⟩, ⟨areaIndex (3,4,7),true,(135607/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 40,[211, 20, 6],⟨areaIndex (2,5,7),false,(61871/100000)⟩⟩, .regular ⟨.polynomial 10,[16, 25, 264, 263, 212],⟨areaIndex (4,5,9),true,(26187/250000)⟩⟩,
   .regular ⟨.polynomial 41,[273, 255, 266, 8, 1],⟨areaIndex (3,5,8),true,(2083/15625)⟩⟩, .regular ⟨.polynomial 13,[36, 253, 288, 15, 4],⟨areaIndex (4,7,9),true,(141153/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[291, 254, 289, 25, 5],⟨areaIndex (5,7,9),true,(65749/500000)⟩⟩, .regular ⟨.polynomial 15,[258, 38, 255, 295, 0, 294, 7],⟨areaIndex (5,8,9),true,(133797/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[92, 18, 269, 284, 289, 262, 248],⟨areaIndex (2,4,8),true,(19513/200000)⟩⟩, .regular ⟨.polynomial 35,[297, 257, 5, 293, 40, 260, 252],⟨areaIndex (4,7,8),true,(11801/125000)⟩⟩,
   .regular ⟨.polynomial 24,[253, 293, 3],⟨areaIndex (0,5,7),false,(654203/1000000)⟩⟩, .regular ⟨.polynomial 26,[273, 249, 3],⟨areaIndex (2,8,9),false,(341759/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10],⟨areaIndex (2,4,5),false,(169001/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[2, 264, 297, 244, 44, 9, 7],⟨areaIndex (4,8,9),true,(2429/12500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(2429/12500)⟩, ⟨areaIndex (2,4,5),false,(169001/250000)⟩, ⟨areaIndex (2,8,9),false,(341759/500000)⟩,
   ⟨areaIndex (0,5,7),false,(654203/1000000)⟩, ⟨areaIndex (4,7,8),true,(11801/125000)⟩, ⟨areaIndex (2,4,8),true,(19513/200000)⟩,
   ⟨areaIndex (5,8,9),true,(133797/1000000)⟩, ⟨areaIndex (5,7,9),true,(65749/500000)⟩, ⟨areaIndex (4,7,9),true,(141153/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(2083/15625)⟩, ⟨areaIndex (4,5,9),true,(26187/250000)⟩, ⟨areaIndex (2,5,7),false,(61871/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[13, 262, 297, 298, 15, 19, 273],⟨areaIndex (3,4,7),true,(135611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[224, 19, 69, 33, 311, 18, 309],⟨areaIndex (0,1,7),true,(185571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[3, 270, 278, 7, 312, 18, 310],⟨areaIndex (0,1,8),true,(12267/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 268, 83, 279, 15, 277, 2],⟨areaIndex (3,4,8),true,(67063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[6, 266, 219, 84, 287, 13, 40],⟨areaIndex (3,5,7),true,(96451/500000)⟩⟩, .regular ⟨.polynomial 39,[9, 267],⟨areaIndex (0,4,9),true,(347129/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 311, 299],⟨areaIndex (0,1,3),true,(371571/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 308, 297],⟨areaIndex (0,1,4),true,(30867/100000)⟩⟩,
   .regular ⟨.polynomial 31,[312, 309, 4],⟨areaIndex (0,3,4),true,(160063/500000)⟩⟩, .regular ⟨.polynomial 1,[267, 310, 9],⟨areaIndex (0,8,9),false,(292721/500000)⟩⟩,
   .regular ⟨.polynomial 14,[309, 272, 307, 16, 0],⟨areaIndex (5,7,9),true,(131499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 273, 308, 309, 2, 7, 284],⟨areaIndex (3,4,7),true,(33903/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(33903/250000)⟩, ⟨areaIndex (5,7,9),true,(131499/1000000)⟩, ⟨areaIndex (0,8,9),false,(292721/500000)⟩,
   ⟨areaIndex (0,3,4),true,(160063/500000)⟩, ⟨areaIndex (0,1,4),true,(30867/100000)⟩, ⟨areaIndex (0,1,3),true,(371571/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(347129/500000)⟩, ⟨areaIndex (3,5,7),true,(96451/500000)⟩, ⟨areaIndex (3,4,8),true,(67063/500000)⟩,
   ⟨areaIndex (0,1,8),true,(12267/100000)⟩, ⟨areaIndex (0,1,7),true,(185571/1000000)⟩, ⟨areaIndex (3,4,7),true,(135611/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[235, 7, 80, 44, 322, 5, 320],⟨areaIndex (0,1,7),true,(185581/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 318, 306],⟨areaIndex (0,1,3),true,(371581/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[46, 293, 2],⟨areaIndex (2,3,4),true,(324001/1000000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,4,5),false,(675999/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(675999/1000000)⟩, ⟨areaIndex (2,3,4),true,(324001/1000000)⟩, ⟨areaIndex (0,1,3),true,(371581/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(185581/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(371581/1000000)⟩, ⟨areaIndex (0,1,4),true,(30867/100000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347129/500000)⟩, ⟨areaIndex (0,5,7),true,(289681/1000000)⟩, ⟨areaIndex (0,5,8),true,(103681/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(23769/250000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(675999/1000000)⟩, ⟨areaIndex (2,5,7),true,(301437/1000000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(131499/1000000)⟩, ⟨areaIndex (5,8,9),true,(133797/1000000)⟩]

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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpmpStage0
