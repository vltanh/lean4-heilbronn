module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpppStage0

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
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩,
   ⟨areaIndex (1,4,5),false,(87253/100000)⟩, ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(76669298353/100000000000)⟩,
   ⟨areaIndex (0,1,9),false,(28603284870041/39250000000000)⟩, ⟨areaIndex (0,1,5),false,(518307935757/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(204024386513/250000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (76669298353/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (28603284870041/39250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (518307935757/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (204024386513/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 1 2 5 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 7 2 3 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 9 2 3 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 0 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 9 0 2 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 1 3 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 9 1 3 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 4 0 2 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,1,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,5,9) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 0 8 1 2 3 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 8 2 3 5 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 7 0 1 5 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 7 1 2 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,5,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,5,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 5 0 3 8 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 8 1 2 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .fan (2,3,4) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 20, 12],⟨areaIndex (2,5,7),false,(144863/200000)⟩⟩, .regular ⟨.polynomial 0,[1, 24, 21],⟨areaIndex (5,7,9),false,(107663/200000)⟩⟩,
   .regular ⟨.polynomial 1,[61, 23, 57, 41, 9],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 2,[32, 24, 30, 26, 4],⟨areaIndex (2,7,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[57, 41, 56, 42, 15],⟨areaIndex (3,5,7),true,(693/6250)⟩⟩, .regular ⟨.polynomial 4,[62, 26, 50, 2, 7],⟨areaIndex (0,2,5),true,(48213/500000)⟩⟩,
   .regular ⟨.polynomial 5,[36, 19, 28, 1, 5],⟨areaIndex (3,5,8),true,(6459/62500)⟩⟩, .regular ⟨.polynomial 6,[54, 3, 50, 30, 5],⟨areaIndex (0,2,7),true,(96779/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[53, 4, 51, 29, 15],⟨areaIndex (5,7,9),true,(130681/1000000)⟩⟩, .regular ⟨.polynomial 8,[32, 65, 0, 68, 5, 66, 9],⟨areaIndex (0,1,7),true,(27109/250000)⟩⟩,
   .regular ⟨.polynomial 9,[40, 53, 27, 2, 37, 57, 10],⟨areaIndex (0,3,7),true,(109291/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 54, 34, 61, 40, 56, 18],⟨areaIndex (3,5,7),true,(6711/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(6711/40000)⟩, ⟨areaIndex (0,3,7),true,(109291/1000000)⟩, ⟨areaIndex (0,1,7),true,(27109/250000)⟩,
   ⟨areaIndex (5,7,9),true,(130681/1000000)⟩, ⟨areaIndex (0,2,7),true,(96779/1000000)⟩, ⟨areaIndex (3,5,8),true,(6459/62500)⟩,
   ⟨areaIndex (0,2,5),true,(48213/500000)⟩, ⟨areaIndex (3,5,7),true,(693/6250)⟩, ⟨areaIndex (2,7,9),true,(93731/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (5,7,9),false,(107663/200000)⟩, ⟨areaIndex (2,5,7),false,(144863/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[59, 47, 55, 50, 57, 49, 23],⟨areaIndex (5,7,9),true,(71337/500000)⟩⟩, .regular ⟨.polynomial 12,[30, 53, 34, 50, 40, 46, 14],⟨areaIndex (1,7,9),true,(10269/100000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 0, 37, 70, 61, 53, 16],⟨areaIndex (0,2,7),true,(58333/500000)⟩⟩, .regular ⟨.polynomial 14,[52, 36, 31, 12, 50, 38, 16],⟨areaIndex (1,7,9),true,(103891/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 55, 49, 43, 53, 37, 20],⟨areaIndex (2,7,9),true,(53573/500000)⟩⟩, .regular ⟨.polynomial 16,[2, 35, 0, 71, 60, 48, 24],⟨areaIndex (3,4,7),true,(3003/31250)⟩⟩,
   .regular ⟨.polynomial 17,[8, 7, 55],⟨areaIndex (0,1,3),true,(310727/1000000)⟩⟩, .regular ⟨.polynomial 18,[4, 62, 2],⟨areaIndex (0,2,9),true,(79203/250000)⟩⟩,
   .regular ⟨.polynomial 19,[71, 66, 13],⟨areaIndex (0,3,5),true,(4521/15625)⟩⟩, .regular ⟨.polynomial 20,[50, 46, 3],⟨areaIndex (2,3,4),true,(17631/62500)⟩⟩,
   .regular ⟨.polynomial 21,[22, 5, 9],⟨areaIndex (2,5,7),false,(132099/200000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [70, 0] ⟨areaIndex (0,2,5),true,(19773/200000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(19773/200000)⟩, ⟨areaIndex (2,5,7),false,(132099/200000)⟩, ⟨areaIndex (2,3,4),true,(17631/62500)⟩,
   ⟨areaIndex (0,3,5),true,(4521/15625)⟩, ⟨areaIndex (0,2,9),true,(79203/250000)⟩, ⟨areaIndex (0,1,3),true,(310727/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3003/31250)⟩, ⟨areaIndex (2,7,9),true,(53573/500000)⟩, ⟨areaIndex (1,7,9),true,(103891/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(58333/500000)⟩, ⟨areaIndex (1,7,9),true,(10269/100000)⟩, ⟨areaIndex (5,7,9),true,(71337/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(44869/62500)⟩⟩,
   .regular ⟨.polynomial 24,[52],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[38, 64, 16, 17, 7, 66, 54],⟨areaIndex (2,7,9),true,(14813/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[37, 12, 71, 18, 38, 33],⟨areaIndex (0,5,7),false,(707441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[36, 1, 72, 14, 83, 7, 47],⟨areaIndex (3,4,7),true,(1501/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[37, 2, 73, 15, 9, 60, 47],⟨areaIndex (3,5,7),true,(25883/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[38, 3, 74, 16, 82, 59, 46],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[38, 25, 78, 83, 75, 48, 19],⟨areaIndex (7,8,9),true,(98257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 46, 77, 79, 92, 30, 73],⟨areaIndex (1,2,8),true,(47319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[38, 3, 67, 71, 73, 61, 55],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[38, 49, 67, 69, 75, 60, 58],⟨areaIndex (2,7,8),true,(4513/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(4513/40000)⟩, ⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (1,2,8),true,(47319/500000)⟩,
   ⟨areaIndex (7,8,9),true,(98257/1000000)⟩, ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,5,7),true,(25883/125000)⟩,
   ⟨areaIndex (3,4,7),true,(1501/10000)⟩, ⟨areaIndex (0,5,7),false,(707441/1000000)⟩, ⟨areaIndex (2,7,9),true,(14813/125000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(44869/62500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 6, 61, 65, 2, 72, 70],⟨areaIndex (1,7,8),true,(29333/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 6, 60, 66, 96, 18, 94],⟨areaIndex (0,1,7),true,(79987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[13, 7, 61, 67, 13],⟨areaIndex (2,5,7),false,(75867/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 53, 61, 63, 98, 97, 96],⟨areaIndex (0,1,8),true,(23419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 53, 4, 62, 18, 59, 10],⟨areaIndex (3,4,8),true,(32681/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 54, 5, 63, 62, 28],⟨areaIndex (5,8,9),true,(64101/500000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 55],⟨areaIndex (2,3,5),true,(28711/40000)⟩⟩, .regular ⟨.polynomial 26,[56, 10],⟨areaIndex (2,5,9),true,(698107/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 92, 78],⟨areaIndex (0,1,4),true,(60619/200000)⟩⟩, .regular ⟨.polynomial 28,[7, 88, 29],⟨areaIndex (0,1,9),true,(71373/200000)⟩⟩,
   .regular ⟨.polynomial 29,[97, 94, 5],⟨areaIndex (0,3,4),true,(79181/250000)⟩⟩, .regular ⟨.polynomial 30,[93, 89, 5],⟨areaIndex (0,5,9),true,(157101/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(157101/500000)⟩, ⟨areaIndex (0,3,4),true,(79181/250000)⟩, ⟨areaIndex (0,1,9),true,(71373/200000)⟩,
   ⟨areaIndex (0,1,4),true,(60619/200000)⟩, ⟨areaIndex (2,5,9),true,(698107/1000000)⟩, ⟨areaIndex (2,3,5),true,(28711/40000)⟩,
   ⟨areaIndex (5,8,9),true,(64101/500000)⟩, ⟨areaIndex (3,4,8),true,(32681/250000)⟩, ⟨areaIndex (0,1,8),true,(23419/200000)⟩,
   ⟨areaIndex (2,5,7),false,(75867/125000)⟩, ⟨areaIndex (0,1,7),true,(79987/500000)⟩, ⟨areaIndex (1,7,8),true,(29333/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[85, 11, 16],⟨areaIndex (1,3,8),true,(328257/1000000)⟩⟩, .regular ⟨.polynomial 32,[81, 12, 62],⟨areaIndex (1,5,7),true,(75833/250000)⟩⟩,
   .regular ⟨.polynomial 33,[72, 14, 63],⟨areaIndex (2,5,7),true,(11953/40000)⟩⟩, .regular ⟨.polynomial 0,[51, 0, 16],⟨areaIndex (5,7,9),false,(231021/500000)⟩⟩,
   .regular ⟨.polynomial 1,[111, 8, 28, 91, 59],⟨areaIndex (1,2,5),true,(53399/500000)⟩⟩, .regular ⟨.polynomial 34,[10, 71, 80, 72, 26],⟨areaIndex (3,5,9),true,(104579/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 67, 76, 23, 15],⟨areaIndex (3,5,8),true,(141711/1000000)⟩⟩, .regular ⟨.polynomial 35,[77, 42, 11, 68, 16],⟨areaIndex (5,8,9),true,(128831/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[103, 21, 99, 5, 4],⟨areaIndex (0,2,7),true,(15039/100000)⟩⟩, .regular ⟨.polynomial 7,[9, 22, 100, 13, 64],⟨areaIndex (5,7,9),true,(161211/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 101, 4, 1, 85, 105, 58],⟨areaIndex (0,3,7),true,(11911/100000)⟩⟩, .regular ⟨.polynomial 36,[100, 105, 16, 19, 6, 110, 63],⟨areaIndex (0,2,8),true,(103649/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(103649/1000000)⟩, ⟨areaIndex (0,3,7),true,(11911/100000)⟩, ⟨areaIndex (5,7,9),true,(161211/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(15039/100000)⟩, ⟨areaIndex (5,8,9),true,(128831/1000000)⟩, ⟨areaIndex (3,5,8),true,(141711/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(104579/1000000)⟩, ⟨areaIndex (1,2,5),true,(53399/500000)⟩, ⟨areaIndex (5,7,9),false,(231021/500000)⟩,
   ⟨areaIndex (2,5,7),true,(11953/40000)⟩, ⟨areaIndex (1,5,7),true,(75833/250000)⟩, ⟨areaIndex (1,3,8),true,(328257/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[6, 0, 16, 111, 87, 106, 35],⟨areaIndex (0,8,9),true,(93067/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 101, 17, 98, 88, 11, 36],⟨areaIndex (1,7,9),true,(56703/500000)⟩⟩,
   .regular ⟨.polynomial 38,[119, 27, 14, 102, 16, 11, 64],⟨areaIndex (0,2,7),true,(1921/12500)⟩⟩, .regular ⟨.polynomial 39,[10, 79, 19, 100, 102, 32, 65],⟨areaIndex (2,3,7),true,(96577/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 5, 101],⟨areaIndex (0,1,3),true,(93021/250000)⟩⟩, .regular ⟨.polynomial 19,[116, 111, 10],⟨areaIndex (0,3,5),true,(327711/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[112, 5, 10],⟨areaIndex (0,5,9),true,(157449/500000)⟩⟩, .regular ⟨.polynomial 20,[3, 92, 37],⟨areaIndex (2,3,4),true,(339677/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 32, 36],⟨areaIndex (2,3,8),true,(327327/1000000)⟩⟩, .regular ⟨.polynomial 21,[69, 34, 11],⟨areaIndex (2,5,7),false,(74957/125000)⟩⟩,
   .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [117, 0] ⟨areaIndex (0,2,5),true,(115457/1000000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(660323/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(660323/1000000)⟩, ⟨areaIndex (0,2,5),true,(115457/1000000)⟩, ⟨areaIndex (2,5,7),false,(74957/125000)⟩,
   ⟨areaIndex (2,3,8),true,(327327/1000000)⟩, ⟨areaIndex (2,3,4),true,(339677/1000000)⟩, ⟨areaIndex (0,5,9),true,(157449/500000)⟩,
   ⟨areaIndex (0,3,5),true,(327711/1000000)⟩, ⟨areaIndex (0,1,3),true,(93021/250000)⟩, ⟨areaIndex (2,3,7),true,(96577/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1921/12500)⟩, ⟨areaIndex (1,7,9),true,(56703/500000)⟩, ⟨areaIndex (0,8,9),true,(93067/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[79, 37, 115, 9, 80, 77],⟨areaIndex (0,5,7),false,(67447/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[80, 38, 116, 10, 2, 73],⟨areaIndex (2,5,7),false,(113487/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[81, 39, 117, 11, 27, 6, 92],⟨areaIndex (3,4,7),true,(174233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[82, 40, 118, 12, 9, 32, 21],⟨areaIndex (3,5,7),true,(587/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[83, 41, 119, 13, 127, 7, 91],⟨areaIndex (3,7,8),true,(124401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[84, 42, 120, 14, 10, 33],⟨areaIndex (5,7,9),true,(161361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[84, 23, 124, 129, 121, 94, 0],⟨areaIndex (7,8,9),true,(20047/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 92, 123, 125, 138, 26, 119],⟨areaIndex (1,2,8),true,(47451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[84, 4, 30, 117, 119, 107, 36],⟨areaIndex (2,7,9),true,(74917/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[84, 95, 113, 115, 121, 106, 30],⟨areaIndex (2,7,8),true,(57469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[55, 7, 107, 18, 2, 33, 116],⟨areaIndex (1,7,8),true,(30951/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[58, 7, 32, 19, 142, 18, 140],⟨areaIndex (0,1,7),true,(46237/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(46237/250000)⟩, ⟨areaIndex (1,7,8),true,(30951/250000)⟩, ⟨areaIndex (2,7,8),true,(57469/500000)⟩,
   ⟨areaIndex (2,7,9),true,(74917/500000)⟩, ⟨areaIndex (1,2,8),true,(47451/500000)⟩, ⟨areaIndex (7,8,9),true,(20047/200000)⟩,
   ⟨areaIndex (5,7,9),true,(161361/1000000)⟩, ⟨areaIndex (3,7,8),true,(124401/1000000)⟩, ⟨areaIndex (3,5,7),true,(587/2500)⟩,
   ⟨areaIndex (3,4,7),true,(174233/1000000)⟩, ⟨areaIndex (2,5,7),false,(113487/200000)⟩, ⟨areaIndex (0,5,7),false,(67447/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 98, 106, 108, 143, 39, 141],⟨areaIndex (0,1,8),true,(122589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 98, 3, 107, 17, 104, 10],⟨areaIndex (3,4,8),true,(73371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 99, 4, 108, 43, 10],⟨areaIndex (3,5,8),true,(78061/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[13, 100, 5, 109, 114, 33, 103],⟨areaIndex (3,8,9),true,(19069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 101, 6, 110, 44, 10],⟨areaIndex (5,8,9),true,(70431/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 102],⟨areaIndex (1,3,5),true,(724251/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 103],⟨areaIndex (2,3,5),true,(724251/1000000)⟩⟩, .regular ⟨.polynomial 26,[104, 12],⟨areaIndex (2,5,9),true,(140017/200000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 135, 30],⟨areaIndex (0,1,9),true,(195677/500000)⟩⟩, .regular ⟨.polynomial 29,[144, 141, 7],⟨areaIndex (0,3,4),true,(166371/500000)⟩⟩,
   .regular ⟨.polynomial 30,[140, 33, 5],⟨areaIndex (0,5,9),true,(326929/1000000)⟩⟩, .regular ⟨.polynomial 31,[132, 12, 18],⟨areaIndex (1,3,8),true,(68241/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(68241/200000)⟩, ⟨areaIndex (0,5,9),true,(326929/1000000)⟩, ⟨areaIndex (0,3,4),true,(166371/500000)⟩,
   ⟨areaIndex (0,1,9),true,(195677/500000)⟩, ⟨areaIndex (2,5,9),true,(140017/200000)⟩, ⟨areaIndex (2,3,5),true,(724251/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(724251/1000000)⟩, ⟨areaIndex (5,8,9),true,(70431/500000)⟩, ⟨areaIndex (3,8,9),true,(19069/200000)⟩,
   ⟨areaIndex (3,5,8),true,(78061/500000)⟩, ⟨areaIndex (3,4,8),true,(73371/500000)⟩, ⟨areaIndex (0,1,8),true,(122589/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[128, 13, 109],⟨areaIndex (1,5,7),true,(77451/250000)⟩⟩, .regular ⟨.polynomial 33,[119, 15, 110],⟨areaIndex (2,5,7),true,(150469/500000)⟩⟩,
   .regular ⟨.polynomial 1,[157, 6, 27, 137, 105],⟨areaIndex (1,2,5),true,(109287/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 117, 126, 118, 72],⟨areaIndex (3,5,9),true,(21083/200000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 13, 10, 122, 75],⟨areaIndex (1,5,8),true,(93073/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 114, 123, 25, 27],⟨areaIndex (3,5,8),true,(2456/15625)⟩⟩,
   .regular ⟨.polynomial 35,[124, 24, 10, 115, 28],⟨areaIndex (5,8,9),true,(141187/1000000)⟩⟩, .regular ⟨.polynomial 9,[12, 146, 3, 40, 130, 150, 103],⟨areaIndex (0,3,7),true,(12029/100000)⟩⟩,
   .regular ⟨.polynomial 36,[145, 150, 13, 19, 5, 155, 108],⟨areaIndex (0,2,8),true,(108667/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 0, 13, 156, 132, 151, 80],⟨areaIndex (0,8,9),true,(93949/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 146, 14, 143, 133, 9, 81],⟨areaIndex (1,7,9),true,(57179/500000)⟩⟩, .regular ⟨.polynomial 38,[164, 26, 12, 147, 14, 9, 109],⟨areaIndex (0,2,7),true,(41589/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(41589/250000)⟩, ⟨areaIndex (1,7,9),true,(57179/500000)⟩, ⟨areaIndex (0,8,9),true,(93949/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(108667/1000000)⟩, ⟨areaIndex (0,3,7),true,(12029/100000)⟩, ⟨areaIndex (5,8,9),true,(141187/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(2456/15625)⟩, ⟨areaIndex (1,5,8),true,(93073/1000000)⟩, ⟨areaIndex (3,5,9),true,(21083/200000)⟩,
   ⟨areaIndex (1,2,5),true,(109287/1000000)⟩, ⟨areaIndex (2,5,7),true,(150469/500000)⟩, ⟨areaIndex (1,5,7),true,(77451/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[9, 124, 16, 145, 147, 32, 110],⟨areaIndex (2,3,7),true,(1993/20000)⟩⟩, .regular ⟨.polynomial 17,[25, 5, 146],⟨areaIndex (0,1,3),true,(199119/500000)⟩⟩,
   .regular ⟨.polynomial 19,[161, 156, 8],⟨areaIndex (0,3,5),true,(21449/62500)⟩⟩, .regular ⟨.polynomial 40,[157, 5, 8],⟨areaIndex (0,5,9),true,(41017/125000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 29, 125],⟨areaIndex (1,5,7),true,(309877/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 138, 38],⟨areaIndex (2,3,4),true,(366883/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 32, 37],⟨areaIndex (2,3,8),true,(338989/1000000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [162, 41] ⟨areaIndex (0,2,5),true,(24849/200000)⟩,
   .regular ⟨.polynomial 23,[25],⟨areaIndex (3,4,5),false,(275749/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(633117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[125, 37, 161, 10, 126, 123],⟨areaIndex (0,5,7),false,(673981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[126, 38, 162, 11, 3, 119],⟨areaIndex (2,5,7),false,(564967/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(564967/1000000)⟩, ⟨areaIndex (0,5,7),false,(673981/1000000)⟩, ⟨areaIndex (2,4,5),false,(633117/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(275749/1000000)⟩, ⟨areaIndex (0,2,5),true,(24849/200000)⟩, ⟨areaIndex (2,3,8),true,(338989/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(366883/1000000)⟩, ⟨areaIndex (1,5,7),true,(309877/1000000)⟩, ⟨areaIndex (0,5,9),true,(41017/125000)⟩,
   ⟨areaIndex (0,3,5),true,(21449/62500)⟩, ⟨areaIndex (0,1,3),true,(199119/500000)⟩, ⟨areaIndex (2,3,7),true,(1993/20000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[127, 39, 163, 12, 26, 6, 138],⟨areaIndex (3,4,7),true,(181461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[128, 40, 164, 13, 10, 30, 21],⟨areaIndex (3,5,7),true,(59919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[129, 41, 165, 14, 173, 7, 34],⟨areaIndex (3,7,8),true,(63263/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[130, 42, 166, 15, 11, 31],⟨areaIndex (5,7,9),true,(164659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[130, 22, 170, 175, 167, 140, 0],⟨areaIndex (7,8,9),true,(12573/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 138, 169, 171, 184, 26, 165],⟨areaIndex (1,2,8),true,(95247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[130, 4, 13, 163, 165, 153, 34],⟨areaIndex (2,7,9),true,(7501/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[130, 141, 26, 161, 167, 152, 29],⟨areaIndex (2,7,8),true,(115163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[101, 7, 153, 19, 2, 32, 162],⟨areaIndex (1,7,8),true,(6279/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[104, 7, 31, 20, 188, 19, 186],⟨areaIndex (0,1,7),true,(48569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[105, 8, 32, 21, 103, 13],⟨areaIndex (3,4,7),false,(216429/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[106, 29, 153, 16, 32, 41],⟨areaIndex (1,5,8),true,(93201/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(93201/1000000)⟩, ⟨areaIndex (3,4,7),false,(216429/500000)⟩, ⟨areaIndex (0,1,7),true,(48569/250000)⟩,
   ⟨areaIndex (1,7,8),true,(6279/50000)⟩, ⟨areaIndex (2,7,8),true,(115163/1000000)⟩, ⟨areaIndex (2,7,9),true,(7501/50000)⟩,
   ⟨areaIndex (1,2,8),true,(95247/1000000)⟩, ⟨areaIndex (7,8,9),true,(12573/125000)⟩, ⟨areaIndex (5,7,9),true,(164659/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(63263/500000)⟩, ⟨areaIndex (3,5,7),true,(59919/250000)⟩, ⟨areaIndex (3,4,7),true,(181461/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 145, 4, 154, 18, 151, 11],⟨areaIndex (3,4,8),true,(30529/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 146, 5, 155, 42, 11],⟨areaIndex (3,5,8),true,(158673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[14, 147, 6, 156, 161, 34, 150],⟨areaIndex (3,8,9),true,(9553/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 148, 7, 157, 43, 11],⟨areaIndex (5,8,9),true,(71173/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 149],⟨areaIndex (1,3,5),true,(90797/125000)⟩⟩, .regular ⟨.polynomial 25,[14, 150],⟨areaIndex (2,3,5),true,(90797/125000)⟩⟩,
   .regular ⟨.polynomial 26,[151, 13],⟨areaIndex (2,5,9),true,(350217/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 182, 32],⟨areaIndex (0,1,9),true,(200817/500000)⟩⟩,
   .regular ⟨.polynomial 29,[191, 188, 7],⟨areaIndex (0,3,4),true,(67729/200000)⟩⟩, .regular ⟨.polynomial 30,[187, 35, 5],⟨areaIndex (0,5,9),true,(65859/200000)⟩⟩,
   .regular ⟨.polynomial 31,[179, 13, 19],⟨areaIndex (1,3,8),true,(172553/500000)⟩⟩, .regular ⟨.polynomial 32,[11, 14, 156],⟨areaIndex (1,5,7),true,(311781/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(311781/1000000)⟩, ⟨areaIndex (1,3,8),true,(172553/500000)⟩, ⟨areaIndex (0,5,9),true,(65859/200000)⟩,
   ⟨areaIndex (0,3,4),true,(67729/200000)⟩, ⟨areaIndex (0,1,9),true,(200817/500000)⟩, ⟨areaIndex (2,5,9),true,(350217/500000)⟩,
   ⟨areaIndex (2,3,5),true,(90797/125000)⟩, ⟨areaIndex (1,3,5),true,(90797/125000)⟩, ⟨areaIndex (5,8,9),true,(71173/500000)⟩,
   ⟨areaIndex (3,8,9),true,(9553/100000)⟩, ⟨areaIndex (3,5,8),true,(158673/1000000)⟩, ⟨areaIndex (3,4,8),true,(30529/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[166, 16, 157],⟨areaIndex (2,5,7),true,(301163/1000000)⟩⟩, .regular ⟨.polynomial 1,[204, 6, 29, 184, 152],⟨areaIndex (1,2,5),true,(110511/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 162, 42, 164, 15],⟨areaIndex (0,3,9),true,(49301/500000)⟩⟩, .regular ⟨.polynomial 34,[9, 165, 174, 166, 120],⟨areaIndex (3,5,9),true,(105689/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[152, 30, 2, 167, 10],⟨areaIndex (1,4,5),false,(848883/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 15, 12, 171, 124],⟨areaIndex (1,5,8),true,(23453/250000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 163, 172, 28, 30],⟨areaIndex (3,5,8),true,(159023/1000000)⟩⟩, .regular ⟨.polynomial 35,[173, 27, 12, 164, 31],⟨areaIndex (5,8,9),true,(35601/250000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 195, 4, 44, 179, 199, 152],⟨areaIndex (0,3,7),true,(4881/40000)⟩⟩, .regular ⟨.polynomial 12,[5, 193, 14, 190, 180, 9, 128],⟨areaIndex (1,7,9),true,(917/8000)⟩⟩,
   .regular ⟨.polynomial 47,[205, 15, 19, 38, 7, 176, 129],⟨areaIndex (0,8,9),true,(19003/200000)⟩⟩, .regular ⟨.polynomial 38,[212, 28, 13, 195, 15, 10, 157],⟨areaIndex (0,2,7),true,(169867/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(169867/1000000)⟩, ⟨areaIndex (0,8,9),true,(19003/200000)⟩, ⟨areaIndex (1,7,9),true,(917/8000)⟩,
   ⟨areaIndex (0,3,7),true,(4881/40000)⟩, ⟨areaIndex (5,8,9),true,(35601/250000)⟩, ⟨areaIndex (3,5,8),true,(159023/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(23453/250000)⟩, ⟨areaIndex (1,4,5),false,(848883/1000000)⟩, ⟨areaIndex (3,5,9),true,(105689/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(49301/500000)⟩, ⟨areaIndex (1,2,5),true,(110511/1000000)⟩, ⟨areaIndex (2,5,7),true,(301163/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 39,[10, 172, 17, 193, 195, 34, 158],⟨areaIndex (2,3,7),true,(50133/500000)⟩⟩, .regular ⟨.polynomial 48,[198, 171, 19, 191, 11, 24, 161],⟨areaIndex (2,4,8),true,(23499/250000)⟩⟩,
   .regular ⟨.polynomial 17,[28, 5, 195],⟨areaIndex (0,1,3),true,(409301/1000000)⟩⟩, .regular ⟨.polynomial 19,[210, 205, 8],⟨areaIndex (0,3,5),true,(345023/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[206, 5, 8],⟨areaIndex (0,5,9),true,(330419/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 32, 174],⟨areaIndex (1,5,7),true,(39049/125000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 187, 41],⟨areaIndex (2,3,4),true,(374727/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 35, 40],⟨areaIndex (2,3,8),true,(68391/200000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 186, 178],⟨areaIndex (2,4,5),true,(69999/250000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [212, 45] ⟨areaIndex (0,2,5),true,(62459/500000)⟩,
   .regular ⟨.polynomial 23,[28],⟨areaIndex (3,4,5),false,(34203/125000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(625273/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(625273/1000000)⟩, ⟨areaIndex (3,4,5),false,(34203/125000)⟩, ⟨areaIndex (0,2,5),true,(62459/500000)⟩,
   ⟨areaIndex (2,4,5),true,(69999/250000)⟩, ⟨areaIndex (2,3,8),true,(68391/200000)⟩, ⟨areaIndex (2,3,4),true,(374727/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(39049/125000)⟩, ⟨areaIndex (0,5,9),true,(330419/1000000)⟩, ⟨areaIndex (0,3,5),true,(345023/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(409301/1000000)⟩, ⟨areaIndex (2,4,8),true,(23499/250000)⟩, ⟨areaIndex (2,3,7),true,(50133/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(180001/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[176, 42, 212, 13, 177, 174],⟨areaIndex (0,5,7),false,(134749/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[177, 43, 213, 14, 4, 170],⟨areaIndex (2,5,7),false,(112909/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[178, 44, 214, 15, 30, 8, 189],⟨areaIndex (3,4,7),true,(183853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[179, 45, 215, 16, 12, 34, 24],⟨areaIndex (3,5,7),true,(1203/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[180, 46, 216, 17, 224, 9, 38],⟨areaIndex (3,7,8),true,(6349/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[181, 47, 217, 18, 13, 35],⟨areaIndex (5,7,9),true,(165287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[181, 24, 221, 226, 218, 191, 0],⟨areaIndex (7,8,9),true,(2013/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 189, 220, 222, 235, 30, 216],⟨areaIndex (1,2,8),true,(95417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[181, 4, 15, 214, 216, 204, 38],⟨areaIndex (2,7,9),true,(37513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[29, 192, 28, 212, 218, 203, 33],⟨areaIndex (2,7,8),true,(23161/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 7, 204, 22, 2, 36, 213],⟨areaIndex (1,7,8),true,(6309/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(6309/50000)⟩, ⟨areaIndex (2,7,8),true,(23161/200000)⟩, ⟨areaIndex (2,7,9),true,(37513/250000)⟩,
   ⟨areaIndex (1,2,8),true,(95417/1000000)⟩, ⟨areaIndex (7,8,9),true,(2013/20000)⟩, ⟨areaIndex (5,7,9),true,(165287/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(6349/50000)⟩, ⟨areaIndex (3,5,7),true,(1203/5000)⟩, ⟨areaIndex (3,4,7),true,(183853/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(112909/200000)⟩, ⟨areaIndex (0,5,7),false,(134749/200000)⟩, ⟨areaIndex (2,3,4),false,(180001/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[155, 7, 35, 23, 239, 21, 237],⟨areaIndex (0,1,7),true,(7921/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[156, 8, 36, 24, 12, 14],⟨areaIndex (3,4,7),false,(215793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[157, 31, 204, 18, 36, 45],⟨areaIndex (1,5,8),true,(18771/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 196, 4, 205, 20, 202, 11],⟨areaIndex (3,4,8),true,(19297/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 197, 5, 206, 46, 11],⟨areaIndex (3,5,8),true,(79647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[14, 198, 6, 207, 212, 37, 201],⟨areaIndex (3,8,9),true,(47801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 199, 7, 208, 47, 11],⟨areaIndex (5,8,9),true,(71307/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 200],⟨areaIndex (1,3,5),true,(72683/100000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 201],⟨areaIndex (2,3,5),true,(72683/100000)⟩⟩, .regular ⟨.polynomial 26,[202, 13],⟨areaIndex (2,5,9),true,(1401/2000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 233, 36],⟨areaIndex (0,1,9),true,(8113/20000)⟩⟩, .regular ⟨.polynomial 29,[242, 239, 7],⟨areaIndex (0,3,4),true,(42547/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(42547/125000)⟩, ⟨areaIndex (0,1,9),true,(8113/20000)⟩, ⟨areaIndex (2,5,9),true,(1401/2000)⟩,
   ⟨areaIndex (2,3,5),true,(72683/100000)⟩, ⟨areaIndex (1,3,5),true,(72683/100000)⟩, ⟨areaIndex (5,8,9),true,(71307/500000)⟩,
   ⟨areaIndex (3,8,9),true,(47801/500000)⟩, ⟨areaIndex (3,5,8),true,(79647/500000)⟩, ⟨areaIndex (3,4,8),true,(19297/125000)⟩,
   ⟨areaIndex (1,5,8),true,(18771/200000)⟩, ⟨areaIndex (3,4,7),false,(215793/500000)⟩, ⟨areaIndex (0,1,7),true,(7921/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[238, 37, 5],⟨areaIndex (0,5,9),true,(330629/1000000)⟩⟩, .regular ⟨.polynomial 31,[230, 13, 19],⟨areaIndex (1,3,8),true,(4327/12500)⟩⟩,
   .regular ⟨.polynomial 32,[11, 14, 207],⟨areaIndex (1,5,7),true,(62607/200000)⟩⟩, .regular ⟨.polynomial 33,[217, 16, 208],⟨areaIndex (2,5,7),true,(60361/200000)⟩⟩,
   .regular ⟨.polynomial 1,[255, 6, 30, 235, 203],⟨areaIndex (1,2,5),true,(11061/100000)⟩⟩, .regular ⟨.polynomial 45,[5, 213, 44, 215, 15],⟨areaIndex (0,3,9),true,(2491/25000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 216, 225, 217, 29],⟨areaIndex (3,5,9),true,(52947/500000)⟩⟩, .regular ⟨.polynomial 46,[203, 31, 2, 218, 10],⟨areaIndex (1,4,5),false,(418827/500000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 15, 12, 222, 175],⟨areaIndex (1,5,8),true,(1468/15625)⟩⟩, .regular ⟨.polynomial 5,[12, 214, 223, 28, 30],⟨areaIndex (3,5,8),true,(159369/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[224, 27, 12, 215, 31],⟨areaIndex (5,8,9),true,(4457/31250)⟩⟩, .regular ⟨.polynomial 9,[14, 246, 4, 47, 230, 250, 203],⟨areaIndex (0,3,7),true,(61259/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(61259/500000)⟩, ⟨areaIndex (5,8,9),true,(4457/31250)⟩, ⟨areaIndex (3,5,8),true,(159369/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(1468/15625)⟩, ⟨areaIndex (1,4,5),false,(418827/500000)⟩, ⟨areaIndex (3,5,9),true,(52947/500000)⟩,
   ⟨areaIndex (0,3,9),true,(2491/25000)⟩, ⟨areaIndex (1,2,5),true,(11061/100000)⟩, ⟨areaIndex (2,5,7),true,(60361/200000)⟩,
   ⟨areaIndex (1,5,7),true,(62607/200000)⟩, ⟨areaIndex (1,3,8),true,(4327/12500)⟩, ⟨areaIndex (0,5,9),true,(330629/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 12,[5, 244, 14, 241, 231, 9, 179],⟨areaIndex (1,7,9),true,(114781/1000000)⟩⟩, .regular ⟨.polynomial 47,[256, 15, 19, 39, 7, 227, 180],⟨areaIndex (0,8,9),true,(95209/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[263, 28, 13, 246, 15, 10, 208],⟨areaIndex (0,2,7),true,(85753/500000)⟩⟩, .regular ⟨.polynomial 39,[10, 223, 17, 244, 246, 34, 209],⟨areaIndex (2,3,7),true,(10037/100000)⟩⟩,
   .regular ⟨.polynomial 48,[249, 222, 19, 242, 11, 24, 212],⟨areaIndex (2,4,8),true,(94247/1000000)⟩⟩, .regular ⟨.polynomial 17,[28, 5, 246],⟨areaIndex (0,1,3),true,(413543/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[261, 256, 8],⟨areaIndex (0,3,5),true,(345369/1000000)⟩⟩, .regular ⟨.polynomial 40,[257, 5, 8],⟨areaIndex (0,5,9),true,(330833/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 32, 225],⟨areaIndex (1,5,7),true,(78283/250000)⟩⟩, .regular ⟨.polynomial 20,[5, 238, 41],⟨areaIndex (2,3,4),true,(377223/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 35, 40],⟨areaIndex (2,3,8),true,(68631/200000)⟩⟩, .regular ⟨.polynomial 49,[6, 237, 229],⟨areaIndex (2,4,5),true,(280247/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(280247/1000000)⟩, ⟨areaIndex (2,3,8),true,(68631/200000)⟩, ⟨areaIndex (2,3,4),true,(377223/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(78283/250000)⟩, ⟨areaIndex (0,5,9),true,(330833/1000000)⟩, ⟨areaIndex (0,3,5),true,(345369/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(413543/1000000)⟩, ⟨areaIndex (2,4,8),true,(94247/1000000)⟩, ⟨areaIndex (2,3,7),true,(10037/100000)⟩,
   ⟨areaIndex (0,2,7),true,(85753/500000)⟩, ⟨areaIndex (0,8,9),true,(95209/1000000)⟩, ⟨areaIndex (1,7,9),true,(114781/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [263, 45] ⟨areaIndex (0,2,5),true,(125033/1000000)⟩, .regular ⟨.polynomial 23,[28],⟨areaIndex (3,4,5),false,(27317/100000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(622777/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(719753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[227, 42, 263, 13, 228, 225],⟨areaIndex (0,5,7),false,(134741/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[228, 43, 264, 14, 4, 221],⟨areaIndex (2,5,7),false,(70559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[229, 44, 265, 15, 30, 8, 240],⟨areaIndex (3,4,7),true,(184573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[230, 45, 266, 16, 12, 34, 24],⟨areaIndex (3,5,7),true,(3011/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[231, 46, 267, 17, 275, 9, 38],⟨areaIndex (3,7,8),true,(25433/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[232, 47, 268, 18, 13, 35],⟨areaIndex (5,7,9),true,(165401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[232, 24, 272, 277, 269, 242, 0],⟨areaIndex (7,8,9),true,(50331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 240, 271, 273, 286, 30, 267],⟨areaIndex (1,2,8),true,(9543/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(9543/100000)⟩, ⟨areaIndex (7,8,9),true,(50331/500000)⟩, ⟨areaIndex (5,7,9),true,(165401/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(25433/200000)⟩, ⟨areaIndex (3,5,7),true,(3011/12500)⟩, ⟨areaIndex (3,4,7),true,(184573/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(70559/125000)⟩, ⟨areaIndex (0,5,7),false,(134741/200000)⟩, ⟨areaIndex (2,3,4),false,(719753/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(622777/1000000)⟩, ⟨areaIndex (3,4,5),false,(27317/100000)⟩, ⟨areaIndex (0,2,5),true,(125033/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[7, 241, 272, 274, 30, 29, 244],⟨areaIndex (3,8,9),true,(5981/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[233, 5, 16, 266, 268, 256, 39],⟨areaIndex (2,7,9),true,(150059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[30, 244, 29, 264, 270, 255, 34],⟨areaIndex (2,7,8),true,(58091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 8, 256, 23, 3, 37, 265],⟨areaIndex (1,7,8),true,(63167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[207, 8, 36, 24, 291, 22, 289],⟨areaIndex (0,1,7),true,(9983/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[208, 9, 37, 25, 13, 15],⟨areaIndex (3,4,7),false,(107709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[209, 32, 256, 19, 37, 46],⟨areaIndex (1,5,8),true,(93961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 248, 4, 257, 21, 254, 12],⟨areaIndex (3,4,8),true,(77457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 249, 5, 258, 47, 12],⟨areaIndex (3,5,8),true,(31887/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 250, 6, 259, 47, 11],⟨areaIndex (5,8,9),true,(71331/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 251],⟨areaIndex (1,3,5),true,(145403/200000)⟩⟩, .regular ⟨.polynomial 25,[14, 252],⟨areaIndex (2,3,5),true,(145403/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(145403/200000)⟩, ⟨areaIndex (1,3,5),true,(145403/200000)⟩, ⟨areaIndex (5,8,9),true,(71331/500000)⟩,
   ⟨areaIndex (3,5,8),true,(31887/200000)⟩, ⟨areaIndex (3,4,8),true,(77457/500000)⟩, ⟨areaIndex (1,5,8),true,(93961/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(107709/250000)⟩, ⟨areaIndex (0,1,7),true,(9983/50000)⟩, ⟨areaIndex (1,7,8),true,(63167/500000)⟩,
   ⟨areaIndex (2,7,8),true,(58091/500000)⟩, ⟨areaIndex (2,7,9),true,(150059/1000000)⟩, ⟨areaIndex (3,8,9),true,(5981/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 26,[253, 13],⟨areaIndex (2,5,9),true,(21891/31250)⟩⟩, .regular ⟨.polynomial 28,[8, 284, 36],⟨areaIndex (0,1,9),true,(407441/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[293, 290, 6],⟨areaIndex (0,3,4),true,(170457/500000)⟩⟩, .regular ⟨.polynomial 30,[289, 37, 5],⟨areaIndex (0,5,9),true,(330871/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[281, 12, 19],⟨areaIndex (1,3,8),true,(346499/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 13, 258],⟨areaIndex (1,5,7),true,(62659/200000)⟩⟩,
   .regular ⟨.polynomial 33,[268, 15, 259],⟨areaIndex (2,5,7),true,(151091/500000)⟩⟩, .regular ⟨.polynomial 1,[306, 6, 30, 286, 254],⟨areaIndex (1,2,5),true,(110627/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 264, 44, 266, 14],⟨areaIndex (0,3,9),true,(25009/250000)⟩⟩, .regular ⟨.polynomial 34,[9, 267, 276, 268, 29],⟨areaIndex (3,5,9),true,(52977/500000)⟩⟩,
   .regular ⟨.polynomial 46,[254, 31, 2, 269, 10],⟨areaIndex (1,4,5),false,(20851/25000)⟩⟩, .regular ⟨.polynomial 43,[3, 14, 12, 273, 226],⟨areaIndex (1,5,8),true,(93991/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(93991/1000000)⟩, ⟨areaIndex (1,4,5),false,(20851/25000)⟩, ⟨areaIndex (3,5,9),true,(52977/500000)⟩,
   ⟨areaIndex (0,3,9),true,(25009/250000)⟩, ⟨areaIndex (1,2,5),true,(110627/1000000)⟩, ⟨areaIndex (2,5,7),true,(151091/500000)⟩,
   ⟨areaIndex (1,5,7),true,(62659/200000)⟩, ⟨areaIndex (1,3,8),true,(346499/1000000)⟩, ⟨areaIndex (0,5,9),true,(330871/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(170457/500000)⟩, ⟨areaIndex (0,1,9),true,(407441/1000000)⟩, ⟨areaIndex (2,5,9),true,(21891/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 5,[12, 265, 274, 28, 30],⟨areaIndex (3,5,8),true,(79733/500000)⟩⟩, .regular ⟨.polynomial 35,[275, 27, 12, 266, 31],⟨areaIndex (5,8,9),true,(17833/125000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 297, 4, 47, 281, 301, 254],⟨areaIndex (0,3,7),true,(122739/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 295, 14, 292, 282, 9, 230],⟨areaIndex (1,7,9),true,(22963/200000)⟩⟩,
   .regular ⟨.polynomial 47,[307, 15, 27, 39, 7, 278, 231],⟨areaIndex (0,8,9),true,(23819/250000)⟩⟩, .regular ⟨.polynomial 38,[314, 27, 13, 297, 15, 10, 259],⟨areaIndex (0,2,7),true,(86121/500000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 274, 17, 295, 297, 34, 260],⟨areaIndex (2,3,7),true,(100399/1000000)⟩⟩, .regular ⟨.polynomial 48,[300, 273, 19, 293, 11, 23, 263],⟨areaIndex (2,4,8),true,(94327/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[27, 5, 297],⟨areaIndex (0,1,3),true,(415399/1000000)⟩⟩, .regular ⟨.polynomial 19,[312, 307, 8],⟨areaIndex (0,3,5),true,(172733/500000)⟩⟩,
   .regular ⟨.polynomial 40,[308, 5, 8],⟨areaIndex (0,5,9),true,(16547/50000)⟩⟩, .regular ⟨.polynomial 44,[11, 31, 276],⟨areaIndex (1,5,7),true,(12533/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(12533/40000)⟩, ⟨areaIndex (0,5,9),true,(16547/50000)⟩, ⟨areaIndex (0,3,5),true,(172733/500000)⟩,
   ⟨areaIndex (0,1,3),true,(415399/1000000)⟩, ⟨areaIndex (2,4,8),true,(94327/1000000)⟩, ⟨areaIndex (2,3,7),true,(100399/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(86121/500000)⟩, ⟨areaIndex (0,8,9),true,(23819/250000)⟩, ⟨areaIndex (1,7,9),true,(22963/200000)⟩,
   ⟨areaIndex (0,3,7),true,(122739/1000000)⟩, ⟨areaIndex (5,8,9),true,(17833/125000)⟩, ⟨areaIndex (3,5,8),true,(79733/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[5, 289, 41],⟨areaIndex (2,3,4),true,(94493/250000)⟩⟩, .regular ⟨.polynomial 41,[6, 34, 40],⟨areaIndex (2,3,8),true,(171873/500000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 288, 280],⟨areaIndex (2,4,5),true,(280327/1000000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [314, 45] ⟨areaIndex (0,2,5),true,(125053/1000000)⟩,
   .regular ⟨.polynomial 23,[28],⟨areaIndex (3,4,5),false,(54597/200000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(155507/250000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(719673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[278, 41, 314, 13, 279, 276],⟨areaIndex (0,5,7),false,(21053/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[279, 42, 315, 14, 4, 272],⟨areaIndex (2,5,7),false,(564457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[280, 43, 316, 15, 30, 8, 291],⟨areaIndex (3,4,7),true,(23099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[281, 44, 317, 16, 12, 34, 24],⟨areaIndex (3,5,7),true,(240967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[282, 45, 318, 17, 326, 9, 46],⟨areaIndex (3,7,8),true,(12727/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(12727/100000)⟩, ⟨areaIndex (3,5,7),true,(240967/1000000)⟩, ⟨areaIndex (3,4,7),true,(23099/125000)⟩,
   ⟨areaIndex (2,5,7),false,(564457/1000000)⟩, ⟨areaIndex (0,5,7),false,(21053/31250)⟩, ⟨areaIndex (2,3,4),false,(719673/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(155507/250000)⟩, ⟨areaIndex (3,4,5),false,(54597/200000)⟩, ⟨areaIndex (0,2,5),true,(125053/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(280327/1000000)⟩, ⟨areaIndex (2,3,8),true,(171873/500000)⟩, ⟨areaIndex (2,3,4),true,(94493/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[283, 46, 319, 18, 13, 35],⟨areaIndex (5,7,9),true,(165429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[283, 24, 323, 328, 320, 293, 0],⟨areaIndex (7,8,9),true,(20133/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[6, 291, 322, 324, 337, 30, 318],⟨areaIndex (1,2,8),true,(95433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[7, 292, 323, 325, 30, 29, 295],⟨areaIndex (3,8,9),true,(95759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[284, 5, 16, 317, 319, 307, 39],⟨areaIndex (2,7,9),true,(7503/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[30, 295, 29, 315, 321, 306, 34],⟨areaIndex (2,7,8),true,(29081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 8, 307, 23, 3, 37, 316],⟨areaIndex (1,7,8),true,(126383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[258, 8, 36, 24, 342, 22, 340],⟨areaIndex (0,1,7),true,(50103/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[259, 9, 37, 25, 13, 15],⟨areaIndex (3,4,7),false,(430457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[260, 32, 307, 19, 37, 46],⟨areaIndex (1,5,8),true,(18799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 299, 4, 308, 21, 305, 12],⟨areaIndex (3,4,8),true,(6203/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 300, 5, 309, 47, 12],⟨areaIndex (3,5,8),true,(39871/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(39871/250000)⟩, ⟨areaIndex (3,4,8),true,(6203/40000)⟩, ⟨areaIndex (1,5,8),true,(18799/200000)⟩,
   ⟨areaIndex (3,4,7),false,(430457/1000000)⟩, ⟨areaIndex (0,1,7),true,(50103/250000)⟩, ⟨areaIndex (1,7,8),true,(126383/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(29081/250000)⟩, ⟨areaIndex (2,7,9),true,(7503/50000)⟩, ⟨areaIndex (3,8,9),true,(95759/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(95433/1000000)⟩, ⟨areaIndex (7,8,9),true,(20133/200000)⟩, ⟨areaIndex (5,7,9),true,(165429/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 301, 6, 310, 47, 11],⟨areaIndex (5,8,9),true,(8917/62500)⟩⟩, .regular ⟨.polynomial 42,[13, 302],⟨areaIndex (1,3,5),true,(9089/12500)⟩⟩,
   .regular ⟨.polynomial 25,[14, 303],⟨areaIndex (2,3,5),true,(9089/12500)⟩⟩, .regular ⟨.polynomial 26,[304, 13],⟨areaIndex (2,5,9),true,(140103/200000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 335, 36],⟨areaIndex (0,1,9),true,(408227/1000000)⟩⟩, .regular ⟨.polynomial 29,[344, 341, 6],⟨areaIndex (0,3,4),true,(13643/40000)⟩⟩,
   .regular ⟨.polynomial 30,[340, 37, 5],⟨areaIndex (0,5,9),true,(82737/250000)⟩⟩, .regular ⟨.polynomial 31,[332, 12, 19],⟨areaIndex (1,3,8),true,(346653/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 13, 309],⟨areaIndex (1,5,7),true,(156689/500000)⟩⟩, .regular ⟨.polynomial 33,[319, 15, 310],⟨areaIndex (2,5,7),true,(75581/250000)⟩⟩,
   .regular ⟨.polynomial 1,[357, 6, 30, 337, 305],⟨areaIndex (1,2,5),true,(11063/100000)⟩⟩, .regular ⟨.polynomial 45,[5, 315, 44, 317, 14],⟨areaIndex (0,3,9),true,(50103/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(50103/500000)⟩, ⟨areaIndex (1,2,5),true,(11063/100000)⟩, ⟨areaIndex (2,5,7),true,(75581/250000)⟩,
   ⟨areaIndex (1,5,7),true,(156689/500000)⟩, ⟨areaIndex (1,3,8),true,(346653/1000000)⟩, ⟨areaIndex (0,5,9),true,(82737/250000)⟩,
   ⟨areaIndex (0,3,4),true,(13643/40000)⟩, ⟨areaIndex (0,1,9),true,(408227/1000000)⟩, ⟨areaIndex (2,5,9),true,(140103/200000)⟩,
   ⟨areaIndex (2,3,5),true,(9089/12500)⟩, ⟨areaIndex (1,3,5),true,(9089/12500)⟩, ⟨areaIndex (5,8,9),true,(8917/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 34,[9, 318, 327, 319, 29],⟨areaIndex (3,5,9),true,(5299/50000)⟩⟩, .regular ⟨.polynomial 46,[305, 31, 2, 320, 10],⟨areaIndex (1,4,5),false,(832899/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 14, 12, 324, 277],⟨areaIndex (1,5,8),true,(11751/125000)⟩⟩, .regular ⟨.polynomial 5,[12, 316, 325, 28, 30],⟨areaIndex (3,5,8),true,(79751/500000)⟩⟩,
   .regular ⟨.polynomial 35,[326, 27, 12, 317, 31],⟨areaIndex (5,8,9),true,(142673/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 348, 4, 47, 332, 352, 305],⟨areaIndex (0,3,7),true,(3071/25000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 346, 14, 343, 333, 9, 281],⟨areaIndex (1,7,9),true,(114827/1000000)⟩⟩, .regular ⟨.polynomial 47,[358, 15, 27, 39, 7, 329, 282],⟨areaIndex (0,8,9),true,(19061/200000)⟩⟩,
   .regular ⟨.polynomial 38,[365, 27, 13, 348, 15, 10, 310],⟨areaIndex (0,2,7),true,(172553/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 325, 17, 346, 348, 34, 311],⟨areaIndex (2,3,7),true,(12551/125000)⟩⟩,
   .regular ⟨.polynomial 48,[351, 324, 19, 344, 11, 23, 314],⟨areaIndex (2,4,8),true,(18871/200000)⟩⟩, .regular ⟨.polynomial 17,[27, 5, 348],⟨areaIndex (0,1,3),true,(104063/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(104063/250000)⟩, ⟨areaIndex (2,4,8),true,(18871/200000)⟩, ⟨areaIndex (2,3,7),true,(12551/125000)⟩,
   ⟨areaIndex (0,2,7),true,(172553/1000000)⟩, ⟨areaIndex (0,8,9),true,(19061/200000)⟩, ⟨areaIndex (1,7,9),true,(114827/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(3071/25000)⟩, ⟨areaIndex (5,8,9),true,(142673/1000000)⟩, ⟨areaIndex (3,5,8),true,(79751/500000)⟩,
   ⟨areaIndex (1,5,8),true,(11751/125000)⟩, ⟨areaIndex (1,4,5),false,(832899/1000000)⟩, ⟨areaIndex (3,5,9),true,(5299/50000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 19,[363, 358, 8],⟨areaIndex (0,3,5),true,(172751/500000)⟩⟩, .regular ⟨.polynomial 40,[359, 5, 8],⟨areaIndex (0,5,9),true,(165489/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 339, 40],⟨areaIndex (2,3,4),true,(1891/5000)⟩⟩, .regular ⟨.polynomial 41,[5, 33, 39],⟨areaIndex (2,3,8),true,(172001/500000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 338, 330],⟨areaIndex (2,4,5),true,(56071/200000)⟩⟩, .support 22 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [364, 44] ⟨areaIndex (0,2,5),true,(125057/1000000)⟩,
   .regular ⟨.polynomial 23,[27],⟨areaIndex (3,4,5),false,(3411/12500)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(3109/5000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(143929/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,0,5, false⟩,[328, 40, 364, 12, 329, 326],⟨areaIndex (0,5,7),false,(134739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[329, 41, 365, 13, 4, 322],⟨areaIndex (2,5,7),false,(112891/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[330, 42, 366, 14, 29, 8, 341],⟨areaIndex (3,4,7),true,(92429/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(92429/500000)⟩, ⟨areaIndex (2,5,7),false,(112891/200000)⟩, ⟨areaIndex (0,5,7),false,(134739/200000)⟩,
   ⟨areaIndex (2,3,4),false,(143929/200000)⟩, ⟨areaIndex (2,4,5),false,(3109/5000)⟩, ⟨areaIndex (3,4,5),false,(3411/12500)⟩,
   ⟨areaIndex (0,2,5),true,(125057/1000000)⟩, ⟨areaIndex (2,4,5),true,(56071/200000)⟩, ⟨areaIndex (2,3,8),true,(172001/500000)⟩,
   ⟨areaIndex (2,3,4),true,(1891/5000)⟩, ⟨areaIndex (0,5,9),true,(165489/500000)⟩, ⟨areaIndex (0,3,5),true,(172751/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[331, 43, 367, 15, 11, 33, 23],⟨areaIndex (3,5,7),true,(120503/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[332, 44, 368, 16, 376, 9, 45],⟨areaIndex (3,7,8),true,(127321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[333, 45, 369, 17, 12, 34],⟨areaIndex (5,7,9),true,(82719/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[333, 23, 373, 378, 370, 343, 0],⟨areaIndex (7,8,9),true,(50333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[6, 341, 372, 374, 28, 27, 344],⟨areaIndex (3,8,9),true,(47893/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[27, 343, 26, 363, 369, 354, 31],⟨areaIndex (2,7,8),true,(29093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 6, 355, 20, 51, 34, 364],⟨areaIndex (1,7,8),true,(31601/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[306, 6, 33, 21, 390, 19, 388],⟨areaIndex (0,1,7),true,(200747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[307, 7, 34, 22, 11, 13],⟨areaIndex (3,4,7),false,(430313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[308, 29, 355, 17, 34, 43],⟨areaIndex (1,5,8),true,(9401/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 347, 4, 356, 19, 353, 10],⟨areaIndex (3,4,8),true,(38781/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 348, 5, 357, 44, 10],⟨areaIndex (3,5,8),true,(159509/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(159509/1000000)⟩, ⟨areaIndex (3,4,8),true,(38781/250000)⟩, ⟨areaIndex (1,5,8),true,(9401/100000)⟩,
   ⟨areaIndex (3,4,7),false,(430313/1000000)⟩, ⟨areaIndex (0,1,7),true,(200747/1000000)⟩, ⟨areaIndex (1,7,8),true,(31601/250000)⟩,
   ⟨areaIndex (2,7,8),true,(29093/250000)⟩, ⟨areaIndex (3,8,9),true,(47893/500000)⟩, ⟨areaIndex (7,8,9),true,(50333/500000)⟩,
   ⟨areaIndex (5,7,9),true,(82719/500000)⟩, ⟨areaIndex (3,7,8),true,(127321/1000000)⟩, ⟨areaIndex (3,5,7),true,(120503/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[13, 349, 6, 358, 44, 9],⟨areaIndex (5,8,9),true,(5707/40000)⟩⟩, .regular ⟨.polynomial 42,[11, 350],⟨areaIndex (1,3,5),true,(727171/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 351],⟨areaIndex (2,3,5),true,(727171/1000000)⟩⟩, .regular ⟨.polynomial 26,[352, 11],⟨areaIndex (2,5,9),true,(175129/250000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 383, 33],⟨areaIndex (0,1,9),true,(204287/500000)⟩⟩, .regular ⟨.polynomial 29,[392, 389, 6],⟨areaIndex (0,3,4),true,(85281/250000)⟩⟩,
   .regular ⟨.polynomial 30,[388, 34, 5],⟨areaIndex (0,5,9),true,(16549/50000)⟩⟩, .regular ⟨.polynomial 31,[380, 12, 17],⟨areaIndex (1,3,8),true,(13869/40000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 13, 357],⟨areaIndex (1,5,7),true,(156707/500000)⟩⟩, .regular ⟨.polynomial 33,[367, 15, 358],⟨areaIndex (2,5,7),true,(75593/250000)⟩⟩,
   .regular ⟨.polynomial 1,[405, 6, 28, 385, 353],⟨areaIndex (1,2,5),true,(110631/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 363, 41, 365, 14],⟨areaIndex (0,3,9),true,(6267/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(6267/62500)⟩, ⟨areaIndex (1,2,5),true,(110631/1000000)⟩, ⟨areaIndex (2,5,7),true,(75593/250000)⟩,
   ⟨areaIndex (1,5,7),true,(156707/500000)⟩, ⟨areaIndex (1,3,8),true,(13869/40000)⟩, ⟨areaIndex (0,5,9),true,(16549/50000)⟩,
   ⟨areaIndex (0,3,4),true,(85281/250000)⟩, ⟨areaIndex (0,1,9),true,(204287/500000)⟩, ⟨areaIndex (2,5,9),true,(175129/250000)⟩,
   ⟨areaIndex (2,3,5),true,(727171/1000000)⟩, ⟨areaIndex (1,3,5),true,(727171/1000000)⟩, ⟨areaIndex (5,8,9),true,(5707/40000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 34,[9, 366, 375, 367, 27],⟨areaIndex (3,5,9),true,(105991/1000000)⟩⟩, .regular ⟨.polynomial 46,[353, 29, 2, 368, 10],⟨areaIndex (1,4,5),false,(83253/100000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 14, 12, 372, 325],⟨areaIndex (1,5,8),true,(94017/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 364, 373, 26, 28],⟨areaIndex (3,5,8),true,(159517/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 395, 3, 43, 379, 399, 352],⟨areaIndex (0,3,7),true,(122883/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 393, 13, 390, 380, 8, 328],⟨areaIndex (1,7,9),true,(7177/62500)⟩⟩,
   .regular ⟨.polynomial 47,[405, 14, 25, 36, 6, 376, 329],⟨areaIndex (0,8,9),true,(23829/250000)⟩⟩, .regular ⟨.polynomial 38,[412, 74, 12, 395, 14, 9, 357],⟨areaIndex (0,2,7),true,(43171/250000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 372, 16, 393, 395, 31, 358],⟨areaIndex (2,3,7),true,(25103/250000)⟩⟩, .regular ⟨.polynomial 48,[398, 371, 18, 391, 10, 22, 361],⟨areaIndex (2,4,8),true,(47183/500000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 5, 395],⟨areaIndex (0,1,3),true,(41663/100000)⟩⟩, .regular ⟨.polynomial 19,[410, 405, 7],⟨areaIndex (0,3,5),true,(345517/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(345517/1000000)⟩, ⟨areaIndex (0,1,3),true,(41663/100000)⟩, ⟨areaIndex (2,4,8),true,(47183/500000)⟩,
   ⟨areaIndex (2,3,7),true,(25103/250000)⟩, ⟨areaIndex (0,2,7),true,(43171/250000)⟩, ⟨areaIndex (0,8,9),true,(23829/250000)⟩,
   ⟨areaIndex (1,7,9),true,(7177/62500)⟩, ⟨areaIndex (0,3,7),true,(122883/1000000)⟩, ⟨areaIndex (3,5,8),true,(159517/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(94017/1000000)⟩, ⟨areaIndex (1,4,5),false,(83253/100000)⟩, ⟨areaIndex (3,5,9),true,(105991/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 40,[406, 5, 23],⟨areaIndex (0,5,9),true,(330991/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 386, 37],⟨areaIndex (2,3,4),true,(37827/100000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 32, 36],⟨areaIndex (2,3,8),true,(68821/200000)⟩⟩, .regular ⟨.polynomial 49,[5, 385, 377],⟨areaIndex (2,4,5),true,(140183/500000)⟩⟩,
   .regular ⟨.polynomial 23,[25],⟨areaIndex (3,4,5),false,(272829/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(62173/100000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,4),false,(359817/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[374, 86, 410, 11, 25, 5, 385],⟨areaIndex (3,4,7),true,(92439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[375, 87, 411, 12, 8, 29, 19],⟨areaIndex (3,5,7),true,(3766/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[376, 88, 412, 13, 420, 6, 40],⟨areaIndex (3,7,8),true,(63671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[377, 89, 413, 14, 9, 30],⟨areaIndex (5,7,9),true,(165441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[377, 19, 417, 422, 414, 387, 0],⟨areaIndex (7,8,9),true,(100667/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(100667/1000000)⟩, ⟨areaIndex (5,7,9),true,(165441/1000000)⟩, ⟨areaIndex (3,7,8),true,(63671/500000)⟩,
   ⟨areaIndex (3,5,7),true,(3766/15625)⟩, ⟨areaIndex (3,4,7),true,(92439/500000)⟩, ⟨areaIndex (2,3,4),false,(359817/500000)⟩,
   ⟨areaIndex (2,4,5),false,(62173/100000)⟩, ⟨areaIndex (3,4,5),false,(272829/1000000)⟩, ⟨areaIndex (2,4,5),true,(140183/500000)⟩,
   ⟨areaIndex (2,3,8),true,(68821/200000)⟩, ⟨areaIndex (2,3,4),true,(37827/100000)⟩, ⟨areaIndex (0,5,9),true,(330991/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[50, 385, 416, 418, 24, 23, 388],⟨areaIndex (3,8,9),true,(95797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[23, 387, 22, 407, 413, 398, 27],⟨areaIndex (2,7,8),true,(29097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 6, 399, 17, 95, 30, 408],⟨areaIndex (1,7,8),true,(63207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[350, 6, 29, 18, 434, 16, 432],⟨areaIndex (0,1,7),true,(20089/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[351, 7, 30, 19, 9, 11],⟨areaIndex (3,4,7),false,(430261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[352, 25, 399, 14, 30, 39],⟨areaIndex (1,5,8),true,(47009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[55, 391, 4, 400, 16, 397, 10],⟨areaIndex (3,4,8),true,(155139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[56, 392, 5, 401, 40, 10],⟨areaIndex (3,5,8),true,(997/6250)⟩⟩,
   .regular ⟨.polynomial 42,[10, 393],⟨areaIndex (1,3,5),true,(90899/125000)⟩⟩, .regular ⟨.polynomial 50,[394, 9],⟨areaIndex (1,5,9),true,(700517/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 395],⟨areaIndex (2,3,5),true,(90899/125000)⟩⟩, .regular ⟨.polynomial 26,[396, 11],⟨areaIndex (2,5,9),true,(700517/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(700517/1000000)⟩, ⟨areaIndex (2,3,5),true,(90899/125000)⟩, ⟨areaIndex (1,5,9),true,(700517/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(90899/125000)⟩, ⟨areaIndex (3,5,8),true,(997/6250)⟩, ⟨areaIndex (3,4,8),true,(155139/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(47009/500000)⟩, ⟨areaIndex (3,4,7),false,(430261/1000000)⟩, ⟨areaIndex (0,1,7),true,(20089/100000)⟩,
   ⟨areaIndex (1,7,8),true,(63207/500000)⟩, ⟨areaIndex (2,7,8),true,(29097/250000)⟩, ⟨areaIndex (3,8,9),true,(95797/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 28,[8, 427, 30],⟨areaIndex (0,1,9),true,(204361/500000)⟩⟩, .regular ⟨.polynomial 29,[436, 433, 6],⟨areaIndex (0,3,4),true,(341139/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[423, 11, 16],⟨areaIndex (1,3,8),true,(86689/250000)⟩⟩, .regular ⟨.polynomial 32,[9, 12, 400],⟨areaIndex (1,5,7),true,(39179/125000)⟩⟩,
   .regular ⟨.polynomial 33,[410, 14, 401],⟨areaIndex (2,5,7),true,(75597/250000)⟩⟩, .regular ⟨.polynomial 45,[3, 405, 36, 407, 12],⟨areaIndex (0,3,9),true,(100297/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 408, 417, 409, 23],⟨areaIndex (3,5,9),true,(21199/200000)⟩⟩, .regular ⟨.polynomial 46,[395, 25, 44, 410, 8],⟨areaIndex (1,4,5),false,(832411/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[45, 12, 11, 414, 367],⟨areaIndex (1,5,8),true,(4701/50000)⟩⟩, .regular ⟨.polynomial 5,[10, 406, 415, 24, 70],⟨areaIndex (3,5,8),true,(159523/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[11, 437, 3, 38, 421, 441, 394],⟨areaIndex (0,3,7),true,(122901/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 435, 11, 432, 422, 7, 370],⟨areaIndex (1,7,9),true,(57417/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(57417/500000)⟩, ⟨areaIndex (0,3,7),true,(122901/1000000)⟩, ⟨areaIndex (3,5,8),true,(159523/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(4701/50000)⟩, ⟨areaIndex (1,4,5),false,(832411/1000000)⟩, ⟨areaIndex (3,5,9),true,(21199/200000)⟩,
   ⟨areaIndex (0,3,9),true,(100297/1000000)⟩, ⟨areaIndex (2,5,7),true,(75597/250000)⟩, ⟨areaIndex (1,5,7),true,(39179/125000)⟩,
   ⟨areaIndex (1,3,8),true,(86689/250000)⟩, ⟨areaIndex (0,3,4),true,(341139/1000000)⟩, ⟨areaIndex (0,1,9),true,(204361/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 47,[447, 12, 23, 78, 6, 418, 371],⟨areaIndex (0,8,9),true,(2383/25000)⟩⟩, .regular ⟨.polynomial 38,[454, 116, 36, 437, 12, 8, 399],⟨areaIndex (0,2,7),true,(172737/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[51, 414, 14, 435, 437, 29, 400],⟨areaIndex (2,3,7),true,(50207/500000)⟩⟩, .regular ⟨.polynomial 48,[440, 413, 16, 433, 52, 20, 403],⟨areaIndex (2,4,8),true,(94369/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[24, 5, 437],⟨areaIndex (0,1,3),true,(416791/1000000)⟩⟩, .regular ⟨.polynomial 19,[452, 447, 7],⟨areaIndex (0,3,5),true,(345523/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[448, 5, 65],⟨areaIndex (0,5,9),true,(66199/200000)⟩⟩, .regular ⟨.polynomial 20,[4, 428, 35],⟨areaIndex (2,3,4),true,(94573/250000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 30, 34],⟨areaIndex (2,3,8),true,(21509/62500)⟩⟩, .regular ⟨.polynomial 49,[5, 427, 419],⟨areaIndex (2,4,5),true,(280369/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[23],⟨areaIndex (3,4,5),false,(34101/125000)⟩⟩, .regular ⟨.polynomial 24,[1],⟨areaIndex (2,3,4),false,(719631/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(719631/1000000)⟩, ⟨areaIndex (3,4,5),false,(34101/125000)⟩, ⟨areaIndex (2,4,5),true,(280369/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(21509/62500)⟩, ⟨areaIndex (2,3,4),true,(94573/250000)⟩, ⟨areaIndex (0,5,9),true,(66199/200000)⟩,
   ⟨areaIndex (0,3,5),true,(345523/1000000)⟩, ⟨areaIndex (0,1,3),true,(416791/1000000)⟩, ⟨areaIndex (2,4,8),true,(94369/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(50207/500000)⟩, ⟨areaIndex (0,2,7),true,(172737/1000000)⟩, ⟨areaIndex (0,8,9),true,(2383/25000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[415, 127, 451, 10, 22, 4, 426],⟨areaIndex (3,4,7),true,(46221/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[416, 128, 452, 11, 7, 26, 18],⟨areaIndex (3,5,7),true,(24103/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[417, 129, 453, 12, 461, 5, 37],⟨areaIndex (3,7,8),true,(2547/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[418, 130, 454, 13, 8, 27],⟨areaIndex (5,7,9),true,(82721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[90, 425, 456, 458, 22, 21, 428],⟨areaIndex (3,8,9),true,(95801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[21, 427, 20, 447, 453, 438, 24],⟨areaIndex (2,7,8),true,(116393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[6, 5, 439, 15, 135, 27, 448],⟨areaIndex (1,7,8),true,(63209/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[390, 5, 26, 16, 474, 14, 472],⟨areaIndex (0,1,7),true,(200949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[391, 6, 27, 17, 8, 9],⟨areaIndex (3,4,7),false,(430243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[94, 430, 3, 439, 13, 436, 8],⟨areaIndex (3,4,8),true,(155143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[95, 431, 4, 440, 35, 8],⟨areaIndex (3,5,8),true,(39881/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[96, 432, 5, 441, 35, 7],⟨areaIndex (5,8,9),true,(35669/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(35669/250000)⟩, ⟨areaIndex (3,5,8),true,(39881/250000)⟩, ⟨areaIndex (3,4,8),true,(155143/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(430243/1000000)⟩, ⟨areaIndex (0,1,7),true,(200949/1000000)⟩, ⟨areaIndex (1,7,8),true,(63209/500000)⟩,
   ⟨areaIndex (2,7,8),true,(116393/1000000)⟩, ⟨areaIndex (3,8,9),true,(95801/1000000)⟩, ⟨areaIndex (5,7,9),true,(82721/500000)⟩,
   ⟨areaIndex (3,7,8),true,(2547/20000)⟩, ⟨areaIndex (3,5,7),true,(24103/100000)⟩, ⟨areaIndex (3,4,7),true,(46221/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 42,[9, 433],⟨areaIndex (1,3,5),true,(909/1250)⟩⟩, .regular ⟨.polynomial 25,[10, 434],⟨areaIndex (2,3,5),true,(909/1250)⟩⟩,
   .regular ⟨.polynomial 28,[6, 465, 26],⟨areaIndex (0,1,9),true,(408783/1000000)⟩⟩, .regular ⟨.polynomial 29,[474, 471, 5],⟨areaIndex (0,3,4),true,(341143/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[470, 27, 4],⟨areaIndex (0,5,9),true,(82749/250000)⟩⟩, .regular ⟨.polynomial 51,[26, 450, 16],⟨areaIndex (2,3,4),true,(189149/500000)⟩⟩,
   .regular ⟨.polynomial 33,[448, 12, 439],⟨areaIndex (2,5,7),true,(302393/1000000)⟩⟩, .regular ⟨.polynomial 45,[3, 443, 32, 445, 10],⟨areaIndex (0,3,9),true,(50153/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 446, 455, 447, 20],⟨areaIndex (3,5,9),true,(26499/250000)⟩⟩, .regular ⟨.polynomial 43,[82, 10, 8, 451, 404],⟨areaIndex (1,5,8),true,(94021/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 443, 452, 20, 107],⟨areaIndex (3,5,8),true,(79763/500000)⟩⟩, .regular ⟨.polynomial 47,[482, 47, 18, 113, 3, 453, 406],⟨areaIndex (0,8,9),true,(47661/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(47661/500000)⟩, ⟨areaIndex (3,5,8),true,(79763/500000)⟩, ⟨areaIndex (1,5,8),true,(94021/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(26499/250000)⟩, ⟨areaIndex (0,3,9),true,(50153/500000)⟩, ⟨areaIndex (2,5,7),true,(302393/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(189149/500000)⟩, ⟨areaIndex (0,5,9),true,(82749/250000)⟩, ⟨areaIndex (0,3,4),true,(341143/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(408783/1000000)⟩, ⟨areaIndex (2,3,5),true,(909/1250)⟩, ⟨areaIndex (1,3,5),true,(909/1250)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 38,[489, 151, 7, 472, 9, 5, 434],⟨areaIndex (0,2,7),true,(172759/1000000)⟩⟩, .regular ⟨.polynomial 19,[484, 479, 2],⟨areaIndex (0,3,5),true,(172763/500000)⟩⟩,
   .regular ⟨.polynomial 40,[480, 2, 14],⟨areaIndex (0,5,9),true,(165499/500000)⟩⟩, .regular ⟨.polynomial 44,[5, 20, 448],⟨areaIndex (1,5,7),true,(313439/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10],⟨areaIndex (2,4,5),false,(310851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[444, 156, 480, 4, 3, 15, 8],⟨areaIndex (3,5,7),true,(241033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[445, 157, 481, 5, 3, 54],⟨areaIndex (5,7,9),true,(165443/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(165443/1000000)⟩, ⟨areaIndex (3,5,7),true,(241033/1000000)⟩, ⟨areaIndex (2,4,5),false,(310851/500000)⟩,
   ⟨areaIndex (1,5,7),true,(313439/1000000)⟩, ⟨areaIndex (0,5,9),true,(165499/500000)⟩, ⟨areaIndex (0,3,5),true,(172763/500000)⟩,
   ⟨areaIndex (0,2,7),true,(172759/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(172763/500000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(165499/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(313439/1000000)⟩, ⟨areaIndex (1,5,9),true,(700517/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(310851/500000)⟩, ⟨areaIndex (2,5,7),true,(302393/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(700517/1000000)⟩, ⟨areaIndex (3,5,7),true,(241033/1000000)⟩, ⟨areaIndex (3,5,8),true,(79763/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(165443/1000000)⟩, ⟨areaIndex (5,8,9),true,(35669/250000)⟩]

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
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmpppStage0
