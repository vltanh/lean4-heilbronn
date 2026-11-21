module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((126411/1000000),(66311/100000)), ((106457/1000000),(201211/500000)), ((92333/200000),(881577/1000000)), ((303289/500000),(907/1000)), ((106457/1000000),(419511/500000)), ((303281/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((327189/1000000),(48967/62500)), ((119977/1000000),(536417/1000000)), ((241077/1000000),(907/1000)), ((93633/250000),(44229/50000)), ((71/100),(1)), ((119977/1000000),(140029/250000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(39846047657/50000000000)⟩, ⟨areaIndex (2,4,5),false,(85576475409/100000000000)⟩, ⟨areaIndex (2,3,5),false,(191413031/200000000)⟩,
   ⟨areaIndex (1,5,9),false,(238292817253/250000000000)⟩, ⟨areaIndex (1,3,9),false,(703238892489/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(990099499/1000000000)⟩,
   ⟨areaIndex (1,2,8),false,(428534781/625000000)⟩, ⟨areaIndex (1,2,4),false,(9689/12500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(873589/1000000)⟩, ⟨areaIndex (0,2,9),false,(61556127499/100000000000)⟩, ⟨areaIndex (0,2,3),false,(87811781453/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(38062835079/50000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(37910231457/62500000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(69617459611/200000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(106457/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (39846047657/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (85576475409/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (191413031/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (238292817253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (703238892489/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990099499/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (428534781/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (9689/12500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (873589/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (61556127499/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (87811781453/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (38062835079/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (37910231457/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (69617459611/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (106457/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 3 0 2 4 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 5 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 5 1 2 4 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 7 9 0 1 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,2,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,9) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,2,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,2,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,3,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,5,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 4 0 3 5 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 3 5 0 2 4 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 4 8 1 2 3 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 9 0 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,3,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,4,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 1 3 4 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[55, 44, 52, 46, 12],⟨areaIndex (0,5,9),true,(56807/500000)⟩⟩, .regular ⟨.polynomial 1,[56, 33, 53, 36, 4],⟨areaIndex (0,1,3),true,(204767/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 32, 36, 33, 6],⟨areaIndex (1,5,7),true,(117111/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 26, 31, 28, 4],⟨areaIndex (2,3,7),true,(5287/50000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 21, 49, 32, 13],⟨areaIndex (2,3,8),true,(110937/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 39, 30, 3, 54, 41, 13],⟨areaIndex (0,4,7),true,(20443/200000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 40, 29, 42, 31, 41, 14],⟨areaIndex (4,5,7),true,(78029/500000)⟩⟩, .regular ⟨.polynomial 7,[30, 40, 28, 42, 29, 41, 15],⟨areaIndex (5,7,8),true,(131133/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 25, 32, 43, 46, 27, 10],⟨areaIndex (1,4,8),true,(113163/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 50, 55, 39, 64, 25, 21],⟨areaIndex (5,7,9),true,(119547/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 4, 35],⟨areaIndex (0,2,4),true,(57643/200000)⟩⟩, .regular ⟨.polynomial 11,[50, 45, 7],⟨areaIndex (1,2,3),true,(14587/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(14587/50000)⟩, ⟨areaIndex (0,2,4),true,(57643/200000)⟩, ⟨areaIndex (5,7,9),true,(119547/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(113163/1000000)⟩, ⟨areaIndex (5,7,8),true,(131133/1000000)⟩, ⟨areaIndex (4,5,7),true,(78029/500000)⟩,
   ⟨areaIndex (0,4,7),true,(20443/200000)⟩, ⟨areaIndex (2,3,8),true,(110937/1000000)⟩, ⟨areaIndex (2,3,7),true,(5287/50000)⟩,
   ⟨areaIndex (1,5,7),true,(117111/1000000)⟩, ⟨areaIndex (0,1,3),true,(204767/1000000)⟩, ⟨areaIndex (0,5,9),true,(56807/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 3, 30],⟨areaIndex (1,3,4),true,(299163/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 37, 31],⟨areaIndex (2,3,4),true,(296937/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 37, 7],⟨areaIndex (2,4,5),true,(171029/500000)⟩⟩, .regular ⟨.polynomial 15,[38, 36, 7],⟨areaIndex (2,5,8),true,(317133/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(14587/50000)⟩⟩, .regular ⟨.polynomial 17,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 17,[46],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (2,4,5),false,(703063/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5],⟨areaIndex (2,3,4),false,(328971/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[31, 41, 62, 70, 66, 16, 36],⟨areaIndex (3,7,8),true,(95709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[31, 39, 64, 67, 76, 56, 19],⟨areaIndex (1,7,8),true,(47783/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[31, 19, 57, 62, 79, 12, 70],⟨areaIndex (0,4,7),true,(30787/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(30787/200000)⟩, ⟨areaIndex (1,7,8),true,(47783/500000)⟩, ⟨areaIndex (3,7,8),true,(95709/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(328971/500000)⟩, ⟨areaIndex (2,4,5),false,(703063/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(14587/50000)⟩, ⟨areaIndex (2,5,8),true,(317133/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(171029/500000)⟩, ⟨areaIndex (2,3,4),true,(296937/1000000)⟩, ⟨areaIndex (1,3,4),true,(299163/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[32, 20, 58, 63, 77, 72, 69],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[31, 46, 2, 64, 57, 52, 40],⟨areaIndex (3,7,9),true,(29557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[30, 0, 56, 60, 81, 72, 25],⟨areaIndex (0,5,7),true,(120323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[6, 45, 51, 22, 35, 34],⟨areaIndex (1,2,8),false,(654091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 45, 12, 23, 85, 26, 83],⟨areaIndex (0,1,8),true,(132079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 22, 52, 54, 15, 57],⟨areaIndex (2,3,7),true,(131079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 23, 53, 55, 9, 11],⟨areaIndex (3,4,7),false,(524357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 24, 54, 56, 13, 50],⟨areaIndex (3,5,7),false,(327373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[32, 22, 52, 55, 89, 87, 84],⟨areaIndex (0,1,7),true,(57353/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 46, 11, 51, 79, 76, 6],⟨areaIndex (0,5,8),true,(65417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 26, 12, 51, 62, 4],⟨areaIndex (2,3,8),true,(24013/200000)⟩⟩, .regular ⟨.polynomial 19,[56, 13],⟨areaIndex (2,3,5),true,(695559/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(695559/1000000)⟩, ⟨areaIndex (2,3,8),true,(24013/200000)⟩, ⟨areaIndex (0,5,8),true,(65417/500000)⟩,
   ⟨areaIndex (0,1,7),true,(57353/500000)⟩, ⟨areaIndex (3,5,7),false,(327373/500000)⟩, ⟨areaIndex (3,4,7),false,(524357/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(131079/1000000)⟩, ⟨areaIndex (0,1,8),true,(132079/1000000)⟩, ⟨areaIndex (1,2,8),false,(654091/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(120323/1000000)⟩, ⟨areaIndex (3,7,9),true,(29557/250000)⟩, ⟨areaIndex (0,7,8),true,(4717/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[3, 77, 66],⟨areaIndex (0,1,9),true,(150353/500000)⟩⟩, .regular ⟨.polynomial 21,[86, 13, 62],⟨areaIndex (0,2,4),true,(67987/200000)⟩⟩,
   .regular ⟨.polynomial 22,[87, 13, 59],⟨areaIndex (0,2,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 23,[84, 5, 56],⟨areaIndex (0,3,5),true,(158417/500000)⟩⟩,
   .regular ⟨.polynomial 24,[79, 74, 10],⟨areaIndex (1,2,3),true,(317079/1000000)⟩⟩, .regular ⟨.polynomial 25,[75, 71, 15],⟨areaIndex (1,3,9),true,(76057/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 66, 60],⟨areaIndex (2,3,4),true,(61213/200000)⟩⟩, .regular ⟨.polynomial 27,[60, 21, 35],⟨areaIndex (3,5,7),true,(159921/500000)⟩⟩,
   .regular ⟨.polynomial 1,[99, 2, 7, 79, 47],⟨areaIndex (0,1,3),true,(221041/1000000)⟩⟩, .regular ⟨.polynomial 3,[2, 68, 9, 70, 25],⟨areaIndex (2,3,7),true,(132493/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 24, 0, 63, 14],⟨areaIndex (2,3,8),true,(60247/500000)⟩⟩, .regular ⟨.polynomial 29,[102, 11, 7, 30, 52],⟨areaIndex (0,2,5),true,(158691/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(158691/1000000)⟩, ⟨areaIndex (2,3,8),true,(60247/500000)⟩, ⟨areaIndex (2,3,7),true,(132493/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(221041/1000000)⟩, ⟨areaIndex (3,5,7),true,(159921/500000)⟩, ⟨areaIndex (2,3,4),true,(61213/200000)⟩,
   ⟨areaIndex (1,3,9),true,(76057/250000)⟩, ⟨areaIndex (1,2,3),true,(317079/1000000)⟩, ⟨areaIndex (0,3,5),true,(158417/500000)⟩,
   ⟨areaIndex (0,2,8),true,(12157/40000)⟩, ⟨areaIndex (0,2,4),true,(67987/200000)⟩, ⟨areaIndex (0,1,9),true,(150353/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[31, 4, 83, 71, 30],⟨areaIndex (1,5,7),true,(10317/62500)⟩⟩, .regular ⟨.polynomial 6,[34, 83, 72, 36, 74, 84, 57],⟨areaIndex (4,5,7),true,(16721/100000)⟩⟩,
   .regular ⟨.polynomial 7,[73, 83, 71, 85, 34, 84, 58],⟨areaIndex (5,7,8),true,(136243/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 75, 68, 13, 96, 36, 30],⟨areaIndex (0,5,8),true,(2206/15625)⟩⟩,
   .regular ⟨.polynomial 32,[14, 69, 76, 12, 13, 71, 34],⟨areaIndex (0,4,8),true,(19701/200000)⟩⟩, .regular ⟨.polynomial 33,[12, 67, 88, 77, 36, 71, 35],⟨areaIndex (1,4,8),true,(6231/50000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 95, 14, 74, 6, 28, 65],⟨areaIndex (5,7,9),true,(64293/500000)⟩⟩, .regular ⟨.polynomial 35,[100, 2, 73],⟨areaIndex (0,3,4),true,(56901/200000)⟩⟩,
   .regular ⟨.polynomial 36,[101, 4, 73],⟨areaIndex (0,3,5),true,(20449/62500)⟩⟩, .regular ⟨.polynomial 11,[96, 91, 11],⟨areaIndex (1,2,3),true,(318493/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[91, 4, 76],⟨areaIndex (1,3,4),true,(15531/50000)⟩⟩, .regular ⟨.polynomial 13,[12, 83, 77],⟨areaIndex (2,3,4),true,(153247/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(153247/500000)⟩, ⟨areaIndex (1,3,4),true,(15531/50000)⟩, ⟨areaIndex (1,2,3),true,(318493/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(20449/62500)⟩, ⟨areaIndex (0,3,4),true,(56901/200000)⟩, ⟨areaIndex (5,7,9),true,(64293/500000)⟩,
   ⟨areaIndex (1,4,8),true,(6231/50000)⟩, ⟨areaIndex (0,4,8),true,(19701/200000)⟩, ⟨areaIndex (0,5,8),true,(2206/15625)⟩,
   ⟨areaIndex (5,7,8),true,(136243/1000000)⟩, ⟨areaIndex (4,5,7),true,(16721/100000)⟩, ⟨areaIndex (1,5,7),true,(10317/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[85, 83, 10],⟨areaIndex (2,4,5),true,(35321/100000)⟩⟩, .regular ⟨.polynomial 15,[84, 82, 10],⟨areaIndex (2,5,8),true,(322243/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(318493/1000000)⟩⟩, .regular ⟨.polynomial 17,[27],⟨areaIndex (3,4,5),false,(304441/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (2,4,5),false,(346753/500000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,4),false,(64679/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[76, 86, 107, 115, 111, 19, 81],⟨areaIndex (3,7,8),true,(97153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[76, 84, 15, 112, 34, 101, 18],⟨areaIndex (1,7,8),true,(102983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[76, 22, 102, 107, 124, 30, 12],⟨areaIndex (0,4,7),true,(161603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[77, 23, 103, 108, 124, 21, 12],⟨areaIndex (0,5,7),true,(2081/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[78, 24, 104, 109, 41, 31, 115],⟨areaIndex (0,7,8),true,(5149/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[43, 92, 3, 110, 29, 98, 86],⟨areaIndex (3,7,9),true,(15379/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(15379/125000)⟩, ⟨areaIndex (0,7,8),true,(5149/40000)⟩, ⟨areaIndex (0,5,7),true,(2081/15625)⟩,
   ⟨areaIndex (0,4,7),true,(161603/1000000)⟩, ⟨areaIndex (1,7,8),true,(102983/1000000)⟩, ⟨areaIndex (3,7,8),true,(97153/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(64679/100000)⟩, ⟨areaIndex (2,4,5),false,(346753/500000)⟩, ⟨areaIndex (3,4,5),false,(304441/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(318493/1000000)⟩, ⟨areaIndex (2,5,8),true,(322243/1000000)⟩, ⟨areaIndex (2,4,5),true,(35321/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[6, 90, 96, 25, 80, 79],⟨areaIndex (1,2,8),false,(163001/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[55, 90, 11, 26, 130, 28, 128],⟨areaIndex (0,1,8),true,(13849/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 24, 97, 99, 14, 38],⟨areaIndex (2,3,7),true,(16797/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 25, 98, 100, 9, 11],⟨areaIndex (3,4,7),false,(257073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 26, 99, 101, 58, 95],⟨areaIndex (3,5,7),false,(651269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[77, 22, 97, 100, 134, 132, 40],⟨areaIndex (0,1,7),true,(117239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 91, 11, 96, 21, 121, 8],⟨areaIndex (0,5,8),true,(35657/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 28, 12, 96, 43, 4],⟨areaIndex (2,3,8),true,(30737/250000)⟩⟩,
   .regular ⟨.polynomial 19,[101, 13],⟨areaIndex (2,3,5),true,(697003/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 122, 111],⟨areaIndex (0,1,9),true,(303239/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[131, 13, 107],⟨areaIndex (0,2,4),true,(347603/1000000)⟩⟩, .regular ⟨.polynomial 22,[132, 12, 104],⟨areaIndex (0,2,8),true,(12589/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(12589/40000)⟩, ⟨areaIndex (0,2,4),true,(347603/1000000)⟩, ⟨areaIndex (0,1,9),true,(303239/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(697003/1000000)⟩, ⟨areaIndex (2,3,8),true,(30737/250000)⟩, ⟨areaIndex (0,5,8),true,(35657/250000)⟩,
   ⟨areaIndex (0,1,7),true,(117239/1000000)⟩, ⟨areaIndex (3,5,7),false,(651269/1000000)⟩, ⟨areaIndex (3,4,7),false,(257073/500000)⟩,
   ⟨areaIndex (2,3,7),true,(16797/125000)⟩, ⟨areaIndex (0,1,8),true,(13849/100000)⟩, ⟨areaIndex (1,2,8),false,(163001/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[129, 5, 101],⟨areaIndex (0,3,5),true,(82157/250000)⟩⟩, .regular ⟨.polynomial 24,[124, 119, 10],⟨areaIndex (1,2,3),true,(40047/125000)⟩⟩,
   .regular ⟨.polynomial 25,[120, 116, 14],⟨areaIndex (1,3,9),true,(38629/125000)⟩⟩, .regular ⟨.polynomial 26,[7, 111, 105],⟨areaIndex (2,3,4),true,(77237/250000)⟩⟩,
   .regular ⟨.polynomial 37,[106, 21, 101],⟨areaIndex (3,4,7),true,(283153/1000000)⟩⟩, .regular ⟨.polynomial 27,[106, 22, 38],⟨areaIndex (3,5,7),true,(81599/250000)⟩⟩,
   .regular ⟨.polynomial 1,[145, 3, 8, 125, 93],⟨areaIndex (0,1,3),true,(111561/500000)⟩⟩, .regular ⟨.polynomial 3,[3, 114, 10, 116, 26],⟨areaIndex (2,3,7),true,(134899/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 25, 0, 109, 15],⟨areaIndex (2,3,8),true,(61619/500000)⟩⟩, .regular ⟨.polynomial 29,[148, 12, 8, 30, 98],⟨areaIndex (0,2,5),true,(171181/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[31, 4, 129, 117, 76],⟨areaIndex (1,5,7),true,(22101/125000)⟩⟩, .regular ⟨.polynomial 6,[34, 129, 118, 36, 120, 130, 103],⟨areaIndex (4,5,7),true,(532/3125)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(532/3125)⟩, ⟨areaIndex (1,5,7),true,(22101/125000)⟩, ⟨areaIndex (0,2,5),true,(171181/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(61619/500000)⟩, ⟨areaIndex (2,3,7),true,(134899/1000000)⟩, ⟨areaIndex (0,1,3),true,(111561/500000)⟩,
   ⟨areaIndex (3,5,7),true,(81599/250000)⟩, ⟨areaIndex (3,4,7),true,(283153/1000000)⟩, ⟨areaIndex (2,3,4),true,(77237/250000)⟩,
   ⟨areaIndex (1,3,9),true,(38629/125000)⟩, ⟨areaIndex (1,2,3),true,(40047/125000)⟩, ⟨areaIndex (0,3,5),true,(82157/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 7,[119, 129, 117, 131, 34, 130, 104],⟨areaIndex (5,7,8),true,(136927/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 121, 114, 14, 142, 36, 31],⟨areaIndex (0,5,8),true,(7401/50000)⟩⟩,
   .regular ⟨.polynomial 38,[39, 121, 9, 35, 132, 37, 80],⟨areaIndex (1,4,7),true,(33499/200000)⟩⟩, .regular ⟨.polynomial 32,[16, 116, 123, 14, 15, 118, 81],⟨areaIndex (0,4,8),true,(12701/125000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 114, 135, 124, 37, 118, 82],⟨areaIndex (1,4,8),true,(127701/1000000)⟩⟩, .regular ⟨.polynomial 34,[20, 142, 16, 121, 7, 29, 112],⟨areaIndex (5,7,9),true,(66303/500000)⟩⟩,
   .regular ⟨.polynomial 35,[147, 2, 120],⟨areaIndex (0,3,4),true,(35951/125000)⟩⟩, .regular ⟨.polynomial 36,[148, 5, 120],⟨areaIndex (0,3,5),true,(16701/50000)⟩⟩,
   .regular ⟨.polynomial 11,[143, 138, 12],⟨areaIndex (1,2,3),true,(320899/1000000)⟩⟩, .regular ⟨.polynomial 39,[144, 6, 130],⟨areaIndex (1,2,4),true,(70699/200000)⟩⟩,
   .regular ⟨.polynomial 12,[139, 5, 124],⟨areaIndex (1,3,4),true,(313701/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 131, 125],⟨areaIndex (2,3,4),true,(154619/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(154619/500000)⟩, ⟨areaIndex (1,3,4),true,(313701/1000000)⟩, ⟨areaIndex (1,2,4),true,(70699/200000)⟩,
   ⟨areaIndex (1,2,3),true,(320899/1000000)⟩, ⟨areaIndex (0,3,5),true,(16701/50000)⟩, ⟨areaIndex (0,3,4),true,(35951/125000)⟩,
   ⟨areaIndex (5,7,9),true,(66303/500000)⟩, ⟨areaIndex (1,4,8),true,(127701/1000000)⟩, ⟨areaIndex (0,4,8),true,(12701/125000)⟩,
   ⟨areaIndex (1,4,7),true,(33499/200000)⟩, ⟨areaIndex (0,5,8),true,(7401/50000)⟩, ⟨areaIndex (5,7,8),true,(136927/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 14,[133, 131, 12],⟨areaIndex (2,4,5),true,(4453/12500)⟩⟩, .regular ⟨.polynomial 15,[132, 130, 12],⟨areaIndex (2,5,8),true,(322927/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (1,2,5),true,(320899/1000000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(345381/500000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,4),false,(8047/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[123, 133, 154, 162, 158, 20, 128],⟨areaIndex (3,7,8),true,(3049/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[123, 131, 16, 159, 36, 148, 19],⟨areaIndex (1,7,8),true,(52251/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[123, 23, 149, 154, 171, 32, 12],⟨areaIndex (0,4,7),true,(163047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[124, 24, 150, 155, 42, 32, 161],⟨areaIndex (0,7,8),true,(65777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[44, 138, 2, 156, 30, 144, 132],⟨areaIndex (3,7,9),true,(61907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 136, 142, 25, 126, 125],⟨areaIndex (1,2,8),false,(26057/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[101, 136, 9, 26, 176, 28, 174],⟨areaIndex (0,1,8),true,(2177/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(2177/15625)⟩, ⟨areaIndex (1,2,8),false,(26057/40000)⟩, ⟨areaIndex (3,7,9),true,(61907/500000)⟩,
   ⟨areaIndex (0,7,8),true,(65777/500000)⟩, ⟨areaIndex (0,4,7),true,(163047/1000000)⟩, ⟨areaIndex (1,7,8),true,(52251/500000)⟩,
   ⟨areaIndex (3,7,8),true,(3049/31250)⟩, ⟨areaIndex (2,3,4),false,(8047/12500)⟩, ⟨areaIndex (2,4,5),false,(345381/500000)⟩,
   ⟨areaIndex (1,2,5),true,(320899/1000000)⟩, ⟨areaIndex (2,5,8),true,(322927/1000000)⟩, ⟨areaIndex (2,4,5),true,(4453/12500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 24, 143, 145, 12, 39],⟨areaIndex (2,3,7),true,(67737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 25, 144, 146, 103, 140],⟨areaIndex (3,5,7),false,(325127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[122, 20, 142, 145, 179, 177, 40],⟨areaIndex (0,1,7),true,(58767/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 26, 9, 140, 42, 2],⟨areaIndex (2,3,8),true,(61979/500000)⟩⟩,
   .regular ⟨.polynomial 19,[145, 10],⟨areaIndex (2,3,5),true,(348709/500000)⟩⟩, .regular ⟨.polynomial 20,[2, 166, 155],⟨areaIndex (0,1,9),true,(151767/500000)⟩⟩,
   .regular ⟨.polynomial 21,[175, 10, 151],⟨areaIndex (0,2,4),true,(349047/1000000)⟩⟩, .regular ⟨.polynomial 22,[176, 10, 148],⟨areaIndex (0,2,8),true,(158777/500000)⟩⟩,
   .regular ⟨.polynomial 40,[167, 13, 149],⟨areaIndex (1,2,8),true,(145251/500000)⟩⟩, .regular ⟨.polynomial 25,[163, 159, 11],⟨areaIndex (1,3,9),true,(154907/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 154, 148],⟨areaIndex (2,3,4),true,(154979/500000)⟩⟩, .regular ⟨.polynomial 37,[149, 17, 144],⟨areaIndex (3,4,7),true,(17723/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(17723/62500)⟩, ⟨areaIndex (2,3,4),true,(154979/500000)⟩, ⟨areaIndex (1,3,9),true,(154907/500000)⟩,
   ⟨areaIndex (1,2,8),true,(145251/500000)⟩, ⟨areaIndex (0,2,8),true,(158777/500000)⟩, ⟨areaIndex (0,2,4),true,(349047/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(151767/500000)⟩, ⟨areaIndex (2,3,5),true,(348709/500000)⟩, ⟨areaIndex (2,3,8),true,(61979/500000)⟩,
   ⟨areaIndex (0,1,7),true,(58767/500000)⟩, ⟨areaIndex (3,5,7),false,(325127/500000)⟩, ⟨areaIndex (2,3,7),true,(67737/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[149, 18, 35],⟨areaIndex (3,5,7),true,(65499/200000)⟩⟩, .regular ⟨.polynomial 1,[188, 3, 7, 168, 136],⟨areaIndex (0,1,3),true,(111693/500000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 157, 9, 159, 22],⟨areaIndex (2,3,7),true,(67813/500000)⟩⟩, .regular ⟨.polynomial 28,[10, 21, 0, 152, 13],⟨areaIndex (2,3,8),true,(62021/500000)⟩⟩,
   .regular ⟨.polynomial 29,[191, 11, 32, 25, 141],⟨areaIndex (0,2,5),true,(86883/500000)⟩⟩, .regular ⟨.polynomial 30,[26, 4, 172, 160, 119],⟨areaIndex (1,5,7),true,(178063/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 172, 161, 31, 163, 173, 146],⟨areaIndex (4,5,7),true,(85529/500000)⟩⟩, .regular ⟨.polynomial 7,[162, 172, 160, 174, 29, 173, 147],⟨areaIndex (5,7,8),true,(137019/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 164, 157, 13, 185, 31, 27],⟨areaIndex (0,5,8),true,(75071/500000)⟩⟩, .regular ⟨.polynomial 38,[34, 164, 9, 30, 175, 32, 123],⟨areaIndex (1,4,7),true,(8451/50000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 159, 166, 38, 14, 161, 124],⟨areaIndex (0,4,8),true,(102599/1000000)⟩⟩, .regular ⟨.polynomial 8,[37, 160, 167, 178, 14, 162, 125],⟨areaIndex (1,4,8),true,(128227/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(128227/1000000)⟩, ⟨areaIndex (0,4,8),true,(102599/1000000)⟩, ⟨areaIndex (1,4,7),true,(8451/50000)⟩,
   ⟨areaIndex (0,5,8),true,(75071/500000)⟩, ⟨areaIndex (5,7,8),true,(137019/1000000)⟩, ⟨areaIndex (4,5,7),true,(85529/500000)⟩,
   ⟨areaIndex (1,5,7),true,(178063/1000000)⟩, ⟨areaIndex (0,2,5),true,(86883/500000)⟩, ⟨areaIndex (2,3,8),true,(62021/500000)⟩,
   ⟨areaIndex (2,3,7),true,(67813/500000)⟩, ⟨areaIndex (0,1,3),true,(111693/500000)⟩, ⟨areaIndex (3,5,7),true,(65499/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[19, 185, 40, 164, 7, 26, 155],⟨areaIndex (5,7,9),true,(66869/500000)⟩⟩, .regular ⟨.polynomial 35,[190, 2, 163],⟨areaIndex (0,3,4),true,(288599/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[191, 5, 163],⟨areaIndex (0,3,5),true,(168071/500000)⟩⟩, .regular ⟨.polynomial 11,[186, 181, 12],⟨areaIndex (1,2,3),true,(160813/500000)⟩⟩,
   .regular ⟨.polynomial 39,[187, 6, 173],⟨areaIndex (1,2,4),true,(17751/50000)⟩⟩, .regular ⟨.polynomial 12,[182, 5, 167],⟨areaIndex (1,3,4),true,(314227/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 174, 168],⟨areaIndex (2,3,4),true,(155021/500000)⟩⟩, .regular ⟨.polynomial 14,[176, 174, 12],⟨areaIndex (2,4,5),true,(178529/500000)⟩⟩,
   .regular ⟨.polynomial 15,[175, 173, 12],⟨areaIndex (2,5,8),true,(323019/1000000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (1,2,5),true,(160813/500000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(344979/500000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,4),false,(321471/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(321471/500000)⟩, ⟨areaIndex (2,4,5),false,(344979/500000)⟩, ⟨areaIndex (1,2,5),true,(160813/500000)⟩,
   ⟨areaIndex (2,5,8),true,(323019/1000000)⟩, ⟨areaIndex (2,4,5),true,(178529/500000)⟩, ⟨areaIndex (2,3,4),true,(155021/500000)⟩,
   ⟨areaIndex (1,3,4),true,(314227/1000000)⟩, ⟨areaIndex (1,2,4),true,(17751/50000)⟩, ⟨areaIndex (1,2,3),true,(160813/500000)⟩,
   ⟨areaIndex (0,3,5),true,(168071/500000)⟩, ⟨areaIndex (0,3,4),true,(288599/1000000)⟩, ⟨areaIndex (5,7,9),true,(66869/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[166, 176, 197, 205, 201, 20, 171],⟨areaIndex (3,7,8),true,(97689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[166, 174, 16, 202, 34, 191, 19],⟨areaIndex (1,7,8),true,(104667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[166, 23, 192, 197, 214, 31, 12],⟨areaIndex (0,4,7),true,(163373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[167, 24, 193, 198, 39, 31, 204],⟨areaIndex (0,7,8),true,(26429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[41, 181, 2, 199, 30, 187, 175],⟨areaIndex (3,7,9),true,(123953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 179, 185, 25, 169, 168],⟨areaIndex (1,2,8),false,(651267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[144, 179, 9, 26, 219, 28, 217],⟨areaIndex (0,1,8),true,(27887/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 24, 186, 188, 12, 38],⟨areaIndex (2,3,7),true,(33949/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 25, 187, 189, 146, 183],⟨areaIndex (3,5,7),false,(324977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[165, 20, 185, 188, 222, 220, 39],⟨areaIndex (0,1,7),true,(117569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 26, 9, 183, 41, 2],⟨areaIndex (2,3,8),true,(124253/1000000)⟩⟩, .regular ⟨.polynomial 19,[188, 10],⟨areaIndex (2,3,5),true,(697539/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(697539/1000000)⟩, ⟨areaIndex (2,3,8),true,(124253/1000000)⟩, ⟨areaIndex (0,1,7),true,(117569/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(324977/500000)⟩, ⟨areaIndex (2,3,7),true,(33949/250000)⟩, ⟨areaIndex (0,1,8),true,(27887/200000)⟩,
   ⟨areaIndex (1,2,8),false,(651267/1000000)⟩, ⟨areaIndex (3,7,9),true,(123953/1000000)⟩, ⟨areaIndex (0,7,8),true,(26429/200000)⟩,
   ⟨areaIndex (0,4,7),true,(163373/1000000)⟩, ⟨areaIndex (1,7,8),true,(104667/1000000)⟩, ⟨areaIndex (3,7,8),true,(97689/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[2, 209, 198],⟨areaIndex (0,1,9),true,(303569/1000000)⟩⟩, .regular ⟨.polynomial 21,[218, 10, 194],⟨areaIndex (0,2,4),true,(349373/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[219, 10, 191],⟨areaIndex (0,2,8),true,(63629/200000)⟩⟩, .regular ⟨.polynomial 40,[210, 13, 192],⟨areaIndex (1,2,8),true,(290667/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[206, 202, 11],⟨areaIndex (1,3,9),true,(309953/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 197, 191],⟨areaIndex (2,3,4),true,(310253/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[192, 17, 187],⟨areaIndex (3,4,7),true,(283689/1000000)⟩⟩, .regular ⟨.polynomial 27,[192, 18, 35],⟨areaIndex (3,5,7),true,(81927/250000)⟩⟩,
   .regular ⟨.polynomial 1,[231, 3, 7, 211, 179],⟨areaIndex (0,1,3),true,(111711/500000)⟩⟩, .regular ⟨.polynomial 3,[3, 200, 9, 202, 22],⟨areaIndex (2,3,7),true,(135841/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 21, 0, 195, 13],⟨areaIndex (2,3,8),true,(62139/500000)⟩⟩, .regular ⟨.polynomial 29,[234, 11, 32, 25, 184],⟨areaIndex (0,2,5),true,(21839/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(21839/125000)⟩, ⟨areaIndex (2,3,8),true,(62139/500000)⟩, ⟨areaIndex (2,3,7),true,(135841/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(111711/500000)⟩, ⟨areaIndex (3,5,7),true,(81927/250000)⟩, ⟨areaIndex (3,4,7),true,(283689/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(310253/1000000)⟩, ⟨areaIndex (1,3,9),true,(309953/1000000)⟩, ⟨areaIndex (1,2,8),true,(290667/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(63629/200000)⟩, ⟨areaIndex (0,2,4),true,(349373/1000000)⟩, ⟨areaIndex (0,1,9),true,(303569/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[26, 4, 215, 203, 162],⟨areaIndex (1,5,7),true,(178401/1000000)⟩⟩, .regular ⟨.polynomial 6,[29, 215, 204, 31, 206, 216, 189],⟨areaIndex (4,5,7),true,(171239/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[205, 215, 203, 217, 29, 216, 190],⟨areaIndex (5,7,8),true,(137031/1000000)⟩⟩, .regular ⟨.polynomial 31,[36, 207, 200, 13, 228, 31, 27],⟨areaIndex (0,5,8),true,(30161/200000)⟩⟩,
   .regular ⟨.polynomial 38,[34, 207, 9, 30, 218, 32, 166],⟨areaIndex (1,4,7),true,(42357/250000)⟩⟩, .regular ⟨.polynomial 32,[15, 202, 209, 38, 14, 204, 167],⟨areaIndex (0,4,8),true,(102911/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 203, 210, 221, 14, 205, 168],⟨areaIndex (1,4,8),true,(321/2500)⟩⟩, .regular ⟨.polynomial 34,[19, 228, 40, 207, 7, 26, 198],⟨areaIndex (5,7,9),true,(134137/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[233, 2, 206],⟨areaIndex (0,3,4),true,(288911/1000000)⟩⟩, .regular ⟨.polynomial 36,[234, 5, 206],⟨areaIndex (0,3,5),true,(67361/200000)⟩⟩,
   .regular ⟨.polynomial 11,[229, 224, 12],⟨areaIndex (1,2,3),true,(321841/1000000)⟩⟩, .regular ⟨.polynomial 39,[230, 6, 216],⟨areaIndex (1,2,4),true,(88857/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(88857/250000)⟩, ⟨areaIndex (1,2,3),true,(321841/1000000)⟩, ⟨areaIndex (0,3,5),true,(67361/200000)⟩,
   ⟨areaIndex (0,3,4),true,(288911/1000000)⟩, ⟨areaIndex (5,7,9),true,(134137/1000000)⟩, ⟨areaIndex (1,4,8),true,(321/2500)⟩,
   ⟨areaIndex (0,4,8),true,(102911/1000000)⟩, ⟨areaIndex (1,4,7),true,(42357/250000)⟩, ⟨areaIndex (0,5,8),true,(30161/200000)⟩,
   ⟨areaIndex (5,7,8),true,(137031/1000000)⟩, ⟨areaIndex (4,5,7),true,(171239/1000000)⟩, ⟨areaIndex (1,5,7),true,(178401/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 12,[225, 5, 210],⟨areaIndex (1,3,4),true,(393/1250)⟩⟩, .regular ⟨.polynomial 13,[14, 217, 211],⟨areaIndex (2,3,4),true,(155139/500000)⟩⟩,
   .regular ⟨.polynomial 14,[219, 217, 12],⟨areaIndex (2,4,5),true,(357239/1000000)⟩⟩, .regular ⟨.polynomial 15,[218, 216, 12],⟨areaIndex (2,5,8),true,(323031/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (1,2,5),true,(321841/1000000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(344861/500000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,4),false,(642761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[209, 219, 240, 248, 244, 20, 214],⟨areaIndex (3,7,8),true,(3909/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[209, 217, 16, 245, 34, 234, 19],⟨areaIndex (1,7,8),true,(104707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[209, 23, 235, 240, 257, 31, 12],⟨areaIndex (0,4,7),true,(163459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[210, 24, 236, 241, 39, 31, 247],⟨areaIndex (0,7,8),true,(132259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[41, 224, 2, 242, 30, 230, 218],⟨areaIndex (3,7,9),true,(6199/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(6199/50000)⟩, ⟨areaIndex (0,7,8),true,(132259/1000000)⟩, ⟨areaIndex (0,4,7),true,(163459/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(104707/1000000)⟩, ⟨areaIndex (3,7,8),true,(3909/40000)⟩, ⟨areaIndex (2,3,4),false,(642761/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(344861/500000)⟩, ⟨areaIndex (1,2,5),true,(321841/1000000)⟩, ⟨areaIndex (2,5,8),true,(323031/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(357239/1000000)⟩, ⟨areaIndex (2,3,4),true,(155139/500000)⟩, ⟨areaIndex (1,3,4),true,(393/1250)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 222, 228, 25, 212, 211],⟨areaIndex (1,2,8),false,(651233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[187, 222, 9, 26, 262, 28, 260],⟨areaIndex (0,1,8),true,(2789/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 24, 229, 231, 12, 38],⟨areaIndex (2,3,7),true,(13589/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 25, 230, 232, 189, 226],⟨areaIndex (3,5,7),false,(324933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[208, 20, 228, 231, 265, 263, 39],⟨areaIndex (0,1,7),true,(117573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 26, 9, 226, 41, 2],⟨areaIndex (2,3,8),true,(6217/50000)⟩⟩,
   .regular ⟨.polynomial 19,[231, 10],⟨areaIndex (2,3,5),true,(27903/40000)⟩⟩, .regular ⟨.polynomial 20,[2, 252, 241],⟨areaIndex (0,1,9),true,(303573/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[261, 10, 237],⟨areaIndex (0,2,4),true,(349459/1000000)⟩⟩, .regular ⟨.polynomial 22,[262, 10, 234],⟨areaIndex (0,2,8),true,(318259/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[253, 13, 235],⟨areaIndex (1,2,8),true,(290707/1000000)⟩⟩, .regular ⟨.polynomial 25,[249, 245, 11],⟨areaIndex (1,3,9),true,(15499/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(15499/50000)⟩, ⟨areaIndex (1,2,8),true,(290707/1000000)⟩, ⟨areaIndex (0,2,8),true,(318259/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(349459/1000000)⟩, ⟨areaIndex (0,1,9),true,(303573/1000000)⟩, ⟨areaIndex (2,3,5),true,(27903/40000)⟩,
   ⟨areaIndex (2,3,8),true,(6217/50000)⟩, ⟨areaIndex (0,1,7),true,(117573/1000000)⟩, ⟨areaIndex (3,5,7),false,(324933/500000)⟩,
   ⟨areaIndex (2,3,7),true,(13589/100000)⟩, ⟨areaIndex (0,1,8),true,(2789/20000)⟩, ⟨areaIndex (1,2,8),false,(651233/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[6, 240, 234],⟨areaIndex (2,3,4),true,(15517/50000)⟩⟩, .regular ⟨.polynomial 37,[235, 17, 230],⟨areaIndex (3,4,7),true,(11349/40000)⟩⟩,
   .regular ⟨.polynomial 27,[235, 18, 35],⟨areaIndex (3,5,7),true,(81939/250000)⟩⟩, .regular ⟨.polynomial 1,[274, 3, 7, 254, 222],⟨areaIndex (0,1,3),true,(223427/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[3, 243, 9, 245, 22],⟨areaIndex (2,3,7),true,(4247/31250)⟩⟩, .regular ⟨.polynomial 28,[10, 21, 0, 238, 13],⟨areaIndex (2,3,8),true,(31087/250000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 3, 257, 245, 204],⟨areaIndex (1,5,7),true,(35699/200000)⟩⟩, .regular ⟨.polynomial 6,[28, 257, 246, 30, 248, 258, 231],⟨areaIndex (4,5,7),true,(85643/500000)⟩⟩,
   .regular ⟨.polynomial 7,[247, 257, 245, 259, 28, 258, 232],⟨areaIndex (5,7,8),true,(137033/1000000)⟩⟩, .regular ⟨.polynomial 31,[35, 249, 242, 12, 270, 30, 26],⟨areaIndex (0,5,8),true,(75491/500000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 249, 8, 29, 260, 31, 208],⟨areaIndex (1,4,7),true,(21193/125000)⟩⟩, .regular ⟨.polynomial 32,[14, 244, 251, 37, 13, 246, 209],⟨areaIndex (0,4,8),true,(102999/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(102999/1000000)⟩, ⟨areaIndex (1,4,7),true,(21193/125000)⟩, ⟨areaIndex (0,5,8),true,(75491/500000)⟩,
   ⟨areaIndex (5,7,8),true,(137033/1000000)⟩, ⟨areaIndex (4,5,7),true,(85643/500000)⟩, ⟨areaIndex (1,5,7),true,(35699/200000)⟩,
   ⟨areaIndex (2,3,8),true,(31087/250000)⟩, ⟨areaIndex (2,3,7),true,(4247/31250)⟩, ⟨areaIndex (0,1,3),true,(223427/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(81939/250000)⟩, ⟨areaIndex (3,4,7),true,(11349/40000)⟩, ⟨areaIndex (2,3,4),true,(15517/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 8,[36, 245, 252, 263, 13, 247, 210],⟨areaIndex (1,4,8),true,(64223/500000)⟩⟩, .regular ⟨.polynomial 35,[274, 1, 247],⟨areaIndex (0,3,4),true,(288999/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[275, 4, 247],⟨areaIndex (0,3,5),true,(168491/500000)⟩⟩, .regular ⟨.polynomial 11,[270, 265, 10],⟨areaIndex (1,2,3),true,(20119/62500)⟩⟩,
   .regular ⟨.polynomial 39,[271, 5, 257],⟨areaIndex (1,2,4),true,(44443/125000)⟩⟩, .regular ⟨.polynomial 12,[266, 4, 251],⟨areaIndex (1,3,4),true,(157223/500000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 258, 252],⟨areaIndex (2,3,4),true,(77587/250000)⟩⟩, .regular ⟨.polynomial 14,[260, 258, 11],⟨areaIndex (2,4,5),true,(178643/500000)⟩⟩,
   .regular ⟨.polynomial 15,[259, 257, 11],⟨areaIndex (2,5,8),true,(323033/1000000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (1,2,5),true,(20119/62500)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,4,5),false,(172413/250000)⟩⟩, .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,4),false,(321357/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(321357/500000)⟩, ⟨areaIndex (2,4,5),false,(172413/250000)⟩, ⟨areaIndex (1,2,5),true,(20119/62500)⟩,
   ⟨areaIndex (2,5,8),true,(323033/1000000)⟩, ⟨areaIndex (2,4,5),true,(178643/500000)⟩, ⟨areaIndex (2,3,4),true,(77587/250000)⟩,
   ⟨areaIndex (1,3,4),true,(157223/500000)⟩, ⟨areaIndex (1,2,4),true,(44443/125000)⟩, ⟨areaIndex (1,2,3),true,(20119/62500)⟩,
   ⟨areaIndex (0,3,5),true,(168491/500000)⟩, ⟨areaIndex (0,3,4),true,(288999/1000000)⟩, ⟨areaIndex (1,4,8),true,(64223/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[250, 260, 281, 289, 285, 18, 255],⟨areaIndex (3,7,8),true,(12217/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[250, 258, 15, 286, 32, 275, 18],⟨areaIndex (1,7,8),true,(104717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[250, 21, 276, 281, 298, 29, 12],⟨areaIndex (0,4,7),true,(81741/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[251, 22, 277, 282, 37, 29, 288],⟨areaIndex (0,7,8),true,(66141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[39, 265, 2, 283, 28, 271, 259],⟨areaIndex (3,7,9),true,(61993/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 263, 269, 23, 253, 252],⟨areaIndex (1,2,8),false,(81403/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[228, 263, 9, 24, 303, 26, 301],⟨areaIndex (0,1,8),true,(34863/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 23, 270, 272, 12, 36],⟨areaIndex (2,3,7),true,(135919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 24, 271, 273, 230, 267],⟨areaIndex (3,5,7),false,(8123/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 24, 8, 266, 38, 1],⟨areaIndex (2,3,8),true,(124367/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[271, 9],⟨areaIndex (2,3,5),true,(348793/500000)⟩⟩, .regular ⟨.polynomial 21,[300, 8, 276],⟨areaIndex (0,2,4),true,(174741/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(174741/500000)⟩, ⟨areaIndex (2,3,5),true,(348793/500000)⟩, ⟨areaIndex (2,3,8),true,(124367/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(8123/12500)⟩, ⟨areaIndex (2,3,7),true,(135919/1000000)⟩, ⟨areaIndex (0,1,8),true,(34863/250000)⟩,
   ⟨areaIndex (1,2,8),false,(81403/125000)⟩, ⟨areaIndex (3,7,9),true,(61993/500000)⟩, ⟨areaIndex (0,7,8),true,(66141/500000)⟩,
   ⟨areaIndex (0,4,7),true,(81741/500000)⟩, ⟨areaIndex (1,7,8),true,(104717/1000000)⟩, ⟨areaIndex (3,7,8),true,(12217/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 22,[301, 8, 273],⟨areaIndex (0,2,8),true,(159141/500000)⟩⟩, .regular ⟨.polynomial 40,[292, 11, 274],⟨areaIndex (1,2,8),true,(290717/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[288, 284, 9],⟨areaIndex (1,3,9),true,(154993/500000)⟩⟩, .regular ⟨.polynomial 26,[5, 279, 273],⟨areaIndex (2,3,4),true,(310367/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[274, 15, 269],⟨areaIndex (3,4,7),true,(35467/125000)⟩⟩, .regular ⟨.polynomial 27,[274, 16, 32],⟨areaIndex (3,5,7),true,(327769/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 281, 7, 283, 19],⟨areaIndex (2,3,7),true,(135923/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 18, 0, 276, 10],⟨areaIndex (2,3,8),true,(124369/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 2, 295, 283, 242],⟨areaIndex (1,5,7),true,(178523/1000000)⟩⟩, .regular ⟨.polynomial 6,[25, 295, 284, 27, 286, 296, 269],⟨areaIndex (4,5,7),true,(85649/500000)⟩⟩,
   .regular ⟨.polynomial 31,[31, 286, 279, 10, 307, 26, 22],⟨areaIndex (0,5,8),true,(151029/1000000)⟩⟩, .regular ⟨.polynomial 38,[29, 286, 6, 25, 297, 27, 245],⟨areaIndex (1,4,7),true,(169577/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(169577/1000000)⟩, ⟨areaIndex (0,5,8),true,(151029/1000000)⟩, ⟨areaIndex (4,5,7),true,(85649/500000)⟩,
   ⟨areaIndex (1,5,7),true,(178523/1000000)⟩, ⟨areaIndex (2,3,8),true,(124369/1000000)⟩, ⟨areaIndex (2,3,7),true,(135923/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(327769/1000000)⟩, ⟨areaIndex (3,4,7),true,(35467/125000)⟩, ⟨areaIndex (2,3,4),true,(310367/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(154993/500000)⟩, ⟨areaIndex (1,2,8),true,(290717/1000000)⟩, ⟨areaIndex (0,2,8),true,(159141/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 32,[12, 281, 288, 33, 11, 283, 246],⟨areaIndex (0,4,8),true,(51511/500000)⟩⟩, .regular ⟨.polynomial 8,[32, 282, 289, 300, 11, 284, 247],⟨areaIndex (1,4,8),true,(128459/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[311, 1, 284],⟨areaIndex (0,3,4),true,(144511/500000)⟩⟩, .regular ⟨.polynomial 36,[312, 4, 284],⟨areaIndex (0,3,5),true,(337029/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[307, 302, 9],⟨areaIndex (1,2,3),true,(321923/1000000)⟩⟩, .regular ⟨.polynomial 39,[308, 5, 294],⟨areaIndex (1,2,4),true,(355577/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[303, 4, 288],⟨areaIndex (1,3,4),true,(314459/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 295, 289],⟨areaIndex (2,3,4),true,(310369/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[297, 295, 10],⟨areaIndex (2,4,5),true,(178649/500000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(321923/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,4,5),false,(689631/1000000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(321351/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(321351/500000)⟩, ⟨areaIndex (2,4,5),false,(689631/1000000)⟩, ⟨areaIndex (1,2,5),true,(321923/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(178649/500000)⟩, ⟨areaIndex (2,3,4),true,(310369/1000000)⟩, ⟨areaIndex (1,3,4),true,(314459/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(355577/1000000)⟩, ⟨areaIndex (1,2,3),true,(321923/1000000)⟩, ⟨areaIndex (0,3,5),true,(337029/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(144511/500000)⟩, ⟨areaIndex (1,4,8),true,(128459/1000000)⟩, ⟨areaIndex (0,4,8),true,(51511/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[286, 296, 317, 325, 321, 16, 291],⟨areaIndex (3,7,8),true,(97739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[286, 294, 14, 322, 68, 311, 16],⟨areaIndex (1,7,8),true,(1309/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[286, 19, 312, 317, 334, 26, 11],⟨areaIndex (0,4,7),true,(5109/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[287, 20, 313, 318, 32, 26, 324],⟨areaIndex (0,7,8),true,(66143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[34, 301, 2, 319, 25, 307, 295],⟨areaIndex (3,7,9),true,(123987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 19, 304, 306, 9, 30],⟨areaIndex (2,3,7),true,(135927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 20, 305, 307, 264, 301],⟨areaIndex (3,5,7),false,(649833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 58, 6, 300, 32, 1],⟨areaIndex (2,3,8),true,(62187/500000)⟩⟩,
   .regular ⟨.polynomial 19,[305, 7],⟨areaIndex (2,3,5),true,(697589/1000000)⟩⟩, .regular ⟨.polynomial 21,[334, 6, 310],⟨areaIndex (0,2,4),true,(21843/62500)⟩⟩,
   .regular ⟨.polynomial 22,[335, 6, 307],⟨areaIndex (0,2,8),true,(159143/500000)⟩⟩, .regular ⟨.polynomial 40,[326, 9, 308],⟨areaIndex (1,2,8),true,(1817/6250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(1817/6250)⟩, ⟨areaIndex (0,2,8),true,(159143/500000)⟩, ⟨areaIndex (0,2,4),true,(21843/62500)⟩,
   ⟨areaIndex (2,3,5),true,(697589/1000000)⟩, ⟨areaIndex (2,3,8),true,(62187/500000)⟩, ⟨areaIndex (3,5,7),false,(649833/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(135927/1000000)⟩, ⟨areaIndex (3,7,9),true,(123987/1000000)⟩, ⟨areaIndex (0,7,8),true,(66143/500000)⟩,
   ⟨areaIndex (0,4,7),true,(5109/31250)⟩, ⟨areaIndex (1,7,8),true,(1309/12500)⟩, ⟨areaIndex (3,7,8),true,(97739/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 25,[322, 318, 7],⟨areaIndex (1,3,9),true,(309987/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 313, 307],⟨areaIndex (2,3,4),true,(155187/500000)⟩⟩,
   .regular ⟨.polynomial 37,[308, 13, 303],⟨areaIndex (3,4,7),true,(283739/1000000)⟩⟩, .regular ⟨.polynomial 27,[308, 14, 66],⟨areaIndex (3,5,7),true,(81943/250000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 315, 7, 317, 17],⟨areaIndex (2,3,7),true,(16991/125000)⟩⟩, .regular ⟨.polynomial 30,[19, 1, 328, 316, 275],⟨areaIndex (1,5,7),true,(178531/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[21, 328, 317, 23, 319, 329, 302],⟨areaIndex (4,5,7),true,(85651/500000)⟩⟩, .regular ⟨.polynomial 31,[27, 319, 312, 9, 340, 22, 19],⟨areaIndex (0,5,8),true,(151041/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 319, 5, 22, 330, 23, 278],⟨areaIndex (1,4,7),true,(169587/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 314, 321, 29, 10, 316, 279],⟨areaIndex (0,4,8),true,(25757/250000)⟩⟩,
   .regular ⟨.polynomial 8,[28, 315, 322, 333, 10, 317, 280],⟨areaIndex (1,4,8),true,(128463/1000000)⟩⟩, .regular ⟨.polynomial 35,[344, 1, 317],⟨areaIndex (0,3,4),true,(72257/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(72257/250000)⟩, ⟨areaIndex (1,4,8),true,(128463/1000000)⟩, ⟨areaIndex (0,4,8),true,(25757/250000)⟩,
   ⟨areaIndex (1,4,7),true,(169587/1000000)⟩, ⟨areaIndex (0,5,8),true,(151041/1000000)⟩, ⟨areaIndex (4,5,7),true,(85651/500000)⟩,
   ⟨areaIndex (1,5,7),true,(178531/1000000)⟩, ⟨areaIndex (2,3,7),true,(16991/125000)⟩, ⟨areaIndex (3,5,7),true,(81943/250000)⟩,
   ⟨areaIndex (3,4,7),true,(283739/1000000)⟩, ⟨areaIndex (2,3,4),true,(155187/500000)⟩, ⟨areaIndex (1,3,9),true,(309987/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 36,[345, 4, 317],⟨areaIndex (0,3,5),true,(337041/1000000)⟩⟩, .regular ⟨.polynomial 39,[340, 4, 326],⟨areaIndex (1,2,4),true,(355587/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[335, 3, 320],⟨areaIndex (1,3,4),true,(314463/1000000)⟩⟩, .regular ⟨.polynomial 14,[328, 326, 8],⟨areaIndex (2,4,5),true,(178651/500000)⟩⟩,
   .regular ⟨.polynomial 18,[14],⟨areaIndex (2,4,5),false,(344813/500000)⟩⟩, .regular ⟨.polynomial 18,[1],⟨areaIndex (2,3,4),false,(321349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[316, 326, 347, 355, 351, 22, 321],⟨areaIndex (3,7,8),true,(4887/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[316, 324, 11, 352, 98, 341, 13],⟨areaIndex (1,7,8),true,(104721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[316, 15, 342, 347, 364, 22, 8],⟨areaIndex (0,4,7),true,(16349/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 14, 332, 334, 19, 24],⟨areaIndex (2,3,7),true,(135929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 15, 333, 335, 292, 329],⟨areaIndex (3,5,7),false,(649831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 86, 4, 328, 26, 1],⟨areaIndex (2,3,8),true,(15547/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(15547/125000)⟩, ⟨areaIndex (3,5,7),false,(649831/1000000)⟩, ⟨areaIndex (2,3,7),true,(135929/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(16349/100000)⟩, ⟨areaIndex (1,7,8),true,(104721/1000000)⟩, ⟨areaIndex (3,7,8),true,(4887/50000)⟩,
   ⟨areaIndex (2,3,4),false,(321349/500000)⟩, ⟨areaIndex (2,4,5),false,(344813/500000)⟩, ⟨areaIndex (2,4,5),true,(178651/500000)⟩,
   ⟨areaIndex (1,3,4),true,(314463/1000000)⟩, ⟨areaIndex (1,2,4),true,(355587/1000000)⟩, ⟨areaIndex (0,3,5),true,(337041/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 19,[333, 5],⟨areaIndex (2,3,5),true,(69759/100000)⟩⟩, .regular ⟨.polynomial 21,[362, 4, 338],⟨areaIndex (0,2,4),true,(34949/100000)⟩⟩,
   .regular ⟨.polynomial 24,[353, 348, 4],⟨areaIndex (1,2,3),true,(321929/1000000)⟩⟩, .regular ⟨.polynomial 40,[354, 7, 336],⟨areaIndex (1,2,8),true,(290721/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 340, 334],⟨areaIndex (2,3,4),true,(38797/125000)⟩⟩, .regular ⟨.polynomial 37,[335, 10, 330],⟨areaIndex (3,4,7),true,(14187/50000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 352, 341, 15, 343, 353, 326],⟨areaIndex (4,5,7),true,(171303/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 343, 336, 5, 364, 15, 13],⟨areaIndex (0,5,8),true,(30209/200000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 337, 344, 355, 4, 339, 302],⟨areaIndex (1,4,8),true,(8029/62500)⟩⟩, .regular ⟨.polynomial 36,[366, 1, 338],⟨areaIndex (0,3,5),true,(67409/200000)⟩⟩,
   .regular ⟨.polynomial 12,[355, 1, 340],⟨areaIndex (1,3,4),true,(9827/31250)⟩⟩, .regular ⟨.polynomial 14,[348, 346, 4],⟨areaIndex (2,4,5),true,(357303/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(357303/1000000)⟩, ⟨areaIndex (1,3,4),true,(9827/31250)⟩, ⟨areaIndex (0,3,5),true,(67409/200000)⟩,
   ⟨areaIndex (1,4,8),true,(8029/62500)⟩, ⟨areaIndex (0,5,8),true,(30209/200000)⟩, ⟨areaIndex (4,5,7),true,(171303/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(14187/50000)⟩, ⟨areaIndex (2,3,4),true,(38797/125000)⟩, ⟨areaIndex (1,2,8),true,(290721/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(321929/1000000)⟩, ⟨areaIndex (0,2,4),true,(34949/100000)⟩, ⟨areaIndex (2,3,5),true,(69759/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 16,[9],⟨areaIndex (1,2,5),true,(321929/1000000)⟩⟩, .regular ⟨.polynomial 18,[8],⟨areaIndex (2,4,5),false,(86203/125000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,4),false,(642697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[1, 8, 350, 352, 10, 14],⟨areaIndex (2,3,7),true,(13593/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[2, 9, 351, 353, 310, 347],⟨areaIndex (3,5,7),false,(64983/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 104, 22, 346, 16, 1],⟨areaIndex (2,3,8),true,(124377/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[369, 364, 2],⟨areaIndex (1,2,3),true,(32193/100000)⟩⟩, .regular ⟨.polynomial 26,[1, 355, 349],⟨areaIndex (2,3,4),true,(310377/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 356, 349, 18, 377, 8, 5],⟨areaIndex (0,5,8),true,(75523/500000)⟩⟩, .regular ⟨.polynomial 38,[10, 356, 15, 8, 367, 9, 315],⟨areaIndex (1,4,7),true,(16959/100000)⟩⟩,
   .regular ⟨.polynomial 36,[379, 1, 351],⟨areaIndex (0,3,5),true,(168523/500000)⟩⟩, .regular ⟨.polynomial 39,[374, 1, 360],⟨areaIndex (1,2,4),true,(35559/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(35559/100000)⟩, ⟨areaIndex (0,3,5),true,(168523/500000)⟩, ⟨areaIndex (1,4,7),true,(16959/100000)⟩,
   ⟨areaIndex (0,5,8),true,(75523/500000)⟩, ⟨areaIndex (2,3,4),true,(310377/1000000)⟩, ⟨areaIndex (1,2,3),true,(32193/100000)⟩,
   ⟨areaIndex (2,3,8),true,(124377/1000000)⟩, ⟨areaIndex (3,5,7),false,(64983/100000)⟩, ⟨areaIndex (2,3,7),true,(13593/100000)⟩,
   ⟨areaIndex (2,3,4),false,(642697/1000000)⟩, ⟨areaIndex (2,4,5),false,(86203/125000)⟩, ⟨areaIndex (1,2,5),true,(321929/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(303573/1000000)⟩, ⟨areaIndex (0,3,5),true,(168523/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(32193/100000)⟩,
   ⟨areaIndex (1,2,4),true,(35559/100000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(290721/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(309987/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(310377/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmStage1
