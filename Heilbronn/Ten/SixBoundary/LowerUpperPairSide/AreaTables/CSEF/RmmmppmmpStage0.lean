module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmmmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120403/1000000),(163687/250000)), ((109411/1000000),(147311/500000)), ((208509/500000),(88177/100000)), ((18881/25000),(907/1000)), ((109411/1000000),(147311/500000)), ((18881/25000),(242597/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((486199/1000000),(211387/250000)), ((64421/500000),(508631/1000000)), ((384541/1000000),(317841/500000)), ((1267/3125),(722101/1000000)), ((336901/500000),(1)), ((12041/100000),(729711/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (3,5,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(448207472049/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(807446211577/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(53636070423/100000000000)⟩,
   ⟨areaIndex (2,3,4),false,(861981549/1000000000)⟩, ⟨areaIndex (1,5,9),false,(944055288753/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(890589/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(147311/500000)⟩, ⟨areaIndex (1,3,5),false,(240863163883/250000000000)⟩, ⟨areaIndex (1,3,4),false,(890589/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(21929406151/25000000000)⟩, ⟨areaIndex (0,1,4),false,(147311/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(29629964621/250000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(18881/25000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(109411/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(18881/25000)⟩,
   ⟨areaIndex (1,3,4),true,(352689/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(36769596847/200000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(33866626407/125000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(53903232991/250000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(109411/1000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (448207472049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (807446211577/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (53636070423/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (861981549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (944055288753/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (890589/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (147311/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (240863163883/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (890589/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (21929406151/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (147311/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (29629964621/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (18881/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (109411/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (18881/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (352689/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (36769596847/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (33866626407/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53903232991/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (109411/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,1,2,4,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 2 3 4 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 2 4 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 8 0 1 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 7 0 2 3 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 7 2 3 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 0 2 3 4

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 1 2 3 4

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 2 3 4 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,3,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,7,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,4,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,9) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 5 0 2 3 4

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 8 1 2 3 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 8 1 3 4 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 8 1 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,1,4,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,7,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,2,4,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,3,4,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,8,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,3,5,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,3,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (3,4,7) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,3,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,3,8,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,3,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,3,4,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 44, 26],⟨areaIndex (0,3,7),false,(691177/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 27, 23],⟨areaIndex (3,4,7),false,(337991/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 19, 14],⟨areaIndex (2,4,8),false,(435447/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 44, 51, 46, 13],⟨areaIndex (0,3,5),true,(173591/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 32, 49, 41, 13],⟨areaIndex (1,2,4),true,(71079/500000)⟩⟩, .regular ⟨.polynomial 5,[51, 26, 50, 30, 8],⟨areaIndex (0,2,8),true,(18083/125000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 25, 0, 32, 8],⟨areaIndex (0,2,7),true,(18177/125000)⟩⟩, .regular ⟨.polynomial 7,[28, 25, 27, 26, 7],⟨areaIndex (2,4,7),true,(163297/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 33, 50, 36, 17],⟨areaIndex (3,4,8),true,(159753/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 34, 51, 36, 18],⟨areaIndex (3,5,8),true,(27057/200000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 26, 51, 42, 16],⟨areaIndex (0,3,5),true,(133877/500000)⟩⟩, .regular ⟨.polynomial 11,[36, 25, 30, 2, 8],⟨areaIndex (3,7,8),true,(46853/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(46853/500000)⟩, ⟨areaIndex (0,3,5),true,(133877/500000)⟩, ⟨areaIndex (3,5,8),true,(27057/200000)⟩,
   ⟨areaIndex (3,4,8),true,(159753/1000000)⟩, ⟨areaIndex (2,4,7),true,(163297/1000000)⟩, ⟨areaIndex (0,2,7),true,(18177/125000)⟩,
   ⟨areaIndex (0,2,8),true,(18083/125000)⟩, ⟨areaIndex (1,2,4),true,(71079/500000)⟩, ⟨areaIndex (0,3,5),true,(173591/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(435447/1000000)⟩, ⟨areaIndex (3,4,7),false,(337991/500000)⟩, ⟨areaIndex (0,3,7),false,(691177/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 25, 41, 32, 17],⟨areaIndex (2,7,9),true,(20321/200000)⟩⟩, .regular ⟨.polynomial 13,[27, 59, 1, 58, 4, 6, 11],⟨areaIndex (0,2,8),true,(159733/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 56, 28, 60, 33, 57, 13],⟨areaIndex (2,4,8),true,(75903/500000)⟩⟩, .regular ⟨.polynomial 15,[44, 1, 54, 50, 62, 34, 15],⟨areaIndex (0,1,7),true,(11033/100000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 30, 41, 56, 58, 8, 14],⟨areaIndex (0,2,8),true,(6057/31250)⟩⟩, .regular ⟨.polynomial 17,[44, 31, 7, 9, 42, 32, 15],⟨areaIndex (2,5,8),true,(174969/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 32, 61, 37, 63, 6, 21],⟨areaIndex (0,7,8),true,(63773/500000)⟩⟩, .regular ⟨.polynomial 19,[56, 33, 52, 38, 14, 7, 22],⟨areaIndex (1,7,8),true,(121659/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[36, 39, 43, 8, 47, 34, 23],⟨areaIndex (5,7,8),true,(104401/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 60, 50],⟨areaIndex (0,1,9),true,(29633/100000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 48, 14],⟨areaIndex (3,4,7),false,(121137/200000)⟩⟩, .regular ⟨.polynomial 23,[49, 42, 11],⟨areaIndex (2,3,8),true,(139853/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(139853/500000)⟩, ⟨areaIndex (3,4,7),false,(121137/200000)⟩, ⟨areaIndex (0,1,9),true,(29633/100000)⟩,
   ⟨areaIndex (5,7,8),true,(104401/1000000)⟩, ⟨areaIndex (1,7,8),true,(121659/1000000)⟩, ⟨areaIndex (0,7,8),true,(63773/500000)⟩,
   ⟨areaIndex (2,5,8),true,(174969/1000000)⟩, ⟨areaIndex (0,2,8),true,(6057/31250)⟩, ⟨areaIndex (0,1,7),true,(11033/100000)⟩,
   ⟨areaIndex (2,4,8),true,(75903/500000)⟩, ⟨areaIndex (0,2,8),true,(159733/1000000)⟩, ⟨areaIndex (2,7,9),true,(20321/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[43, 11, 35],⟨areaIndex (2,8,9),true,(57521/200000)⟩⟩, .regular ⟨.polynomial 25,[16, 13, 39],⟨areaIndex (3,4,7),true,(346459/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[63],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 27,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[56],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[38, 5, 71, 12, 72, 57],⟨areaIndex (3,4,8),true,(159971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[39, 6, 72, 13, 19, 57],⟨areaIndex (3,5,8),true,(165451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[40, 7, 73, 14, 72, 54, 47],⟨areaIndex (4,5,8),true,(19141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[35, 6, 24, 58, 78, 77],⟨areaIndex (0,2,7),true,(9671/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[36, 7, 25, 59, 42, 76],⟨areaIndex (0,3,7),false,(587131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[6, 3, 16, 10, 37, 57],⟨areaIndex (2,4,8),false,(40237/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[37, 23, 54, 61, 62, 17],⟨areaIndex (2,5,7),true,(161289/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(161289/1000000)⟩, ⟨areaIndex (2,4,8),false,(40237/100000)⟩, ⟨areaIndex (0,3,7),false,(587131/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(9671/62500)⟩, ⟨areaIndex (4,5,8),true,(19141/200000)⟩, ⟨areaIndex (3,5,8),true,(165451/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(159971/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(346459/1000000)⟩, ⟨areaIndex (2,8,9),true,(57521/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,1, false⟩,[37, 48, 11, 21, 87, 85, 14],⟨areaIndex (0,1,8),true,(137073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[37, 48, 24, 56, 88, 0, 15],⟨areaIndex (0,1,7),true,(7259/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[38, 49, 25, 57, 23, 58],⟨areaIndex (2,4,7),true,(178413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[16, 53, 27, 9, 85, 84, 6],⟨areaIndex (0,2,8),true,(49391/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[17, 54, 28, 10, 68, 1],⟨areaIndex (2,4,8),true,(76841/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[18, 55, 29, 11, 68, 64, 5],⟨areaIndex (2,5,8),true,(227581/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 61],⟨areaIndex (0,2,3),true,(181849/250000)⟩⟩, .regular ⟨.polynomial 30,[23, 57],⟨areaIndex (1,4,9),true,(721509/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 83, 73],⟨areaIndex (0,1,9),true,(16559/50000)⟩⟩, .regular ⟨.polynomial 32,[93, 1, 0, 75, 49],⟨areaIndex (0,1,4),true,(54729/500000)⟩⟩,
   .regular ⟨.polynomial 33,[83, 69, 19, 74, 18],⟨areaIndex (1,2,4),true,(249937/1000000)⟩⟩, .regular ⟨.polynomial 34,[84, 5, 20, 23, 19],⟨areaIndex (1,2,8),true,(31209/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(31209/200000)⟩, ⟨areaIndex (1,2,4),true,(249937/1000000)⟩, ⟨areaIndex (0,1,4),true,(54729/500000)⟩,
   ⟨areaIndex (0,1,9),true,(16559/50000)⟩, ⟨areaIndex (1,4,9),true,(721509/1000000)⟩, ⟨areaIndex (0,2,3),true,(181849/250000)⟩,
   ⟨areaIndex (2,5,8),true,(227581/1000000)⟩, ⟨areaIndex (2,4,8),true,(76841/500000)⟩, ⟨areaIndex (0,2,8),true,(49391/200000)⟩,
   ⟨areaIndex (2,4,7),true,(178413/1000000)⟩, ⟨areaIndex (0,1,7),true,(7259/50000)⟩, ⟨areaIndex (0,1,8),true,(137073/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 7,[7, 35, 68, 67, 48],⟨areaIndex (2,4,7),true,(89419/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 65, 38, 77, 21],⟨areaIndex (0,3,4),true,(139729/500000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 26, 92, 78, 59],⟨areaIndex (3,4,8),true,(16269/100000)⟩⟩, .regular ⟨.polynomial 36,[99, 78, 40, 24, 58],⟨areaIndex (0,2,5),true,(75219/500000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 68, 93, 79, 23],⟨areaIndex (0,3,5),true,(55051/200000)⟩⟩, .regular ⟨.polynomial 11,[29, 67, 72, 2, 18],⟨areaIndex (3,7,8),true,(102251/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 96, 68, 11, 73, 4, 20],⟨areaIndex (2,4,8),true,(18781/100000)⟩⟩, .regular ⟨.polynomial 38,[12, 85, 83, 103, 5, 28, 62],⟨areaIndex (0,2,4),true,(5763/25000)⟩⟩,
   .regular ⟨.polynomial 15,[85, 16, 95, 8, 11, 75, 56],⟨areaIndex (0,1,7),true,(152337/1000000)⟩⟩, .regular ⟨.polynomial 18,[14, 71, 7, 76, 1, 3, 60],⟨areaIndex (0,7,8),true,(5439/40000)⟩⟩,
   .regular ⟨.polynomial 39,[95, 37, 90, 77, 31, 4, 30],⟨areaIndex (1,7,8),true,(70503/500000)⟩⟩, .regular ⟨.polynomial 40,[75, 0, 89, 5, 91, 73, 67],⟨areaIndex (5,7,8),true,(13269/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(13269/125000)⟩, ⟨areaIndex (1,7,8),true,(70503/500000)⟩, ⟨areaIndex (0,7,8),true,(5439/40000)⟩,
   ⟨areaIndex (0,1,7),true,(152337/1000000)⟩, ⟨areaIndex (0,2,4),true,(5763/25000)⟩, ⟨areaIndex (2,4,8),true,(18781/100000)⟩,
   ⟨areaIndex (3,7,8),true,(102251/1000000)⟩, ⟨areaIndex (0,3,5),true,(55051/200000)⟩, ⟨areaIndex (0,2,5),true,(75219/500000)⟩,
   ⟨areaIndex (3,4,8),true,(16269/100000)⟩, ⟨areaIndex (0,3,4),true,(139729/500000)⟩, ⟨areaIndex (2,4,7),true,(89419/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[3, 99, 89],⟨areaIndex (0,1,9),true,(338337/1000000)⟩⟩, .regular ⟨.polynomial 22,[64, 87, 12],⟨areaIndex (3,4,7),false,(9221/15625)⟩⟩,
   .regular ⟨.polynomial 23,[88, 81, 8],⟨areaIndex (2,3,8),true,(288251/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 9, 77],⟨areaIndex (3,4,7),true,(357941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[73, 1, 106, 24, 14, 92],⟨areaIndex (3,4,8),true,(41353/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[74, 2, 107, 25, 12, 92],⟨areaIndex (3,5,8),true,(42631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[69, 2, 17, 92, 75, 16],⟨areaIndex (0,3,7),false,(142599/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[70, 2, 12, 4, 70],⟨areaIndex (2,3,8),false,(12719/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[40, 2, 26, 5, 71, 91],⟨areaIndex (2,4,8),false,(48539/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[1, 15, 88, 95, 26, 29],⟨areaIndex (0,2,7),true,(44527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 16, 89, 96, 97, 28],⟨areaIndex (2,5,7),true,(179657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,1, false⟩,[72, 83, 46, 16, 122, 25, 10],⟨areaIndex (0,1,8),true,(77963/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(77963/500000)⟩, ⟨areaIndex (2,5,7),true,(179657/1000000)⟩, ⟨areaIndex (0,2,7),true,(44527/250000)⟩,
   ⟨areaIndex (2,4,8),false,(48539/125000)⟩, ⟨areaIndex (2,3,8),false,(12719/25000)⟩, ⟨areaIndex (0,3,7),false,(142599/250000)⟩,
   ⟨areaIndex (3,5,8),true,(42631/250000)⟩, ⟨areaIndex (3,4,8),true,(41353/250000)⟩, ⟨areaIndex (3,4,7),true,(357941/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(288251/1000000)⟩, ⟨areaIndex (3,4,7),false,(9221/15625)⟩, ⟨areaIndex (0,1,9),true,(338337/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[72, 83, 59, 91, 123, 0, 11],⟨areaIndex (0,1,7),true,(15817/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[73, 84, 60, 92, 18, 93],⟨areaIndex (2,4,7),true,(7463/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[12, 88, 20, 9, 31, 18, 4],⟨areaIndex (0,2,8),true,(219/800)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[13, 89, 21, 10, 102, 98, 4],⟨areaIndex (2,5,8),true,(47199/200000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 95],⟨areaIndex (0,2,3),true,(29433/40000)⟩⟩, .regular ⟨.polynomial 30,[18, 91],⟨areaIndex (1,4,9),true,(92607/125000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 117, 107],⟨areaIndex (0,1,9),true,(34417/100000)⟩⟩, .regular ⟨.polynomial 1,[82, 105, 5],⟨areaIndex (3,4,7),false,(582407/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[117, 4, 53, 17, 52],⟨areaIndex (1,2,8),true,(80631/500000)⟩⟩, .regular ⟨.polynomial 35,[4, 97, 28, 109, 53],⟨areaIndex (0,3,4),true,(143031/500000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 19, 124, 110, 91],⟨areaIndex (3,4,8),true,(83791/500000)⟩⟩, .regular ⟨.polynomial 36,[131, 110, 30, 56, 90],⟨areaIndex (0,2,5),true,(15261/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(15261/100000)⟩, ⟨areaIndex (3,4,8),true,(83791/500000)⟩, ⟨areaIndex (0,3,4),true,(143031/500000)⟩,
   ⟨areaIndex (1,2,8),true,(80631/500000)⟩, ⟨areaIndex (3,4,7),false,(582407/1000000)⟩, ⟨areaIndex (0,1,9),true,(34417/100000)⟩,
   ⟨areaIndex (1,4,9),true,(92607/125000)⟩, ⟨areaIndex (0,2,3),true,(29433/40000)⟩, ⟨areaIndex (2,5,8),true,(47199/200000)⟩,
   ⟨areaIndex (0,2,8),true,(219/800)⟩, ⟨areaIndex (2,4,7),true,(7463/40000)⟩, ⟨areaIndex (0,1,7),true,(15817/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 37,[0, 100, 125, 111, 55],⟨areaIndex (0,3,5),true,(55183/200000)⟩⟩, .regular ⟨.polynomial 11,[22, 99, 104, 2, 16],⟨areaIndex (3,7,8),true,(109171/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 128, 100, 9, 105, 4, 19],⟨areaIndex (2,4,8),true,(197033/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 117, 115, 135, 5, 60, 94],⟨areaIndex (0,2,4),true,(23339/100000)⟩⟩,
   .regular ⟨.polynomial 15,[117, 13, 127, 7, 9, 107, 88],⟨areaIndex (0,1,7),true,(80837/500000)⟩⟩, .regular ⟨.polynomial 41,[126, 57, 121, 2, 62, 6, 61],⟨areaIndex (1,4,8),true,(122527/500000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 104, 8, 109, 2, 4, 93],⟨areaIndex (0,7,8),true,(139811/1000000)⟩⟩, .regular ⟨.polynomial 39,[128, 31, 123, 110, 64, 5, 63],⟨areaIndex (1,7,8),true,(71837/500000)⟩⟩,
   .regular ⟨.polynomial 40,[108, 0, 122, 6, 124, 106, 100],⟨areaIndex (5,7,8),true,(107281/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 132, 122],⟨areaIndex (0,1,9),true,(173837/500000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 123, 105],⟨areaIndex (1,8,9),true,(164837/500000)⟩⟩, .regular ⟨.polynomial 23,[121, 114, 9],⟨areaIndex (2,3,8),true,(295171/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(295171/1000000)⟩, ⟨areaIndex (1,8,9),true,(164837/500000)⟩, ⟨areaIndex (0,1,9),true,(173837/500000)⟩,
   ⟨areaIndex (5,7,8),true,(107281/1000000)⟩, ⟨areaIndex (1,7,8),true,(71837/500000)⟩, ⟨areaIndex (0,7,8),true,(139811/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(122527/500000)⟩, ⟨areaIndex (0,1,7),true,(80837/500000)⟩, ⟨areaIndex (0,2,4),true,(23339/100000)⟩,
   ⟨areaIndex (2,4,8),true,(197033/1000000)⟩, ⟨areaIndex (3,7,8),true,(109171/1000000)⟩, ⟨areaIndex (0,3,5),true,(55183/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[13, 10, 110],⟨areaIndex (3,4,7),true,(369753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[106, 1, 139, 22, 15, 125],⟨areaIndex (3,4,8),true,(169839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[107, 2, 140, 23, 13, 125],⟨areaIndex (3,5,8),true,(172917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[104, 111, 4, 9, 104],⟨areaIndex (1,4,8),false,(93583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[103, 3, 26, 126, 109, 18],⟨areaIndex (0,3,7),false,(56181/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[104, 3, 14, 5, 104],⟨areaIndex (2,3,8),false,(49511/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[74, 3, 26, 6, 105, 125],⟨areaIndex (2,4,8),false,(378557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[1, 17, 122, 129, 26, 28],⟨areaIndex (0,2,7),true,(37927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 18, 123, 130, 131, 28],⟨areaIndex (2,5,7),true,(18619/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[105, 116, 92, 124, 58, 15, 27],⟨areaIndex (1,4,7),true,(174471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[106, 117, 93, 125, 19, 126],⟨areaIndex (2,4,7),true,(94333/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[27, 121, 21, 9, 30, 19, 3],⟨areaIndex (0,2,8),true,(285053/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(285053/1000000)⟩, ⟨areaIndex (2,4,7),true,(94333/500000)⟩, ⟨areaIndex (1,4,7),true,(174471/500000)⟩,
   ⟨areaIndex (2,5,7),true,(18619/100000)⟩, ⟨areaIndex (0,2,7),true,(37927/200000)⟩, ⟨areaIndex (2,4,8),false,(378557/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(49511/100000)⟩, ⟨areaIndex (0,3,7),false,(56181/100000)⟩, ⟨areaIndex (1,4,8),false,(93583/200000)⟩,
   ⟨areaIndex (3,5,8),true,(172917/1000000)⟩, ⟨areaIndex (3,4,8),true,(169839/1000000)⟩, ⟨areaIndex (3,4,7),true,(369753/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[28, 122, 22, 10, 135, 131, 3],⟨areaIndex (2,5,8),true,(119963/500000)⟩⟩, .regular ⟨.polynomial 29,[18, 128],⟨areaIndex (0,2,3),true,(739661/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 124],⟨areaIndex (1,4,9),true,(185881/250000)⟩⟩, .regular ⟨.polynomial 1,[114, 137, 4],⟨areaIndex (3,4,7),false,(145079/250000)⟩⟩,
   .regular ⟨.polynomial 34,[149, 3, 85, 16, 84],⟨areaIndex (1,2,8),true,(164599/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 129, 28, 141, 85],⟨areaIndex (0,3,4),true,(3587/12500)⟩⟩,
   .regular ⟨.polynomial 8,[0, 18, 156, 142, 123],⟨areaIndex (3,4,8),true,(170141/1000000)⟩⟩, .regular ⟨.polynomial 36,[163, 142, 30, 88, 122],⟨areaIndex (0,2,5),true,(76401/500000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 132, 157, 143, 87],⟨areaIndex (0,3,5),true,(275973/1000000)⟩⟩, .regular ⟨.polynomial 43,[25, 129, 22, 131, 17],⟨areaIndex (7,8,9),true,(94079/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[22, 132, 137, 3, 15],⟨areaIndex (3,7,8),true,(114313/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 161, 133, 9, 138, 5, 18],⟨areaIndex (2,4,8),true,(100587/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(100587/500000)⟩, ⟨areaIndex (3,7,8),true,(114313/1000000)⟩, ⟨areaIndex (7,8,9),true,(94079/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(275973/1000000)⟩, ⟨areaIndex (0,2,5),true,(76401/500000)⟩, ⟨areaIndex (3,4,8),true,(170141/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(3587/12500)⟩, ⟨areaIndex (1,2,8),true,(164599/1000000)⟩, ⟨areaIndex (3,4,7),false,(145079/250000)⟩,
   ⟨areaIndex (1,4,9),true,(185881/250000)⟩, ⟨areaIndex (0,2,3),true,(739661/1000000)⟩, ⟨areaIndex (2,5,8),true,(119963/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[10, 150, 148, 168, 6, 93, 127],⟨areaIndex (0,2,4),true,(117043/500000)⟩⟩, .regular ⟨.polynomial 15,[150, 13, 160, 8, 27, 140, 121],⟨areaIndex (0,1,7),true,(165439/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[159, 90, 154, 2, 95, 7, 94],⟨areaIndex (1,4,8),true,(249289/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 137, 9, 142, 2, 4, 126],⟨areaIndex (0,7,8),true,(70903/500000)⟩⟩,
   .regular ⟨.polynomial 39,[161, 31, 156, 143, 97, 5, 96],⟨areaIndex (1,7,8),true,(145603/1000000)⟩⟩, .regular ⟨.polynomial 40,[141, 0, 155, 6, 157, 139, 133],⟨areaIndex (5,7,8),true,(54057/500000)⟩⟩,
   .regular ⟨.polynomial 44,[136, 32, 131],⟨areaIndex (0,4,9),false,(837537/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 166, 156],⟨areaIndex (0,1,9),true,(351439/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 157, 10],⟨areaIndex (1,8,9),true,(166341/500000)⟩⟩, .regular ⟨.polynomial 23,[155, 148, 10],⟨areaIndex (2,3,8),true,(300313/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 11, 144],⟨areaIndex (3,4,7),true,(188727/500000)⟩⟩, .regular ⟨.polynomial 45,[145, 143, 13],⟨areaIndex (4,7,9),true,(280079/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(280079/1000000)⟩, ⟨areaIndex (3,4,7),true,(188727/500000)⟩, ⟨areaIndex (2,3,8),true,(300313/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(166341/500000)⟩, ⟨areaIndex (0,1,9),true,(351439/1000000)⟩, ⟨areaIndex (0,4,9),false,(837537/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(54057/500000)⟩, ⟨areaIndex (1,7,8),true,(145603/1000000)⟩, ⟨areaIndex (0,7,8),true,(70903/500000)⟩,
   ⟨areaIndex (1,4,8),true,(249289/1000000)⟩, ⟨areaIndex (0,1,7),true,(165439/1000000)⟩, ⟨areaIndex (0,2,4),true,(117043/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[141, 2, 174, 24, 141],⟨areaIndex (0,2,8),false,(60483/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[142, 3, 175, 25, 19, 161],⟨areaIndex (3,4,8),true,(171823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[143, 4, 176, 26, 17, 161],⟨areaIndex (3,5,8),true,(34911/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[140, 3, 164, 29, 169, 155],⟨areaIndex (2,7,9),true,(50859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, false⟩,[141, 148, 7, 13, 146, 9],⟨areaIndex (0,4,8),false,(467979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[142, 149, 8, 14, 142],⟨areaIndex (1,4,8),false,(464907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[141, 7, 31, 164, 147, 24],⟨areaIndex (0,3,7),false,(111917/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[142, 5, 19, 9, 142],⟨areaIndex (2,3,8),false,(97797/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[143, 6, 20, 10, 143],⟨areaIndex (3,4,8),false,(72099/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[113, 6, 32, 11, 144, 164],⟨areaIndex (2,4,8),false,(371441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 23, 161, 168, 32, 34],⟨areaIndex (0,2,7),true,(19489/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 24, 162, 169, 170, 34],⟨areaIndex (2,5,7),true,(18927/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(18927/100000)⟩, ⟨areaIndex (0,2,7),true,(19489/100000)⟩, ⟨areaIndex (2,4,8),false,(371441/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(72099/200000)⟩, ⟨areaIndex (2,3,8),false,(97797/200000)⟩, ⟨areaIndex (0,3,7),false,(111917/200000)⟩,
   ⟨areaIndex (1,4,8),false,(464907/1000000)⟩, ⟨areaIndex (0,4,8),false,(467979/1000000)⟩, ⟨areaIndex (2,7,9),true,(50859/500000)⟩,
   ⟨areaIndex (3,5,8),true,(34911/200000)⟩, ⟨areaIndex (3,4,8),true,(171823/1000000)⟩, ⟨areaIndex (0,2,8),false,(60483/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[144, 26, 8, 163, 97, 21, 33],⟨areaIndex (1,4,7),true,(14079/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[145, 27, 9, 164, 25, 165],⟨areaIndex (2,4,7),true,(37931/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[34, 160, 27, 12, 36, 25, 3],⟨areaIndex (0,2,8),true,(144957/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[35, 161, 28, 13, 174, 170, 3],⟨areaIndex (2,5,8),true,(241507/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 167],⟨areaIndex (0,2,3),true,(92707/125000)⟩⟩, .regular ⟨.polynomial 30,[24, 163],⟨areaIndex (1,4,9),true,(745453/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[153, 176, 4],⟨areaIndex (3,4,7),false,(579327/1000000)⟩⟩, .regular ⟨.polynomial 34,[188, 3, 124, 21, 123],⟨areaIndex (1,2,8),true,(166667/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 168, 35, 180, 124],⟨areaIndex (0,3,4),true,(287209/1000000)⟩⟩, .regular ⟨.polynomial 8,[0, 23, 195, 181, 162],⟨areaIndex (3,4,8),true,(171909/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[202, 181, 37, 127, 161],⟨areaIndex (0,2,5),true,(76409/500000)⟩⟩, .regular ⟨.polynomial 37,[0, 171, 196, 182, 126],⟨areaIndex (0,3,5),true,(137989/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(137989/500000)⟩, ⟨areaIndex (0,2,5),true,(76409/500000)⟩, ⟨areaIndex (3,4,8),true,(171909/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(287209/1000000)⟩, ⟨areaIndex (1,2,8),true,(166667/1000000)⟩, ⟨areaIndex (3,4,7),false,(579327/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(745453/1000000)⟩, ⟨areaIndex (0,2,3),true,(92707/125000)⟩, ⟨areaIndex (2,5,8),true,(241507/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(144957/500000)⟩, ⟨areaIndex (2,4,7),true,(37931/200000)⟩, ⟨areaIndex (1,4,7),true,(14079/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 43,[31, 168, 27, 170, 18],⟨areaIndex (7,8,9),true,(23919/250000)⟩⟩, .regular ⟨.polynomial 11,[27, 171, 176, 3, 15],⟨areaIndex (3,7,8),true,(118233/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 200, 172, 9, 177, 5, 19],⟨areaIndex (2,4,8),true,(202511/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 189, 187, 207, 6, 132, 166],⟨areaIndex (0,2,4),true,(14649/62500)⟩⟩,
   .regular ⟨.polynomial 15,[189, 13, 199, 8, 32, 179, 160],⟨areaIndex (0,1,7),true,(83829/500000)⟩⟩, .regular ⟨.polynomial 41,[198, 129, 193, 2, 134, 7, 133],⟨areaIndex (1,4,8),true,(125473/500000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 176, 9, 181, 2, 4, 165],⟨areaIndex (0,7,8),true,(71577/500000)⟩⟩, .regular ⟨.polynomial 39,[200, 37, 195, 182, 136, 5, 135],⟨areaIndex (1,7,8),true,(29413/200000)⟩⟩,
   .regular ⟨.polynomial 40,[180, 0, 194, 6, 196, 178, 172],⟨areaIndex (5,7,8),true,(27187/250000)⟩⟩, .regular ⟨.polynomial 21,[4, 204, 194],⟨areaIndex (0,1,9),true,(176829/500000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 29, 7],⟨areaIndex (0,2,4),false,(187333/250000)⟩⟩, .regular ⟨.polynomial 47,[209, 30, 26],⟨areaIndex (0,3,4),false,(367737/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(367737/500000)⟩, ⟨areaIndex (0,2,4),false,(187333/250000)⟩, ⟨areaIndex (0,1,9),true,(176829/500000)⟩,
   ⟨areaIndex (5,7,8),true,(27187/250000)⟩, ⟨areaIndex (1,7,8),true,(29413/200000)⟩, ⟨areaIndex (0,7,8),true,(71577/500000)⟩,
   ⟨areaIndex (1,4,8),true,(125473/500000)⟩, ⟨areaIndex (0,1,7),true,(83829/500000)⟩, ⟨areaIndex (0,2,4),true,(14649/62500)⟩,
   ⟨areaIndex (2,4,8),true,(202511/1000000)⟩, ⟨areaIndex (3,7,8),true,(118233/1000000)⟩, ⟨areaIndex (7,8,9),true,(23919/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[194, 187, 10],⟨areaIndex (2,3,8),true,(304233/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 11, 183],⟨areaIndex (3,4,7),true,(191571/500000)⟩⟩,
   .regular ⟨.polynomial 45,[184, 182, 13],⟨areaIndex (4,7,9),true,(70419/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[180, 2, 213, 24, 180],⟨areaIndex (0,2,8),false,(59993/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[181, 3, 214, 25, 19, 200],⟨areaIndex (3,4,8),true,(21649/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[182, 4, 215, 26, 17, 200],⟨areaIndex (3,5,8),true,(17579/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[179, 3, 203, 29, 208, 194],⟨areaIndex (2,7,9),true,(20377/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[178, 5, 29, 201, 184, 22],⟨areaIndex (0,3,7),false,(69819/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[179, 3, 17, 7, 179],⟨areaIndex (2,3,8),false,(486279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[180, 4, 18, 8, 180],⟨areaIndex (3,4,8),false,(177619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[181, 5, 19, 9, 150, 194],⟨areaIndex (3,5,8),false,(340967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, false⟩,[151, 5, 31, 10, 12, 11, 220],⟨areaIndex (0,4,8),false,(463101/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(463101/1000000)⟩, ⟨areaIndex (3,5,8),false,(340967/1000000)⟩, ⟨areaIndex (3,4,8),false,(177619/500000)⟩,
   ⟨areaIndex (2,3,8),false,(486279/1000000)⟩, ⟨areaIndex (0,3,7),false,(69819/125000)⟩, ⟨areaIndex (2,7,9),true,(20377/200000)⟩,
   ⟨areaIndex (3,5,8),true,(17579/100000)⟩, ⟨areaIndex (3,4,8),true,(21649/125000)⟩, ⟨areaIndex (0,2,8),false,(59993/125000)⟩,
   ⟨areaIndex (4,7,9),true,(70419/250000)⟩, ⟨areaIndex (3,4,7),true,(191571/500000)⟩, ⟨areaIndex (2,3,8),true,(304233/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[152, 6, 32, 11, 183, 203],⟨areaIndex (2,4,8),false,(36603/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[4, 23, 200, 207, 32, 34],⟨areaIndex (0,2,7),true,(39457/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[5, 24, 201, 208, 209, 34],⟨areaIndex (2,5,7),true,(95313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[183, 26, 8, 202, 136, 21, 33],⟨areaIndex (1,4,7),true,(176491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[184, 27, 9, 203, 25, 204],⟨areaIndex (2,4,7),true,(95017/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[34, 199, 27, 12, 36, 25, 3],⟨areaIndex (0,2,8),true,(73061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[35, 200, 28, 13, 213, 209, 3],⟨areaIndex (2,5,8),true,(242289/1000000)⟩⟩, .regular ⟨.polynomial 29,[24, 206],⟨areaIndex (0,2,3),true,(185751/250000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 202],⟨areaIndex (1,4,9),true,(149383/200000)⟩⟩, .regular ⟨.polynomial 1,[192, 215, 4],⟨areaIndex (3,4,7),false,(144737/250000)⟩⟩,
   .regular ⟨.polynomial 48,[209, 15, 33],⟨areaIndex (2,8,9),true,(290561/1000000)⟩⟩, .regular ⟨.polynomial 34,[228, 4, 164, 22, 163],⟨areaIndex (1,2,8),true,(84057/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(84057/500000)⟩, ⟨areaIndex (2,8,9),true,(290561/1000000)⟩, ⟨areaIndex (3,4,7),false,(144737/250000)⟩,
   ⟨areaIndex (1,4,9),true,(149383/200000)⟩, ⟨areaIndex (0,2,3),true,(185751/250000)⟩, ⟨areaIndex (2,5,8),true,(242289/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(73061/250000)⟩, ⟨areaIndex (2,4,7),true,(95017/500000)⟩, ⟨areaIndex (1,4,7),true,(176491/500000)⟩,
   ⟨areaIndex (2,5,7),true,(95313/500000)⟩, ⟨areaIndex (0,2,7),true,(39457/200000)⟩, ⟨areaIndex (2,4,8),false,(36603/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[4, 208, 36, 220, 164],⟨areaIndex (0,3,4),true,(287351/1000000)⟩⟩, .regular ⟨.polynomial 8,[0, 24, 235, 221, 202],⟨areaIndex (3,4,8),true,(173241/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[242, 221, 38, 167, 201],⟨areaIndex (0,2,5),true,(7641/50000)⟩⟩, .regular ⟨.polynomial 37,[0, 211, 236, 222, 166],⟨areaIndex (0,3,5),true,(275979/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[24, 17, 238, 9, 27],⟨areaIndex (0,5,8),false,(46383/100000)⟩⟩, .regular ⟨.polynomial 11,[28, 211, 216, 3, 16],⟨areaIndex (3,7,8),true,(24263/200000)⟩⟩,
   .regular ⟨.polynomial 50,[217, 210, 7, 212, 17],⟨areaIndex (7,8,9),true,(48727/500000)⟩⟩, .regular ⟨.polynomial 14,[14, 241, 213, 11, 218, 6, 23],⟨areaIndex (2,4,8),true,(203197/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 230, 228, 248, 7, 173, 207],⟨areaIndex (0,2,4),true,(117289/500000)⟩⟩, .regular ⟨.polynomial 15,[230, 15, 240, 9, 35, 220, 201],⟨areaIndex (0,1,7),true,(84451/500000)⟩⟩,
   .regular ⟨.polynomial 41,[239, 170, 234, 2, 175, 8, 174],⟨areaIndex (1,4,8),true,(251927/1000000)⟩⟩, .regular ⟨.polynomial 18,[15, 217, 10, 222, 2, 5, 206],⟨areaIndex (0,7,8),true,(7209/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(7209/50000)⟩, ⟨areaIndex (1,4,8),true,(251927/1000000)⟩, ⟨areaIndex (0,1,7),true,(84451/500000)⟩,
   ⟨areaIndex (0,2,4),true,(117289/500000)⟩, ⟨areaIndex (2,4,8),true,(203197/1000000)⟩, ⟨areaIndex (7,8,9),true,(48727/500000)⟩,
   ⟨areaIndex (3,7,8),true,(24263/200000)⟩, ⟨areaIndex (0,5,8),false,(46383/100000)⟩, ⟨areaIndex (0,3,5),true,(275979/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(7641/50000)⟩, ⟨areaIndex (3,4,8),true,(173241/1000000)⟩, ⟨areaIndex (0,3,4),true,(287351/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 39,[241, 39, 236, 223, 177, 6, 176],⟨areaIndex (1,7,8),true,(9263/62500)⟩⟩, .regular ⟨.polynomial 40,[221, 0, 235, 7, 237, 219, 213],⟨areaIndex (5,7,8),true,(54623/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 245, 235],⟨areaIndex (0,1,9),true,(177451/500000)⟩⟩, .regular ⟨.polynomial 47,[249, 27, 29],⟨areaIndex (0,3,4),false,(725339/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[250, 11, 29],⟨areaIndex (0,3,5),false,(711797/1000000)⟩⟩, .regular ⟨.polynomial 23,[235, 228, 11],⟨areaIndex (2,3,8),true,(61463/200000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 12, 224],⟨areaIndex (3,4,7),true,(96889/250000)⟩⟩, .regular ⟨.polynomial 45,[225, 223, 12],⟨areaIndex (4,7,9),true,(141727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[221, 2, 254, 26, 221],⟨areaIndex (0,2,8),false,(238431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[222, 3, 255, 27, 20, 241],⟨areaIndex (3,4,8),true,(174251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[223, 4, 256, 28, 18, 241],⟨areaIndex (3,5,8),true,(4419/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[220, 3, 244, 31, 249, 235],⟨areaIndex (2,7,9),true,(10207/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(10207/100000)⟩, ⟨areaIndex (3,5,8),true,(4419/25000)⟩, ⟨areaIndex (3,4,8),true,(174251/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(238431/500000)⟩, ⟨areaIndex (4,7,9),true,(141727/500000)⟩, ⟨areaIndex (3,4,7),true,(96889/250000)⟩,
   ⟨areaIndex (2,3,8),true,(61463/200000)⟩, ⟨areaIndex (0,3,5),false,(711797/1000000)⟩, ⟨areaIndex (0,3,4),false,(725339/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(177451/500000)⟩, ⟨areaIndex (5,7,8),true,(54623/500000)⟩, ⟨areaIndex (1,7,8),true,(9263/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[219, 5, 31, 242, 225, 23],⟨areaIndex (0,3,7),false,(558151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[220, 3, 17, 7, 220],⟨areaIndex (2,3,8),false,(242267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[221, 4, 18, 8, 190, 234],⟨areaIndex (3,5,8),false,(33667/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[191, 4, 32, 9, 222, 242],⟨areaIndex (2,4,8),false,(22611/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 22, 239, 246, 32, 34],⟨areaIndex (0,2,7),true,(99351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 23, 240, 247, 248, 34],⟨areaIndex (2,5,7),true,(95731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[222, 23, 6, 241, 175, 19, 33],⟨areaIndex (1,4,7),true,(353509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[223, 24, 7, 242, 23, 243],⟨areaIndex (2,4,7),true,(95137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[34, 238, 26, 10, 36, 23, 3],⟨areaIndex (0,2,8),true,(146827/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[35, 239, 27, 11, 252, 248, 3],⟨areaIndex (2,5,8),true,(121377/500000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 245],⟨areaIndex (0,2,3),true,(74403/100000)⟩⟩, .regular ⟨.polynomial 30,[22, 241],⟨areaIndex (1,4,9),true,(374029/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(374029/500000)⟩, ⟨areaIndex (0,2,3),true,(74403/100000)⟩, ⟨areaIndex (2,5,8),true,(121377/500000)⟩,
   ⟨areaIndex (0,2,8),true,(146827/500000)⟩, ⟨areaIndex (2,4,7),true,(95137/500000)⟩, ⟨areaIndex (1,4,7),true,(353509/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(95731/500000)⟩, ⟨areaIndex (0,2,7),true,(99351/500000)⟩, ⟨areaIndex (2,4,8),false,(22611/62500)⟩,
   ⟨areaIndex (3,5,8),false,(33667/100000)⟩, ⟨areaIndex (2,3,8),false,(242267/500000)⟩, ⟨areaIndex (0,3,7),false,(558151/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 1,[231, 254, 4],⟨areaIndex (3,4,7),false,(144677/250000)⟩⟩, .regular ⟨.polynomial 48,[248, 13, 30],⟨areaIndex (2,8,9),true,(73131/250000)⟩⟩,
   .regular ⟨.polynomial 34,[267, 4, 203, 20, 202],⟨areaIndex (1,2,8),true,(33841/200000)⟩⟩, .regular ⟨.polynomial 35,[4, 247, 35, 259, 203],⟨areaIndex (0,3,4),true,(287457/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 22, 274, 260, 241],⟨areaIndex (3,4,8),true,(10893/62500)⟩⟩, .regular ⟨.polynomial 52,[32, 249, 274, 261, 25],⟨areaIndex (2,4,5),true,(59529/500000)⟩⟩,
   .regular ⟨.polynomial 10,[282, 250, 275, 266, 25],⟨areaIndex (1,4,5),true,(55413/500000)⟩⟩, .regular ⟨.polynomial 49,[22, 16, 277, 9, 25],⟨areaIndex (0,5,8),false,(8979/20000)⟩⟩,
   .regular ⟨.polynomial 11,[26, 250, 255, 3, 16],⟨areaIndex (3,7,8),true,(123803/1000000)⟩⟩, .regular ⟨.polynomial 50,[256, 249, 7, 251, 17],⟨areaIndex (7,8,9),true,(3097/31250)⟩⟩,
   .regular ⟨.polynomial 14,[14, 280, 252, 11, 257, 6, 21],⟨areaIndex (2,4,8),true,(203571/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 4, 267, 287, 7, 212, 246],⟨areaIndex (0,2,4),true,(117909/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(117909/500000)⟩, ⟨areaIndex (2,4,8),true,(203571/1000000)⟩, ⟨areaIndex (7,8,9),true,(3097/31250)⟩,
   ⟨areaIndex (3,7,8),true,(123803/1000000)⟩, ⟨areaIndex (0,5,8),false,(8979/20000)⟩, ⟨areaIndex (1,4,5),true,(55413/500000)⟩,
   ⟨areaIndex (2,4,5),true,(59529/500000)⟩, ⟨areaIndex (3,4,8),true,(10893/62500)⟩, ⟨areaIndex (0,3,4),true,(287457/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(33841/200000)⟩, ⟨areaIndex (2,8,9),true,(73131/250000)⟩, ⟨areaIndex (3,4,7),false,(144677/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 15,[269, 15, 279, 9, 33, 259, 240],⟨areaIndex (0,1,7),true,(169679/1000000)⟩⟩, .regular ⟨.polynomial 41,[278, 209, 273, 2, 214, 8, 213],⟨areaIndex (1,4,8),true,(252561/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 256, 10, 261, 2, 5, 245],⟨areaIndex (0,7,8),true,(145157/1000000)⟩⟩, .regular ⟨.polynomial 39,[280, 37, 275, 262, 216, 6, 215],⟨areaIndex (1,7,8),true,(74563/500000)⟩⟩,
   .regular ⟨.polynomial 40,[260, 0, 9, 7, 276, 258, 252],⟨areaIndex (5,7,8),true,(27461/250000)⟩⟩, .regular ⟨.polynomial 21,[4, 284, 274],⟨areaIndex (0,1,9),true,(355679/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[288, 10, 27],⟨areaIndex (0,3,5),false,(34631/50000)⟩⟩, .regular ⟨.polynomial 23,[273, 266, 10],⟨areaIndex (2,3,8),true,(309803/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 11, 262],⟨areaIndex (3,4,7),true,(391091/1000000)⟩⟩, .regular ⟨.polynomial 45,[263, 261, 11],⟨areaIndex (4,7,9),true,(17819/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[259, 2, 292, 25, 259],⟨areaIndex (0,2,8),false,(237187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[260, 3, 293, 26, 19, 279],⟨areaIndex (3,4,8),true,(175103/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(175103/1000000)⟩, ⟨areaIndex (0,2,8),false,(237187/500000)⟩, ⟨areaIndex (4,7,9),true,(17819/62500)⟩,
   ⟨areaIndex (3,4,7),true,(391091/1000000)⟩, ⟨areaIndex (2,3,8),true,(309803/1000000)⟩, ⟨areaIndex (0,3,5),false,(34631/50000)⟩,
   ⟨areaIndex (0,1,9),true,(355679/1000000)⟩, ⟨areaIndex (5,7,8),true,(27461/250000)⟩, ⟨areaIndex (1,7,8),true,(74563/500000)⟩,
   ⟨areaIndex (0,7,8),true,(145157/1000000)⟩, ⟨areaIndex (1,4,8),true,(252561/1000000)⟩, ⟨areaIndex (0,1,7),true,(169679/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[261, 4, 294, 27, 56, 279],⟨areaIndex (3,5,8),true,(88771/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[262, 5, 295, 28, 294, 19, 269],⟨areaIndex (4,5,8),true,(47881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[259, 4, 283, 31, 288, 274],⟨areaIndex (2,7,9),true,(102243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[258, 6, 31, 281, 264, 23],⟨areaIndex (0,3,7),false,(111579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[259, 4, 17, 8, 259],⟨areaIndex (2,3,8),false,(120827/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[260, 5, 18, 9, 229, 273],⟨areaIndex (3,5,8),false,(33339/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[230, 5, 32, 10, 261, 24],⟨areaIndex (2,4,8),false,(4477/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 22, 278, 285, 32, 34],⟨areaIndex (0,2,7),true,(7987/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 23, 279, 286, 287, 34],⟨areaIndex (2,5,7),true,(192037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[261, 23, 6, 280, 214, 19, 33],⟨areaIndex (1,4,7),true,(88473/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[262, 24, 7, 281, 23, 282],⟨areaIndex (2,4,7),true,(190437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[34, 277, 26, 11, 36, 23, 3],⟨areaIndex (0,2,8),true,(147443/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(147443/500000)⟩, ⟨areaIndex (2,4,7),true,(190437/1000000)⟩, ⟨areaIndex (1,4,7),true,(88473/250000)⟩,
   ⟨areaIndex (2,5,7),true,(192037/1000000)⟩, ⟨areaIndex (0,2,7),true,(7987/40000)⟩, ⟨areaIndex (2,4,8),false,(4477/12500)⟩,
   ⟨areaIndex (3,5,8),false,(33339/100000)⟩, ⟨areaIndex (2,3,8),false,(120827/250000)⟩, ⟨areaIndex (0,3,7),false,(111579/200000)⟩,
   ⟨areaIndex (2,7,9),true,(102243/1000000)⟩, ⟨areaIndex (4,5,8),true,(47881/500000)⟩, ⟨areaIndex (3,5,8),true,(88771/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[35, 278, 27, 12, 291, 30, 3],⟨areaIndex (2,5,8),true,(1947/8000)⟩⟩, .regular ⟨.polynomial 29,[22, 284],⟨areaIndex (0,2,3),true,(745007/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 280],⟨areaIndex (1,4,9),true,(46811/62500)⟩⟩, .regular ⟨.polynomial 1,[270, 293, 4],⟨areaIndex (3,4,7),false,(115709/200000)⟩⟩,
   .regular ⟨.polynomial 48,[287, 13, 30],⟨areaIndex (2,8,9),true,(294347/1000000)⟩⟩, .regular ⟨.polynomial 33,[306, 35, 242, 297, 241],⟨areaIndex (1,2,4),true,(125051/500000)⟩⟩,
   .regular ⟨.polynomial 34,[307, 5, 243, 22, 242],⟨areaIndex (1,2,8),true,(170161/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 287, 75, 299, 243],⟨areaIndex (0,3,4),true,(287557/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 24, 314, 300, 281],⟨areaIndex (3,4,8),true,(175139/1000000)⟩⟩, .regular ⟨.polynomial 10,[321, 289, 314, 305, 26],⟨areaIndex (1,4,5),true,(22779/200000)⟩⟩,
   .regular ⟨.polynomial 37,[79, 290, 315, 301, 27],⟨areaIndex (2,4,5),true,(121927/1000000)⟩⟩, .regular ⟨.polynomial 49,[24, 17, 317, 10, 27],⟨areaIndex (0,5,8),false,(54679/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(54679/125000)⟩, ⟨areaIndex (2,4,5),true,(121927/1000000)⟩, ⟨areaIndex (1,4,5),true,(22779/200000)⟩,
   ⟨areaIndex (3,4,8),true,(175139/1000000)⟩, ⟨areaIndex (0,3,4),true,(287557/1000000)⟩, ⟨areaIndex (1,2,8),true,(170161/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(125051/500000)⟩, ⟨areaIndex (2,8,9),true,(294347/1000000)⟩, ⟨areaIndex (3,4,7),false,(115709/200000)⟩,
   ⟨areaIndex (1,4,9),true,(46811/62500)⟩, ⟨areaIndex (0,2,3),true,(745007/1000000)⟩, ⟨areaIndex (2,5,8),true,(1947/8000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 11,[28, 290, 295, 3, 17],⟨areaIndex (3,7,8),true,(787/6250)⟩⟩, .regular ⟨.polynomial 50,[296, 289, 8, 291, 18],⟨areaIndex (7,8,9),true,(50289/500000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 320, 292, 12, 297, 6, 22],⟨areaIndex (2,4,8),true,(203871/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 5, 307, 327, 7, 252, 286],⟨areaIndex (0,2,4),true,(238333/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[309, 16, 319, 9, 34, 299, 280],⟨areaIndex (0,1,7),true,(34059/200000)⟩⟩, .regular ⟨.polynomial 41,[318, 27, 313, 2, 254, 8, 253],⟨areaIndex (1,4,8),true,(25309/100000)⟩⟩,
   .regular ⟨.polynomial 18,[16, 296, 10, 301, 2, 5, 285],⟨areaIndex (0,7,8),true,(7311/50000)⟩⟩, .regular ⟨.polynomial 39,[320, 38, 315, 302, 256, 6, 255],⟨areaIndex (1,7,8),true,(149961/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[300, 0, 10, 7, 316, 298, 292],⟨areaIndex (5,7,8),true,(110629/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 324, 314],⟨areaIndex (0,1,9),true,(71259/200000)⟩⟩,
   .regular ⟨.polynomial 51,[328, 10, 28],⟨areaIndex (0,3,5),false,(338911/500000)⟩⟩, .regular ⟨.polynomial 23,[313, 306, 10],⟨areaIndex (2,3,8),true,(3899/12500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(3899/12500)⟩, ⟨areaIndex (0,3,5),false,(338911/500000)⟩, ⟨areaIndex (0,1,9),true,(71259/200000)⟩,
   ⟨areaIndex (5,7,8),true,(110629/1000000)⟩, ⟨areaIndex (1,7,8),true,(149961/1000000)⟩, ⟨areaIndex (0,7,8),true,(7311/50000)⟩,
   ⟨areaIndex (1,4,8),true,(25309/100000)⟩, ⟨areaIndex (0,1,7),true,(34059/200000)⟩, ⟨areaIndex (0,2,4),true,(238333/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(203871/1000000)⟩, ⟨areaIndex (7,8,9),true,(50289/500000)⟩, ⟨areaIndex (3,7,8),true,(787/6250)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 25,[15, 11, 302],⟨areaIndex (3,4,7),true,(394059/1000000)⟩⟩, .regular ⟨.polynomial 45,[303, 301, 11],⟨areaIndex (4,7,9),true,(143289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[299, 2, 332, 26, 299],⟨areaIndex (0,2,8),false,(472257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[300, 3, 333, 27, 19, 319],⟨areaIndex (3,4,8),true,(175833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[301, 4, 334, 28, 96, 319],⟨areaIndex (3,5,8),true,(5569/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[298, 3, 322, 31, 327, 313],⟨areaIndex (2,7,9),true,(102397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[297, 5, 31, 320, 303, 22],⟨areaIndex (0,3,7),false,(557719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[298, 3, 16, 7, 298],⟨areaIndex (2,3,8),false,(241139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[299, 4, 17, 8, 268, 312],⟨areaIndex (3,5,8),false,(165309/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[269, 4, 32, 9, 300, 22],⟨areaIndex (2,4,8),false,(1417/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[2, 21, 317, 324, 32, 34],⟨areaIndex (0,2,7),true,(200527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[3, 22, 318, 325, 326, 34],⟨areaIndex (2,5,7),true,(192567/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(192567/1000000)⟩, ⟨areaIndex (0,2,7),true,(200527/1000000)⟩, ⟨areaIndex (2,4,8),false,(1417/4000)⟩,
   ⟨areaIndex (3,5,8),false,(165309/500000)⟩, ⟨areaIndex (2,3,8),false,(241139/500000)⟩, ⟨areaIndex (0,3,7),false,(557719/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(102397/1000000)⟩, ⟨areaIndex (3,5,8),true,(5569/31250)⟩, ⟨areaIndex (3,4,8),true,(175833/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(472257/1000000)⟩, ⟨areaIndex (4,7,9),true,(143289/500000)⟩, ⟨areaIndex (3,4,7),true,(394059/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[300, 22, 6, 319, 30, 18, 33],⟨areaIndex (1,4,7),true,(354297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[301, 23, 7, 320, 22, 321],⟨areaIndex (2,4,7),true,(11911/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[34, 316, 25, 10, 36, 22, 3],⟨areaIndex (0,2,8),true,(296279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[35, 317, 26, 11, 330, 28, 3],⟨areaIndex (2,5,8),true,(245199/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 323],⟨areaIndex (0,2,3),true,(74607/100000)⟩⟩, .regular ⟨.polynomial 1,[308, 331, 3],⟨areaIndex (3,4,7),false,(289203/500000)⟩⟩,
   .regular ⟨.polynomial 48,[325, 12, 28],⟨areaIndex (2,8,9),true,(11839/40000)⟩⟩, .regular ⟨.polynomial 34,[344, 3, 280, 19, 279],⟨areaIndex (1,2,8),true,(171373/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 324, 112, 336, 280],⟨areaIndex (0,3,4),true,(143833/500000)⟩⟩, .regular ⟨.polynomial 8,[0, 21, 351, 337, 318],⟨areaIndex (3,4,8),true,(2748/15625)⟩⟩,
   .regular ⟨.polynomial 10,[358, 326, 351, 342, 23],⟨areaIndex (1,4,5),true,(58191/500000)⟩⟩, .regular ⟨.polynomial 37,[116, 327, 352, 338, 24],⟨areaIndex (2,4,5),true,(124589/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(124589/1000000)⟩, ⟨areaIndex (1,4,5),true,(58191/500000)⟩, ⟨areaIndex (3,4,8),true,(2748/15625)⟩,
   ⟨areaIndex (0,3,4),true,(143833/500000)⟩, ⟨areaIndex (1,2,8),true,(171373/1000000)⟩, ⟨areaIndex (2,8,9),true,(11839/40000)⟩,
   ⟨areaIndex (3,4,7),false,(289203/500000)⟩, ⟨areaIndex (0,2,3),true,(74607/100000)⟩, ⟨areaIndex (2,5,8),true,(245199/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(296279/1000000)⟩, ⟨areaIndex (2,4,7),true,(11911/62500)⟩, ⟨areaIndex (1,4,7),true,(354297/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 49,[21, 15, 354, 8, 24],⟨areaIndex (0,5,8),false,(21373/50000)⟩⟩, .regular ⟨.polynomial 11,[25, 327, 332, 3, 15],⟨areaIndex (3,7,8),true,(64029/500000)⟩⟩,
   .regular ⟨.polynomial 50,[333, 326, 7, 328, 16],⟨areaIndex (7,8,9),true,(25529/250000)⟩⟩, .regular ⟨.polynomial 14,[13, 357, 329, 10, 334, 6, 20],⟨areaIndex (2,4,8),true,(102077/500000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 5, 344, 364, 7, 289, 323],⟨areaIndex (0,2,4),true,(7513/31250)⟩⟩, .regular ⟨.polynomial 15,[346, 14, 356, 9, 31, 336, 317],⟨areaIndex (0,1,7),true,(170963/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 332, 9, 337, 1, 4, 321],⟨areaIndex (0,7,8),true,(147247/1000000)⟩⟩, .regular ⟨.polynomial 39,[356, 34, 351, 338, 292, 5, 291],⟨areaIndex (1,7,8),true,(150861/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[336, 0, 9, 6, 352, 334, 328],⟨areaIndex (5,7,8),true,(55677/500000)⟩⟩, .regular ⟨.polynomial 21,[3, 360, 350],⟨areaIndex (0,1,9),true,(356963/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[364, 9, 25],⟨areaIndex (0,3,5),false,(332539/500000)⟩⟩, .regular ⟨.polynomial 23,[349, 342, 9],⟨areaIndex (2,3,8),true,(157029/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(157029/500000)⟩, ⟨areaIndex (0,3,5),false,(332539/500000)⟩, ⟨areaIndex (0,1,9),true,(356963/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(55677/500000)⟩, ⟨areaIndex (1,7,8),true,(150861/1000000)⟩, ⟨areaIndex (0,7,8),true,(147247/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(170963/1000000)⟩, ⟨areaIndex (0,2,4),true,(7513/31250)⟩, ⟨areaIndex (2,4,8),true,(102077/500000)⟩,
   ⟨areaIndex (7,8,9),true,(25529/250000)⟩, ⟨areaIndex (3,7,8),true,(64029/500000)⟩, ⟨areaIndex (0,5,8),false,(21373/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 25,[14, 10, 338],⟨areaIndex (3,4,7),true,(39693/100000)⟩⟩, .regular ⟨.polynomial 45,[339, 337, 10],⟨areaIndex (4,7,9),true,(72029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[335, 2, 368, 23, 335],⟨areaIndex (0,2,8),false,(470119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[336, 3, 369, 24, 18, 355],⟨areaIndex (3,4,8),true,(176573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[337, 4, 370, 25, 132, 355],⟨areaIndex (3,5,8),true,(178881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[334, 3, 358, 28, 334],⟨areaIndex (1,4,7),false,(509473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[335, 4, 359, 29, 364, 350],⟨areaIndex (2,7,9),true,(102557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[334, 6, 29, 357, 340, 22],⟨areaIndex (0,3,7),false,(111513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[335, 4, 16, 8, 335],⟨areaIndex (2,3,8),false,(96251/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[305, 4, 29, 9, 336, 21],⟨areaIndex (2,4,8),false,(35037/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[1, 20, 353, 360, 29, 31],⟨areaIndex (0,2,7),true,(50357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 21, 354, 361, 362, 31],⟨areaIndex (2,5,7),true,(193329/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(193329/1000000)⟩, ⟨areaIndex (0,2,7),true,(50357/250000)⟩, ⟨areaIndex (2,4,8),false,(35037/100000)⟩,
   ⟨areaIndex (2,3,8),false,(96251/200000)⟩, ⟨areaIndex (0,3,7),false,(111513/200000)⟩, ⟨areaIndex (2,7,9),true,(102557/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(509473/1000000)⟩, ⟨areaIndex (3,5,8),true,(178881/1000000)⟩, ⟨areaIndex (3,4,8),true,(176573/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(470119/1000000)⟩, ⟨areaIndex (4,7,9),true,(72029/250000)⟩, ⟨areaIndex (3,4,7),true,(39693/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[336, 21, 5, 355, 20, 356],⟨areaIndex (2,4,7),true,(190713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[31, 351, 23, 9, 32, 20, 2],⟨areaIndex (0,2,8),true,(297631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[32, 352, 24, 10, 365, 26, 2],⟨areaIndex (2,5,8),true,(246973/1000000)⟩⟩, .regular ⟨.polynomial 29,[20, 358],⟨areaIndex (0,2,3),true,(747097/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 354],⟨areaIndex (1,4,9),true,(750711/1000000)⟩⟩, .regular ⟨.polynomial 1,[344, 367, 4],⟨areaIndex (3,4,7),false,(578269/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 26, 14],⟨areaIndex (2,3,4),true,(138957/200000)⟩⟩, .regular ⟨.polynomial 48,[362, 12, 28],⟨areaIndex (2,8,9),true,(297673/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 30, 358],⟨areaIndex (3,4,7),true,(397631/1000000)⟩⟩, .regular ⟨.polynomial 34,[382, 6, 318, 21, 317],⟨areaIndex (1,2,8),true,(172577/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 362, 150, 3, 318],⟨areaIndex (0,3,4),true,(288011/1000000)⟩⟩, .regular ⟨.polynomial 8,[0, 23, 389, 4, 356],⟨areaIndex (3,4,8),true,(176779/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(176779/1000000)⟩, ⟨areaIndex (0,3,4),true,(288011/1000000)⟩, ⟨areaIndex (1,2,8),true,(172577/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(397631/1000000)⟩, ⟨areaIndex (2,8,9),true,(297673/1000000)⟩, ⟨areaIndex (2,3,4),true,(138957/200000)⟩,
   ⟨areaIndex (3,4,7),false,(578269/1000000)⟩, ⟨areaIndex (1,4,9),true,(750711/1000000)⟩, ⟨areaIndex (0,2,3),true,(747097/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(246973/1000000)⟩, ⟨areaIndex (0,2,8),true,(297631/1000000)⟩, ⟨areaIndex (2,4,7),true,(190713/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 10,[396, 364, 389, 380, 25],⟨areaIndex (1,4,5),true,(29653/250000)⟩⟩, .regular ⟨.polynomial 55,[380, 23, 378, 4, 19],⟨areaIndex (3,7,9),true,(125177/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[392, 6, 388, 26, 23],⟨areaIndex (3,8,9),true,(60507/500000)⟩⟩, .regular ⟨.polynomial 11,[27, 365, 370, 3, 17],⟨areaIndex (3,7,8),true,(32571/250000)⟩⟩,
   .regular ⟨.polynomial 50,[371, 364, 8, 366, 18],⟨areaIndex (7,8,9),true,(103697/1000000)⟩⟩, .regular ⟨.polynomial 14,[16, 395, 367, 13, 372, 6, 21],⟨areaIndex (2,4,8),true,(102231/500000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 5, 11, 402, 7, 327, 361],⟨areaIndex (0,2,4),true,(48489/200000)⟩⟩, .regular ⟨.polynomial 15,[384, 17, 394, 9, 33, 374, 355],⟨areaIndex (0,1,7),true,(10727/62500)⟩⟩,
   .regular ⟨.polynomial 18,[16, 370, 9, 375, 1, 4, 359],⟨areaIndex (0,7,8),true,(148323/1000000)⟩⟩, .regular ⟨.polynomial 39,[394, 36, 389, 376, 330, 5, 329],⟨areaIndex (1,7,8),true,(18971/125000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 397, 387],⟨areaIndex (0,1,9),true,(5588/15625)⟩⟩, .regular ⟨.polynomial 57,[401, 2, 7],⟨areaIndex (0,3,7),true,(371607/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(371607/1000000)⟩, ⟨areaIndex (0,1,9),true,(5588/15625)⟩, ⟨areaIndex (1,7,8),true,(18971/125000)⟩,
   ⟨areaIndex (0,7,8),true,(148323/1000000)⟩, ⟨areaIndex (0,1,7),true,(10727/62500)⟩, ⟨areaIndex (0,2,4),true,(48489/200000)⟩,
   ⟨areaIndex (2,4,8),true,(102231/500000)⟩, ⟨areaIndex (7,8,9),true,(103697/1000000)⟩, ⟨areaIndex (3,7,8),true,(32571/250000)⟩,
   ⟨areaIndex (3,8,9),true,(60507/500000)⟩, ⟨areaIndex (3,7,9),true,(125177/1000000)⟩, ⟨areaIndex (1,4,5),true,(29653/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 58,[402, 398, 9],⟨areaIndex (0,3,9),true,(153507/500000)⟩⟩, .regular ⟨.polynomial 59,[392, 390, 11],⟨areaIndex (1,3,9),true,(311177/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 391, 9],⟨areaIndex (1,8,9),true,(69693/200000)⟩⟩, .regular ⟨.polynomial 60,[39, 9, 15],⟨areaIndex (2,3,4),true,(695299/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[390, 383, 12],⟨areaIndex (2,3,8),true,(79071/250000)⟩⟩, .regular ⟨.polynomial 24,[384, 34, 12],⟨areaIndex (2,8,9),true,(149627/500000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 14, 380],⟨areaIndex (3,4,7),true,(400063/1000000)⟩⟩, .regular ⟨.polynomial 45,[381, 379, 14],⟨areaIndex (4,7,9),true,(289697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[377, 3, 410, 30, 21, 4],⟨areaIndex (3,4,8),true,(35513/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[378, 4, 411, 31, 173, 396],⟨areaIndex (3,5,8),true,(179581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[373, 1, 16, 5, 373],⟨areaIndex (2,3,8),false,(95991/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[343, 1, 32, 6, 408, 344],⟨areaIndex (1,2,8),true,(86631/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(86631/500000)⟩, ⟨areaIndex (2,3,8),false,(95991/200000)⟩, ⟨areaIndex (3,5,8),true,(179581/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(35513/200000)⟩, ⟨areaIndex (4,7,9),true,(289697/1000000)⟩, ⟨areaIndex (3,4,7),true,(400063/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(149627/500000)⟩, ⟨areaIndex (2,3,8),true,(79071/250000)⟩, ⟨areaIndex (2,3,4),true,(695299/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(69693/200000)⟩, ⟨areaIndex (1,3,9),true,(311177/1000000)⟩, ⟨areaIndex (0,3,9),true,(153507/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[1, 20, 391, 398, 32, 34],⟨areaIndex (0,2,7),true,(40487/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[31, 387, 21, 4, 33, 18, 0],⟨areaIndex (0,2,8),true,(74761/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(74761/250000)⟩, ⟨areaIndex (0,2,7),true,(40487/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(5588/15625)⟩, ⟨areaIndex (0,2,3),true,(747097/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(74761/250000)⟩, ⟨areaIndex (0,3,7),true,(371607/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(153507/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(86631/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(311177/1000000)⟩, ⟨areaIndex (1,4,9),true,(750711/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(69693/200000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(79071/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(102231/500000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(149627/500000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(400063/1000000)⟩, ⟨areaIndex (3,7,9),true,(125177/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(289697/1000000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmppmmpStage0
