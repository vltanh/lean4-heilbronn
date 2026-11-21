module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(152931/250000)), ((21139/200000),(57397/100000)), ((521547/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((521547/1000000),(881577/1000000)), ((508139/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((54431/250000),(752767/1000000)), ((119863/1000000),(19491/31250)), ((177587/1000000),(17069/25000)), ((269103/500000),(907/1000)), ((71/100),(1)), ((119863/1000000),(44539/62500))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(286559739199/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(36066256141/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,8),false,(775759536929/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(218008132563/250000000000)⟩, ⟨areaIndex (0,1,4),false,(190535146117/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(213440260801/500000000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(79251404857/250000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(22761694461/50000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(521547/1000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(38885067069/250000000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (286559739199/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (36066256141/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (775759536929/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (218008132563/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (190535146117/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (213440260801/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (79251404857/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (22761694461/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (521547/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (38885067069/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 7 0 2 4 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 7 0 2 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,1,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,3,9) 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (0,4,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,2,8) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,3,4) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,5,8) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 5 0 3 4 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,2,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 23, 15],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 26, 16],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[57, 45, 54, 50, 15],⟨areaIndex (0,2,5),true,(48843/500000)⟩⟩, .regular ⟨.polynomial 2,[58, 29, 0, 42, 14],⟨areaIndex (1,2,5),true,(104127/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[30, 26, 29, 28, 2],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 4,[53, 20, 47, 31, 13],⟨areaIndex (2,4,8),true,(72847/500000)⟩⟩,
   .regular ⟨.polynomial 5,[58, 32, 49, 2, 8],⟨areaIndex (0,2,5),true,(21233/200000)⟩⟩, .regular ⟨.polynomial 6,[42, 22, 40, 24, 7],⟨areaIndex (1,5,8),true,(125311/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[54, 23, 50, 31, 7],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 8,[35, 60, 52, 47, 2, 41, 20],⟨areaIndex (1,5,7),true,(28461/250000)⟩⟩,
   .regular ⟨.polynomial 9,[36, 55, 53, 38, 3, 30, 21],⟨areaIndex (3,5,7),true,(28461/250000)⟩⟩, .regular ⟨.polynomial 10,[53, 2, 26],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(287837/1000000)⟩, ⟨areaIndex (3,5,7),true,(28461/250000)⟩, ⟨areaIndex (1,5,7),true,(28461/250000)⟩,
   ⟨areaIndex (0,5,8),true,(101837/1000000)⟩, ⟨areaIndex (1,5,8),true,(125311/1000000)⟩, ⟨areaIndex (0,2,5),true,(21233/200000)⟩,
   ⟨areaIndex (2,4,8),true,(72847/500000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(104127/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(48843/500000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 12,[34],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 13,[40],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[27, 43, 60, 62, 57, 9, 34],⟨areaIndex (4,7,8),true,(98619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[28, 44, 61, 63, 7, 39, 33],⟨areaIndex (5,7,8),true,(56889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[26, 39, 58, 64, 61, 44, 33],⟨areaIndex (3,7,9),true,(57649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[26, 33, 9, 60, 29, 28],⟨areaIndex (0,2,8),false,(763247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[27, 34, 10, 61, 26, 25],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[28, 35, 11, 62, 71, 52, 10],⟨areaIndex (1,7,8),true,(47749/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[29, 36, 12, 63, 8, 22],⟨areaIndex (2,5,8),false,(635747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 36, 62, 63, 77, 59, 58],⟨areaIndex (1,2,7),true,(11533/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[28, 18, 55, 0, 73, 69, 65],⟨areaIndex (0,7,8),true,(57647/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(57647/500000)⟩, ⟨areaIndex (1,2,7),true,(11533/100000)⟩, ⟨areaIndex (2,5,8),false,(635747/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(47749/500000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (0,2,8),false,(763247/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(57649/500000)⟩, ⟨areaIndex (5,7,8),true,(56889/500000)⟩, ⟨areaIndex (4,7,8),true,(98619/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(287837/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,1,2, true⟩,[26, 39, 16, 55, 29, 28],⟨areaIndex (1,2,8),false,(694033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 14, 49, 53, 80, 79, 77],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[27, 41, 49, 20, 13, 14],⟨areaIndex (0,5,8),true,(60729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 10, 49, 51, 53, 21],⟨areaIndex (2,4,7),true,(61417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[6, 11, 50, 52, 58, 49, 47],⟨areaIndex (3,4,7),true,(62379/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[29, 44, 46, 48, 83, 82, 81],⟨areaIndex (0,1,8),true,(13333/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[30, 45, 47, 49, 79, 78, 17],⟨areaIndex (0,2,8),true,(19987/62500)⟩⟩, .support 14 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [85, 34] ⟨areaIndex (0,1,4),true,(10637/62500)⟩,
   .regular ⟨.polynomial 15,[54, 16],⟨areaIndex (2,4,5),true,(698469/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 78, 67],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[79, 74, 16],⟨areaIndex (0,3,9),true,(150649/500000)⟩⟩, .regular ⟨.polynomial 18,[77, 8, 50],⟨areaIndex (0,4,5),true,(153729/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(153729/500000)⟩, ⟨areaIndex (0,3,9),true,(150649/500000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(698469/1000000)⟩, ⟨areaIndex (0,1,4),true,(10637/62500)⟩, ⟨areaIndex (0,2,8),true,(19987/62500)⟩,
   ⟨areaIndex (0,1,8),true,(13333/100000)⟩, ⟨areaIndex (3,4,7),true,(62379/500000)⟩, ⟨areaIndex (2,4,7),true,(61417/500000)⟩,
   ⟨areaIndex (0,5,8),true,(60729/500000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (1,2,8),false,(694033/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[13, 15, 58],⟨areaIndex (1,2,8),true,(75957/250000)⟩⟩, .regular ⟨.polynomial 20,[71, 69, 8],⟨areaIndex (1,3,4),true,(155379/500000)⟩⟩,
   .regular ⟨.polynomial 21,[62, 60, 21],⟨areaIndex (2,5,8),true,(149889/500000)⟩⟩, .regular ⟨.polynomial 22,[50, 25, 26, 69, 6],⟨areaIndex (0,2,3),false,(861213/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[88, 64, 27, 12, 41],⟨areaIndex (0,2,7),true,(761/8000)⟩⟩, .regular ⟨.polynomial 3,[8, 63, 35, 65, 19],⟨areaIndex (2,4,7),true,(3859/31250)⟩⟩,
   .regular ⟨.polynomial 24,[71, 60, 69, 63, 27],⟨areaIndex (3,5,9),true,(53633/250000)⟩⟩, .regular ⟨.polynomial 25,[91, 64, 7, 73, 44],⟨areaIndex (0,3,4),true,(206359/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[92, 59, 86, 11, 52],⟨areaIndex (2,4,8),true,(14623/100000)⟩⟩, .regular ⟨.polynomial 26,[32, 60, 9, 6, 46],⟨areaIndex (0,5,8),true,(26983/200000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 20, 10, 23, 33, 78, 57],⟨areaIndex (1,5,7),true,(81639/500000)⟩⟩, .regular ⟨.polynomial 27,[3, 71, 18, 34, 92, 14, 33],⟨areaIndex (0,4,7),true,(166517/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(166517/1000000)⟩, ⟨areaIndex (1,5,7),true,(81639/500000)⟩, ⟨areaIndex (0,5,8),true,(26983/200000)⟩,
   ⟨areaIndex (2,4,8),true,(14623/100000)⟩, ⟨areaIndex (0,3,4),true,(206359/1000000)⟩, ⟨areaIndex (3,5,9),true,(53633/250000)⟩,
   ⟨areaIndex (2,4,7),true,(3859/31250)⟩, ⟨areaIndex (0,2,7),true,(761/8000)⟩, ⟨areaIndex (0,2,3),false,(861213/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(149889/500000)⟩, ⟨areaIndex (1,3,4),true,(155379/500000)⟩, ⟨areaIndex (1,2,8),true,(75957/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 9,[15, 93, 12, 76, 35, 19, 59],⟨areaIndex (3,5,7),true,(146851/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 94, 77],⟨areaIndex (0,2,3),true,(2249/8000)⟩⟩,
   .regular ⟨.polynomial 10,[92, 4, 65],⟨areaIndex (0,4,5),true,(64183/200000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(64183/200000)⟩⟩,
   .regular ⟨.polynomial 13,[19],⟨areaIndex (2,3,4),false,(301531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[13, 81, 98, 12, 95, 8, 72],⟨areaIndex (4,7,8),true,(24687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[14, 82, 99, 13, 8, 15, 71],⟨areaIndex (5,7,8),true,(23971/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[66, 13, 7, 14, 20, 82, 73],⟨areaIndex (3,7,9),true,(122177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[64, 71, 10, 98, 30, 88, 9],⟨areaIndex (1,7,8),true,(104299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[65, 72, 11, 99, 5, 58],⟨areaIndex (2,5,8),false,(315891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[66, 73, 12, 100, 23, 76, 15],⟨areaIndex (3,8,9),true,(132533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[39, 73, 99, 35, 114, 22, 95],⟨areaIndex (1,2,7),true,(11831/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(11831/100000)⟩, ⟨areaIndex (3,8,9),true,(132533/1000000)⟩, ⟨areaIndex (2,5,8),false,(315891/500000)⟩,
   ⟨areaIndex (1,7,8),true,(104299/1000000)⟩, ⟨areaIndex (3,7,9),true,(122177/1000000)⟩, ⟨areaIndex (5,7,8),true,(23971/200000)⟩,
   ⟨areaIndex (4,7,8),true,(24687/250000)⟩, ⟨areaIndex (2,3,4),false,(301531/1000000)⟩, ⟨areaIndex (0,2,5),true,(64183/200000)⟩,
   ⟨areaIndex (0,4,5),true,(64183/200000)⟩, ⟨areaIndex (0,2,3),true,(2249/8000)⟩, ⟨areaIndex (3,5,7),true,(146851/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[65, 18, 92, 0, 30, 29, 102],⟨areaIndex (0,7,8),true,(63301/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[36, 83, 4, 1, 23, 91, 80],⟨areaIndex (3,4,7),true,(125999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[48, 13, 86, 90, 117, 28, 114],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[64, 78, 24, 18, 11, 12],⟨areaIndex (0,5,8),true,(7149/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 9, 86, 88, 31, 19],⟨areaIndex (2,4,7),true,(124341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[65, 80, 82, 84, 31, 33, 117],⟨areaIndex (0,1,8),true,(139601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[66, 81, 83, 85, 16, 114, 14],⟨areaIndex (0,2,8),true,(163297/500000)⟩⟩, .support 14 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [33, 70] ⟨areaIndex (0,1,4),true,(184827/1000000)⟩,
   .regular ⟨.polynomial 15,[90, 14],⟨areaIndex (2,4,5),true,(349299/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 114, 103],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 17,[115, 110, 14],⟨areaIndex (0,3,9),true,(308177/1000000)⟩⟩, .regular ⟨.polynomial 18,[113, 7, 86],⟨areaIndex (0,4,5),true,(16449/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(16449/50000)⟩, ⟨areaIndex (0,3,9),true,(308177/1000000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩,
   ⟨areaIndex (2,4,5),true,(349299/500000)⟩, ⟨areaIndex (0,1,4),true,(184827/1000000)⟩, ⟨areaIndex (0,2,8),true,(163297/500000)⟩,
   ⟨areaIndex (0,1,8),true,(139601/1000000)⟩, ⟨areaIndex (2,4,7),true,(124341/1000000)⟩, ⟨areaIndex (0,5,8),true,(7149/50000)⟩,
   ⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (3,4,7),true,(125999/1000000)⟩, ⟨areaIndex (0,7,8),true,(63301/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[12, 15, 94],⟨areaIndex (1,2,8),true,(315609/1000000)⟩⟩, .regular ⟨.polynomial 20,[107, 105, 11],⟨areaIndex (1,3,4),true,(311999/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[98, 96, 19],⟨areaIndex (2,5,8),true,(61171/200000)⟩⟩, .regular ⟨.polynomial 22,[86, 61, 23, 105, 6],⟨areaIndex (0,2,3),false,(855447/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[124, 100, 24, 11, 77],⟨areaIndex (0,2,7),true,(50141/500000)⟩⟩, .regular ⟨.polynomial 3,[8, 99, 32, 101, 19],⟨areaIndex (2,4,7),true,(3109/25000)⟩⟩,
   .regular ⟨.polynomial 24,[107, 96, 105, 99, 25],⟨areaIndex (3,5,9),true,(217711/1000000)⟩⟩, .regular ⟨.polynomial 4,[127, 94, 121, 10, 87],⟨areaIndex (2,4,8),true,(29249/200000)⟩⟩,
   .regular ⟨.polynomial 26,[28, 95, 8, 5, 81],⟨areaIndex (0,5,8),true,(14799/100000)⟩⟩, .regular ⟨.polynomial 8,[12, 18, 9, 21, 29, 113, 92],⟨areaIndex (1,5,7),true,(34633/200000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 127, 10, 110, 30, 20, 93],⟨areaIndex (3,5,7),true,(38567/250000)⟩⟩, .regular ⟨.polynomial 28,[6, 128, 111],⟨areaIndex (0,2,3),true,(143141/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(143141/500000)⟩, ⟨areaIndex (3,5,7),true,(38567/250000)⟩, ⟨areaIndex (1,5,7),true,(34633/200000)⟩,
   ⟨areaIndex (0,5,8),true,(14799/100000)⟩, ⟨areaIndex (2,4,8),true,(29249/200000)⟩, ⟨areaIndex (3,5,9),true,(217711/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(3109/25000)⟩, ⟨areaIndex (0,2,7),true,(50141/500000)⟩, ⟨areaIndex (0,2,3),false,(855447/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(61171/200000)⟩, ⟨areaIndex (1,3,4),true,(311999/1000000)⟩, ⟨areaIndex (1,2,8),true,(315609/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[126, 3, 99],⟨areaIndex (0,4,5),true,(33399/100000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(33399/100000)⟩⟩,
   .regular ⟨.polynomial 13,[17],⟨areaIndex (2,3,4),false,(150701/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[11, 115, 132, 10, 129, 7, 106],⟨areaIndex (4,7,8),true,(24697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 116, 133, 11, 7, 13, 105],⟨areaIndex (5,7,8),true,(61059/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[70, 111, 28, 12, 18, 116, 30],⟨areaIndex (3,7,9),true,(124413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[98, 105, 9, 132, 27, 122, 8],⟨areaIndex (1,7,8),true,(21171/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[99, 106, 10, 133, 5, 92],⟨areaIndex (2,5,8),false,(126043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[100, 107, 11, 134, 21, 110, 13],⟨areaIndex (3,8,9),true,(66869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[73, 107, 133, 32, 148, 20, 129],⟨areaIndex (1,2,7),true,(4789/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[99, 16, 126, 0, 28, 27, 136],⟨areaIndex (0,7,8),true,(32117/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[70, 117, 4, 1, 21, 125, 114],⟨areaIndex (3,4,7),true,(126223/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(126223/1000000)⟩, ⟨areaIndex (0,7,8),true,(32117/250000)⟩, ⟨areaIndex (1,2,7),true,(4789/40000)⟩,
   ⟨areaIndex (3,8,9),true,(66869/500000)⟩, ⟨areaIndex (2,5,8),false,(126043/200000)⟩, ⟨areaIndex (1,7,8),true,(21171/200000)⟩,
   ⟨areaIndex (3,7,9),true,(124413/1000000)⟩, ⟨areaIndex (5,7,8),true,(61059/500000)⟩, ⟨areaIndex (4,7,8),true,(24697/250000)⟩,
   ⟨areaIndex (2,3,4),false,(150701/500000)⟩, ⟨areaIndex (0,2,5),true,(33399/100000)⟩, ⟨areaIndex (0,4,5),true,(33399/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[82, 13, 120, 124, 151, 26, 148],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[98, 112, 22, 17, 11, 12],⟨areaIndex (0,5,8),true,(37777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 9, 120, 122, 29, 18],⟨areaIndex (2,4,7),true,(1948/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[99, 114, 116, 118, 29, 31, 151],⟨areaIndex (0,1,8),true,(71239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[100, 115, 117, 119, 16, 148, 14],⟨areaIndex (0,2,8),true,(332199/1000000)⟩⟩, .support 14 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [31, 104] ⟨areaIndex (0,1,4),true,(37343/200000)⟩,
   .regular ⟨.polynomial 15,[124, 14],⟨areaIndex (2,4,5),true,(349319/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 148, 137],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩,
   .regular ⟨.polynomial 17,[149, 144, 14],⟨areaIndex (0,3,9),true,(310413/1000000)⟩⟩, .regular ⟨.polynomial 18,[147, 7, 120],⟨areaIndex (0,4,5),true,(84277/250000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 15, 128],⟨areaIndex (1,2,8),true,(15929/50000)⟩⟩, .regular ⟨.polynomial 20,[141, 139, 11],⟨areaIndex (1,3,4),true,(312223/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(312223/1000000)⟩, ⟨areaIndex (1,2,8),true,(15929/50000)⟩, ⟨areaIndex (0,4,5),true,(84277/250000)⟩,
   ⟨areaIndex (0,3,9),true,(310413/1000000)⟩, ⟨areaIndex (0,1,3),true,(61297/200000)⟩, ⟨areaIndex (2,4,5),true,(349319/500000)⟩,
   ⟨areaIndex (0,1,4),true,(37343/200000)⟩, ⟨areaIndex (0,2,8),true,(332199/1000000)⟩, ⟨areaIndex (0,1,8),true,(71239/500000)⟩,
   ⟨areaIndex (2,4,7),true,(1948/15625)⟩, ⟨areaIndex (0,5,8),true,(37777/250000)⟩, ⟨areaIndex (0,1,7),true,(24097/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[132, 130, 19],⟨areaIndex (2,5,8),true,(154059/500000)⟩⟩, .regular ⟨.polynomial 22,[120, 95, 23, 139, 6],⟨areaIndex (0,2,3),false,(426591/500000)⟩⟩,
   .regular ⟨.polynomial 23,[158, 134, 24, 11, 111],⟨areaIndex (0,2,7),true,(25563/250000)⟩⟩, .regular ⟨.polynomial 3,[8, 133, 31, 135, 19],⟨areaIndex (2,4,7),true,(62339/500000)⟩⟩,
   .regular ⟨.polynomial 24,[141, 130, 139, 133, 25],⟨areaIndex (3,5,9),true,(43561/200000)⟩⟩, .regular ⟨.polynomial 4,[161, 128, 155, 10, 121],⟨areaIndex (2,4,8),true,(117/800)⟩⟩,
   .regular ⟨.polynomial 26,[28, 129, 8, 5, 115],⟨areaIndex (0,5,8),true,(30611/200000)⟩⟩, .regular ⟨.polynomial 8,[12, 18, 9, 21, 29, 147, 126],⟨areaIndex (1,5,7),true,(88249/500000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 161, 10, 144, 30, 20, 127],⟨areaIndex (3,5,7),true,(157083/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 162, 145],⟨areaIndex (0,2,3),true,(72063/250000)⟩⟩,
   .regular ⟨.polynomial 10,[160, 3, 133],⟨areaIndex (0,4,5),true,(67811/200000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(67811/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(67811/200000)⟩, ⟨areaIndex (0,4,5),true,(67811/200000)⟩, ⟨areaIndex (0,2,3),true,(72063/250000)⟩,
   ⟨areaIndex (3,5,7),true,(157083/1000000)⟩, ⟨areaIndex (1,5,7),true,(88249/500000)⟩, ⟨areaIndex (0,5,8),true,(30611/200000)⟩,
   ⟨areaIndex (2,4,8),true,(117/800)⟩, ⟨areaIndex (3,5,9),true,(43561/200000)⟩, ⟨areaIndex (2,4,7),true,(62339/500000)⟩,
   ⟨areaIndex (0,2,7),true,(25563/250000)⟩, ⟨areaIndex (0,2,3),false,(426591/500000)⟩, ⟨areaIndex (2,5,8),true,(154059/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[17],⟨areaIndex (2,3,4),false,(150681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[11, 149, 166, 10, 163, 7, 140],⟨areaIndex (4,7,8),true,(24701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 150, 167, 11, 7, 13, 139],⟨areaIndex (5,7,8),true,(61497/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[104, 145, 28, 12, 18, 150, 30],⟨areaIndex (3,7,9),true,(31237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[132, 139, 9, 166, 27, 156, 8],⟨areaIndex (1,7,8),true,(53151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[133, 140, 10, 167, 5, 126],⟨areaIndex (2,5,8),false,(78701/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[134, 141, 11, 168, 21, 144, 13],⟨areaIndex (3,8,9),true,(67009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[107, 141, 167, 32, 182, 20, 163],⟨areaIndex (1,2,7),true,(60041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[133, 16, 160, 0, 28, 27, 170],⟨areaIndex (0,7,8),true,(129621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[104, 151, 4, 1, 21, 159, 148],⟨areaIndex (3,4,7),true,(126269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[116, 13, 154, 158, 185, 26, 182],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[132, 146, 22, 17, 11, 12],⟨areaIndex (0,5,8),true,(15427/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(15427/100000)⟩, ⟨areaIndex (0,1,7),true,(15067/125000)⟩, ⟨areaIndex (3,4,7),true,(126269/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(129621/1000000)⟩, ⟨areaIndex (1,2,7),true,(60041/500000)⟩, ⟨areaIndex (3,8,9),true,(67009/500000)⟩,
   ⟨areaIndex (2,5,8),false,(78701/125000)⟩, ⟨areaIndex (1,7,8),true,(53151/500000)⟩, ⟨areaIndex (3,7,9),true,(31237/250000)⟩,
   ⟨areaIndex (5,7,8),true,(61497/500000)⟩, ⟨areaIndex (4,7,8),true,(24701/250000)⟩, ⟨areaIndex (2,3,4),false,(150681/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 9, 154, 156, 29, 18],⟨areaIndex (2,4,7),true,(124799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[133, 148, 150, 152, 29, 31, 185],⟨areaIndex (0,1,8),true,(142849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[134, 149, 151, 153, 16, 182, 14],⟨areaIndex (0,2,8),true,(20897/62500)⟩⟩, .support 14 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [31, 138] ⟨areaIndex (0,1,4),true,(93479/500000)⟩,
   .regular ⟨.polynomial 15,[158, 14],⟨areaIndex (2,4,5),true,(349327/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 182, 171],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩,
   .regular ⟨.polynomial 17,[183, 178, 14],⟨areaIndex (0,3,9),true,(77737/250000)⟩⟩, .regular ⟨.polynomial 18,[181, 7, 154],⟨areaIndex (0,4,5),true,(34027/100000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 15, 162],⟨areaIndex (1,2,8),true,(39923/125000)⟩⟩, .regular ⟨.polynomial 20,[175, 173, 11],⟨areaIndex (1,3,4),true,(312269/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[166, 164, 19],⟨areaIndex (2,5,8),true,(154497/500000)⟩⟩, .regular ⟨.polynomial 22,[154, 129, 23, 173, 6],⟨areaIndex (0,2,3),false,(53269/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(53269/62500)⟩, ⟨areaIndex (2,5,8),true,(154497/500000)⟩, ⟨areaIndex (1,3,4),true,(312269/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(39923/125000)⟩, ⟨areaIndex (0,4,5),true,(34027/100000)⟩, ⟨areaIndex (0,3,9),true,(77737/250000)⟩,
   ⟨areaIndex (0,1,3),true,(38317/125000)⟩, ⟨areaIndex (2,4,5),true,(349327/500000)⟩, ⟨areaIndex (0,1,4),true,(93479/500000)⟩,
   ⟨areaIndex (0,2,8),true,(20897/62500)⟩, ⟨areaIndex (0,1,8),true,(142849/1000000)⟩, ⟨areaIndex (2,4,7),true,(124799/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[192, 168, 24, 11, 145],⟨areaIndex (0,2,7),true,(103017/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 167, 31, 169, 19],⟨areaIndex (2,4,7),true,(124801/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[175, 164, 173, 167, 25],⟨areaIndex (3,5,9),true,(217833/1000000)⟩⟩, .regular ⟨.polynomial 4,[195, 162, 189, 10, 155],⟨areaIndex (2,4,8),true,(36563/250000)⟩⟩,
   .regular ⟨.polynomial 26,[28, 163, 8, 5, 149],⟨areaIndex (0,5,8),true,(19379/125000)⟩⟩, .regular ⟨.polynomial 8,[12, 18, 9, 21, 29, 181, 160],⟨areaIndex (1,5,7),true,(88821/500000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 195, 10, 178, 30, 20, 161],⟨areaIndex (3,5,7),true,(79081/500000)⟩⟩, .regular ⟨.polynomial 28,[6, 196, 179],⟨areaIndex (0,2,3),true,(289017/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[194, 3, 167],⟨areaIndex (0,4,5),true,(42629/125000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(42629/125000)⟩⟩,
   .regular ⟨.polynomial 13,[17],⟨areaIndex (2,3,4),false,(150673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[11, 183, 200, 10, 197, 7, 174],⟨areaIndex (4,7,8),true,(9881/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(9881/100000)⟩, ⟨areaIndex (2,3,4),false,(150673/500000)⟩, ⟨areaIndex (0,2,5),true,(42629/125000)⟩,
   ⟨areaIndex (0,4,5),true,(42629/125000)⟩, ⟨areaIndex (0,2,3),true,(289017/1000000)⟩, ⟨areaIndex (3,5,7),true,(79081/500000)⟩,
   ⟨areaIndex (1,5,7),true,(88821/500000)⟩, ⟨areaIndex (0,5,8),true,(19379/125000)⟩, ⟨areaIndex (2,4,8),true,(36563/250000)⟩,
   ⟨areaIndex (3,5,9),true,(217833/1000000)⟩, ⟨areaIndex (2,4,7),true,(124801/1000000)⟩, ⟨areaIndex (0,2,7),true,(103017/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 184, 201, 11, 7, 13, 173],⟨areaIndex (5,7,8),true,(123337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[138, 179, 28, 12, 18, 184, 30],⟨areaIndex (3,7,9),true,(31273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[166, 173, 9, 200, 27, 190, 8],⟨areaIndex (1,7,8),true,(21289/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[167, 174, 10, 201, 5, 160],⟨areaIndex (2,5,8),false,(629371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[168, 175, 11, 202, 21, 178, 13],⟨areaIndex (3,8,9),true,(26817/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[141, 175, 201, 32, 216, 20, 197],⟨areaIndex (1,2,7),true,(60089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[167, 16, 194, 0, 28, 27, 204],⟨areaIndex (0,7,8),true,(129947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[138, 185, 4, 1, 21, 193, 182],⟨areaIndex (3,4,7),true,(126281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[150, 13, 188, 192, 219, 26, 216],⟨areaIndex (0,1,7),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[166, 180, 22, 17, 11, 12],⟨areaIndex (0,5,8),true,(38877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 9, 188, 190, 29, 18],⟨areaIndex (2,4,7),true,(7803/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[167, 182, 184, 186, 29, 31, 219],⟨areaIndex (0,1,8),true,(8931/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(8931/62500)⟩, ⟨areaIndex (2,4,7),true,(7803/62500)⟩, ⟨areaIndex (0,5,8),true,(38877/250000)⟩,
   ⟨areaIndex (0,1,7),true,(120543/1000000)⟩, ⟨areaIndex (3,4,7),true,(126281/1000000)⟩, ⟨areaIndex (0,7,8),true,(129947/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(60089/500000)⟩, ⟨areaIndex (3,8,9),true,(26817/200000)⟩, ⟨areaIndex (2,5,8),false,(629371/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(21289/200000)⟩, ⟨areaIndex (3,7,9),true,(31273/250000)⟩, ⟨areaIndex (5,7,8),true,(123337/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[168, 183, 185, 187, 16, 216, 14],⟨areaIndex (0,2,8),true,(33519/100000)⟩⟩, .support 14 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [31, 172] ⟨areaIndex (0,1,4),true,(18699/100000)⟩,
   .regular ⟨.polynomial 15,[192, 14],⟨areaIndex (2,4,5),true,(34933/50000)⟩⟩, .regular ⟨.polynomial 16,[6, 216, 205],⟨areaIndex (0,1,3),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[217, 212, 14],⟨areaIndex (0,3,9),true,(77773/250000)⟩⟩, .regular ⟨.polynomial 18,[215, 7, 188],⟨areaIndex (0,4,5),true,(85377/250000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 15, 196],⟨areaIndex (1,2,8),true,(319623/1000000)⟩⟩, .regular ⟨.polynomial 21,[199, 197, 18],⟨areaIndex (2,5,8),true,(309337/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[187, 162, 22, 206, 5],⟨areaIndex (0,2,3),false,(851961/1000000)⟩⟩, .regular ⟨.polynomial 23,[225, 201, 23, 10, 178],⟨areaIndex (0,2,7),true,(25829/250000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 200, 30, 202, 18],⟨areaIndex (2,4,7),true,(124849/1000000)⟩⟩, .regular ⟨.polynomial 24,[208, 197, 206, 200, 24],⟨areaIndex (3,5,9),true,(43569/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(43569/200000)⟩, ⟨areaIndex (2,4,7),true,(124849/1000000)⟩, ⟨areaIndex (0,2,7),true,(25829/250000)⟩,
   ⟨areaIndex (0,2,3),false,(851961/1000000)⟩, ⟨areaIndex (2,5,8),true,(309337/1000000)⟩, ⟨areaIndex (1,2,8),true,(319623/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(85377/250000)⟩, ⟨areaIndex (0,3,9),true,(77773/250000)⟩, ⟨areaIndex (0,1,3),true,(306543/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(34933/50000)⟩, ⟨areaIndex (0,1,4),true,(18699/100000)⟩, ⟨areaIndex (0,2,8),true,(33519/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 4,[228, 195, 222, 9, 188],⟨areaIndex (2,4,8),true,(146253/1000000)⟩⟩, .regular ⟨.polynomial 26,[27, 196, 7, 5, 182],⟨areaIndex (0,5,8),true,(4869/31250)⟩⟩,
   .regular ⟨.polynomial 8,[11, 17, 8, 20, 28, 214, 193],⟨areaIndex (1,5,7),true,(178063/1000000)⟩⟩, .regular ⟨.polynomial 9,[12, 228, 9, 211, 29, 19, 194],⟨areaIndex (3,5,7),true,(158581/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 229, 212],⟨areaIndex (0,2,3),true,(72329/250000)⟩⟩, .regular ⟨.polynomial 10,[227, 3, 200],⟨areaIndex (0,4,5),true,(21363/62500)⟩⟩,
   .regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(21363/62500)⟩⟩, .regular ⟨.polynomial 13,[16],⟨areaIndex (2,3,4),false,(15067/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[11, 216, 233, 10, 230, 7, 207],⟨areaIndex (4,7,8),true,(98813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 217, 234, 11, 7, 13, 206],⟨areaIndex (5,7,8),true,(123471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[171, 212, 27, 12, 17, 217, 29],⟨areaIndex (3,7,9),true,(25027/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[199, 206, 9, 233, 26, 223, 8],⟨areaIndex (1,7,8),true,(1664/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(1664/15625)⟩, ⟨areaIndex (3,7,9),true,(25027/200000)⟩, ⟨areaIndex (5,7,8),true,(123471/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(98813/1000000)⟩, ⟨areaIndex (2,3,4),false,(15067/50000)⟩, ⟨areaIndex (0,2,5),true,(21363/62500)⟩,
   ⟨areaIndex (0,4,5),true,(21363/62500)⟩, ⟨areaIndex (0,2,3),true,(72329/250000)⟩, ⟨areaIndex (3,5,7),true,(158581/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(178063/1000000)⟩, ⟨areaIndex (0,5,8),true,(4869/31250)⟩, ⟨areaIndex (2,4,8),true,(146253/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[200, 207, 10, 234, 5, 193],⟨areaIndex (2,5,8),false,(314639/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[201, 208, 11, 235, 20, 211, 13],⟨areaIndex (3,8,9),true,(16763/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[174, 208, 234, 31, 249, 19, 230],⟨areaIndex (1,2,7),true,(120207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[200, 16, 227, 0, 27, 26, 237],⟨areaIndex (0,7,8),true,(65029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[182, 12, 220, 224, 251, 24, 248],⟨areaIndex (0,1,7),true,(3767/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[198, 212, 21, 16, 10, 11],⟨areaIndex (0,5,8),true,(31199/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 8, 220, 222, 27, 17],⟨areaIndex (2,4,7),true,(31217/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[199, 214, 216, 218, 27, 29, 251],⟨areaIndex (0,1,8),true,(142903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[200, 215, 217, 219, 15, 248, 13],⟨areaIndex (0,2,8),true,(335517/1000000)⟩⟩, .support 14 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [29, 204] ⟨areaIndex (0,1,4),true,(93497/500000)⟩,
   .regular ⟨.polynomial 15,[224, 13],⟨areaIndex (2,4,5),true,(698663/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 248, 237],⟨areaIndex (0,1,3),true,(19159/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(19159/62500)⟩, ⟨areaIndex (2,4,5),true,(698663/1000000)⟩, ⟨areaIndex (0,1,4),true,(93497/500000)⟩,
   ⟨areaIndex (0,2,8),true,(335517/1000000)⟩, ⟨areaIndex (0,1,8),true,(142903/1000000)⟩, ⟨areaIndex (2,4,7),true,(31217/250000)⟩,
   ⟨areaIndex (0,5,8),true,(31199/200000)⟩, ⟨areaIndex (0,1,7),true,(3767/31250)⟩, ⟨areaIndex (0,7,8),true,(65029/500000)⟩,
   ⟨areaIndex (1,2,7),true,(120207/1000000)⟩, ⟨areaIndex (3,8,9),true,(16763/125000)⟩, ⟨areaIndex (2,5,8),false,(314639/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 17,[249, 244, 13],⟨areaIndex (0,3,9),true,(62227/200000)⟩⟩, .regular ⟨.polynomial 18,[247, 7, 220],⟨areaIndex (0,4,5),true,(68399/200000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 14, 228],⟨areaIndex (1,2,8),true,(319703/1000000)⟩⟩, .regular ⟨.polynomial 21,[231, 229, 17],⟨areaIndex (2,5,8),true,(309471/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[219, 194, 21, 238, 5],⟨areaIndex (0,2,3),false,(425913/500000)⟩⟩, .regular ⟨.polynomial 23,[257, 233, 22, 10, 210],⟨areaIndex (0,2,7),true,(103433/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[239, 228, 237, 231, 22],⟨areaIndex (3,5,9),true,(217849/1000000)⟩⟩, .regular ⟨.polynomial 26,[24, 226, 5, 3, 212],⟨areaIndex (0,5,8),true,(156113/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 15, 6, 17, 25, 244, 223],⟨areaIndex (1,5,7),true,(178223/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 258, 241],⟨areaIndex (0,2,3),true,(289433/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[256, 2, 229],⟨areaIndex (0,4,5),true,(342113/1000000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(342113/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(342113/1000000)⟩, ⟨areaIndex (0,4,5),true,(342113/1000000)⟩, ⟨areaIndex (0,2,3),true,(289433/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(178223/1000000)⟩, ⟨areaIndex (0,5,8),true,(156113/1000000)⟩, ⟨areaIndex (3,5,9),true,(217849/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(103433/1000000)⟩, ⟨areaIndex (0,2,3),false,(425913/500000)⟩, ⟨areaIndex (2,5,8),true,(309471/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(319703/1000000)⟩, ⟨areaIndex (0,4,5),true,(68399/200000)⟩, ⟨areaIndex (0,3,9),true,(62227/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 13,[13],⟨areaIndex (2,3,4),false,(301337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[8, 245, 262, 7, 259, 36, 236],⟨areaIndex (4,7,8),true,(49407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[9, 246, 263, 8, 6, 10, 235],⟨areaIndex (5,7,8),true,(30881/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[200, 241, 23, 9, 14, 246, 25],⟨areaIndex (3,7,9),true,(125149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[228, 235, 8, 262, 23, 252, 7],⟨areaIndex (1,7,8),true,(26629/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[229, 236, 9, 263, 5, 222],⟨areaIndex (2,5,8),false,(629241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[230, 237, 10, 264, 17, 240, 11],⟨areaIndex (3,8,9),true,(134109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[203, 237, 263, 27, 278, 16, 259],⟨areaIndex (1,2,7),true,(15027/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[229, 25, 256, 0, 24, 23, 266],⟨areaIndex (0,7,8),true,(1301/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[226, 240, 17, 44, 9, 10],⟨areaIndex (0,5,8),true,(78093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 7, 248, 250, 23, 45],⟨areaIndex (2,4,7),true,(31219/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[227, 242, 244, 246, 23, 25, 279],⟨areaIndex (0,1,8),true,(17863/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(17863/125000)⟩, ⟨areaIndex (2,4,7),true,(31219/250000)⟩, ⟨areaIndex (0,5,8),true,(78093/500000)⟩,
   ⟨areaIndex (0,7,8),true,(1301/10000)⟩, ⟨areaIndex (1,2,7),true,(15027/125000)⟩, ⟨areaIndex (3,8,9),true,(134109/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(629241/1000000)⟩, ⟨areaIndex (1,7,8),true,(26629/250000)⟩, ⟨areaIndex (3,7,9),true,(125149/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(30881/250000)⟩, ⟨areaIndex (4,7,8),true,(49407/500000)⟩, ⟨areaIndex (2,3,4),false,(301337/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[228, 243, 245, 247, 14, 276, 12],⟨areaIndex (0,2,8),true,(167823/500000)⟩⟩, .regular ⟨.polynomial 15,[251, 11],⟨areaIndex (2,4,5),true,(87333/125000)⟩⟩,
   .regular ⟨.polynomial 17,[275, 270, 10],⟨areaIndex (0,3,9),true,(311149/1000000)⟩⟩, .regular ⟨.polynomial 18,[273, 5, 246],⟨areaIndex (0,4,5),true,(171093/500000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 11, 254],⟨areaIndex (1,2,8),true,(79933/250000)⟩⟩, .regular ⟨.polynomial 21,[257, 255, 14],⟨areaIndex (2,5,8),true,(77381/250000)⟩⟩,
   .regular ⟨.polynomial 22,[245, 220, 18, 264, 4],⟨areaIndex (0,2,3),false,(851773/1000000)⟩⟩, .regular ⟨.polynomial 23,[283, 259, 19, 8, 236],⟨areaIndex (0,2,7),true,(103479/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[265, 254, 263, 257, 19],⟨areaIndex (3,5,9),true,(54463/250000)⟩⟩, .regular ⟨.polynomial 26,[21, 252, 5, 3, 238],⟨areaIndex (0,5,8),true,(19529/125000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 41, 6, 14, 22, 270, 249],⟨areaIndex (1,5,7),true,(35657/200000)⟩⟩, .regular ⟨.polynomial 28,[3, 284, 267],⟨areaIndex (0,2,3),true,(289479/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(289479/1000000)⟩, ⟨areaIndex (1,5,7),true,(35657/200000)⟩, ⟨areaIndex (0,5,8),true,(19529/125000)⟩,
   ⟨areaIndex (3,5,9),true,(54463/250000)⟩, ⟨areaIndex (0,2,7),true,(103479/1000000)⟩, ⟨areaIndex (0,2,3),false,(851773/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(77381/250000)⟩, ⟨areaIndex (1,2,8),true,(79933/250000)⟩, ⟨areaIndex (0,4,5),true,(171093/500000)⟩,
   ⟨areaIndex (0,3,9),true,(311149/1000000)⟩, ⟨areaIndex (2,4,5),true,(87333/125000)⟩, ⟨areaIndex (0,2,8),true,(167823/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 10,[282, 2, 255],⟨areaIndex (0,4,5),true,(42779/125000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(42779/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[7, 270, 287, 6, 4, 8, 259],⟨areaIndex (5,7,8),true,(15443/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[224, 265, 18, 7, 12, 270, 20],⟨areaIndex (3,7,9),true,(62577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[252, 259, 6, 286, 47, 276, 5],⟨areaIndex (1,7,8),true,(106523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[253, 260, 7, 287, 3, 246],⟨areaIndex (2,5,8),false,(629227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[254, 261, 8, 288, 15, 264, 9],⟨areaIndex (3,8,9),true,(134111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[227, 261, 287, 22, 302, 14, 283],⟨areaIndex (1,2,7),true,(6011/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[253, 21, 280, 0, 20, 19, 290],⟨areaIndex (0,7,8),true,(32529/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[250, 264, 15, 68, 7, 8],⟨areaIndex (0,5,8),true,(156261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 7, 272, 274, 20, 69],⟨areaIndex (2,4,7),true,(124879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[251, 266, 268, 270, 11, 299, 9],⟨areaIndex (0,2,8),true,(20981/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(20981/62500)⟩, ⟨areaIndex (2,4,7),true,(124879/1000000)⟩, ⟨areaIndex (0,5,8),true,(156261/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(32529/250000)⟩, ⟨areaIndex (1,2,7),true,(6011/50000)⟩, ⟨areaIndex (3,8,9),true,(134111/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(629227/1000000)⟩, ⟨areaIndex (1,7,8),true,(106523/1000000)⟩, ⟨areaIndex (3,7,9),true,(62577/500000)⟩,
   ⟨areaIndex (5,7,8),true,(15443/125000)⟩, ⟨areaIndex (0,2,5),true,(42779/125000)⟩, ⟨areaIndex (0,4,5),true,(42779/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[297, 292, 8],⟨areaIndex (0,3,9),true,(155577/500000)⟩⟩, .regular ⟨.polynomial 18,[295, 3, 268],⟨areaIndex (0,4,5),true,(342261/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 9, 276],⟨areaIndex (1,2,8),true,(319743/1000000)⟩⟩, .regular ⟨.polynomial 21,[279, 277, 12],⟨areaIndex (2,5,8),true,(38693/125000)⟩⟩,
   .regular ⟨.polynomial 22,[267, 242, 14, 286, 26],⟨areaIndex (0,2,3),false,(851753/1000000)⟩⟩, .regular ⟨.polynomial 23,[305, 281, 15, 6, 258],⟨areaIndex (0,2,7),true,(51749/500000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 273, 4, 2, 259],⟨areaIndex (0,5,8),true,(156279/1000000)⟩⟩, .regular ⟨.polynomial 8,[29, 62, 5, 11, 17, 291, 270],⟨areaIndex (1,5,7),true,(178309/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[302, 1, 275],⟨areaIndex (0,4,5),true,(342279/1000000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (0,2,5),true,(342279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[5, 290, 307, 4, 3, 6, 279],⟨areaIndex (5,7,8),true,(3861/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[244, 285, 14, 5, 10, 290, 16],⟨areaIndex (3,7,9),true,(31289/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(31289/250000)⟩, ⟨areaIndex (5,7,8),true,(3861/31250)⟩, ⟨areaIndex (0,2,5),true,(342279/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(342279/1000000)⟩, ⟨areaIndex (1,5,7),true,(178309/1000000)⟩, ⟨areaIndex (0,5,8),true,(156279/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(51749/500000)⟩, ⟨areaIndex (0,2,3),false,(851753/1000000)⟩, ⟨areaIndex (2,5,8),true,(38693/125000)⟩,
   ⟨areaIndex (1,2,8),true,(319743/1000000)⟩, ⟨areaIndex (0,4,5),true,(342261/1000000)⟩, ⟨areaIndex (0,3,9),true,(155577/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[272, 279, 5, 306, 67, 296, 4],⟨areaIndex (1,7,8),true,(53263/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[273, 280, 6, 307, 3, 266],⟨areaIndex (2,5,8),false,(629221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[246, 280, 306, 17, 321, 11, 302],⟨areaIndex (1,2,7),true,(120221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[272, 16, 299, 0, 39, 15, 309],⟨areaIndex (0,7,8),true,(65061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[269, 283, 12, 87, 6, 7],⟨areaIndex (0,5,8),true,(15629/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 6, 291, 293, 39, 88],⟨areaIndex (2,4,7),true,(1561/12500)⟩⟩,
   .regular ⟨.polynomial 17,[315, 310, 6],⟨areaIndex (0,3,9),true,(77789/250000)⟩⟩, .regular ⟨.polynomial 18,[313, 2, 286],⟨areaIndex (0,4,5),true,(34229/100000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 304, 2],⟨areaIndex (1,2,4),true,(338101/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 8, 295],⟨areaIndex (1,2,8),true,(319747/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[298, 296, 11],⟨areaIndex (2,5,8),true,(19347/62500)⟩⟩, .regular ⟨.polynomial 26,[13, 290, 3, 0, 276],⟨areaIndex (0,5,8),true,(156297/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(156297/1000000)⟩, ⟨areaIndex (2,5,8),true,(19347/62500)⟩, ⟨areaIndex (1,2,8),true,(319747/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(338101/1000000)⟩, ⟨areaIndex (0,4,5),true,(34229/100000)⟩, ⟨areaIndex (0,3,9),true,(77789/250000)⟩,
   ⟨areaIndex (2,4,7),true,(1561/12500)⟩, ⟨areaIndex (0,5,8),true,(15629/100000)⟩, ⟨areaIndex (0,7,8),true,(65061/500000)⟩,
   ⟨areaIndex (1,2,7),true,(120221/1000000)⟩, ⟨areaIndex (2,5,8),false,(629221/1000000)⟩, ⟨areaIndex (1,7,8),true,(53263/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 8,[46, 79, 4, 9, 14, 308, 287],⟨areaIndex (1,5,7),true,(178319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[285, 292, 1, 319, 80, 309, 0],⟨areaIndex (1,7,8),true,(106527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[258, 292, 318, 10, 333, 4, 314],⟨areaIndex (1,2,7),true,(60111/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(60111/500000)⟩, ⟨areaIndex (1,7,8),true,(106527/1000000)⟩, ⟨areaIndex (1,5,7),true,(178319/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(77789/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(338101/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(60111/500000)⟩, ⟨areaIndex (1,2,8),true,(319747/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(106527/1000000)⟩, ⟨areaIndex (2,4,5),true,(87333/125000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmStage0
