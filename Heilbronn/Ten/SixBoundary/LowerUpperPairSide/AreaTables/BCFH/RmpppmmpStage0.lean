module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmpStage0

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(208539047813/250000000000)⟩, ⟨areaIndex (3,4,5),false,(286559739199/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(951496129/1000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(218008132563/250000000000)⟩, ⟨areaIndex (0,1,4),false,(190535146117/250000000000)⟩,
   ⟨areaIndex (0,1,3),false,(19530089143/25000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(213440260801/500000000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(147030451/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(521547/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (208539047813/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (951496129/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (19530089143/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (147030451/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (521547/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 7 2 3 4 5

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 7 2 4 5 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 3 1 4 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 1 4 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 7 0 1 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (0,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,4,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (3,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 7 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 9 0 2 5 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 3 1 4 5 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 0 3 4 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 0 4 7 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 5 8 2 3 4 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,1,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (4,5,8,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (4,5,9) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,2,4,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((1),[(2,4,7),(3,4,7)]), ((-1023/1000),[(2,4,7)]), ((1023/1000),[(2,3,7)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .fan (0,2,4) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 2 1 4 5 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 3 7 0 2 4 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,3,5,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,1,4) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 3 5 1 2 4 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (2,3,5,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (2,3,5) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 30, 14],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 22, 15],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 34, 55, 40, 13],⟨areaIndex (1,2,5),true,(96033/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 17, 33, 27, 7],⟨areaIndex (2,4,8),true,(114723/500000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 18, 34, 23, 8],⟨areaIndex (3,4,8),true,(1622/15625)⟩⟩, .regular ⟨.polynomial 5,[2, 19, 37, 26, 7],⟨areaIndex (1,5,8),true,(114883/500000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 20, 49, 27, 4],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 7,[34, 49, 26, 56, 31, 53, 10],⟨areaIndex (0,4,7),true,(26669/250000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 37, 22, 45, 29, 39, 6],⟨areaIndex (1,5,7),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 9,[24, 48, 0, 36, 40, 35, 13],⟨areaIndex (2,3,7),true,(100599/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 30, 24, 47, 40, 32, 9],⟨areaIndex (2,4,7),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 57, 55, 44, 64, 29, 22],⟨areaIndex (3,5,7),true,(65039/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(65039/500000)⟩, ⟨areaIndex (2,4,7),true,(194549/1000000)⟩, ⟨areaIndex (2,3,7),true,(100599/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(194549/1000000)⟩, ⟨areaIndex (0,4,7),true,(26669/250000)⟩, ⟨areaIndex (0,5,8),true,(101837/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(114883/500000)⟩, ⟨areaIndex (3,4,8),true,(1622/15625)⟩, ⟨areaIndex (2,4,8),true,(114723/500000)⟩,
   ⟨areaIndex (1,2,5),true,(96033/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (1,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 58, 2],⟨areaIndex (0,2,3),true,(286599/1000000)⟩⟩, .regular ⟨.polynomial 13,[56, 6, 27],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 8, 28],⟨areaIndex (1,4,8),false,(558811/1000000)⟩⟩, .regular ⟨.polynomial 15,[17, 11, 29],⟨areaIndex (2,5,8),false,(559131/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 32, 30],⟨areaIndex (3,4,5),true,(18113/62500)⟩⟩, .support 17 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [53, 1] ⟨areaIndex (1,2,5),true,(126509/1000000)⟩,
   .support 18 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [54, 3] ⟨areaIndex (1,2,4),true,(126597/1000000)⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(44387/62500)⟩⟩, .regular ⟨.polynomial 21,[45],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[34, 55, 68, 74, 8, 54, 5],⟨areaIndex (4,5,7),true,(42053/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[35, 56, 69, 75, 66, 53, 18],⟨areaIndex (4,7,8),true,(116429/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(116429/1000000)⟩, ⟨areaIndex (4,5,7),true,(42053/125000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(44387/62500)⟩, ⟨areaIndex (0,2,5),true,(287837/1000000)⟩, ⟨areaIndex (1,2,4),true,(126597/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(126509/1000000)⟩, ⟨areaIndex (3,4,5),true,(18113/62500)⟩, ⟨areaIndex (2,5,8),false,(559131/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(558811/1000000)⟩, ⟨areaIndex (0,4,5),true,(287837/1000000)⟩, ⟨areaIndex (0,2,3),true,(286599/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[35, 55, 16, 76, 11, 63, 51],⟨areaIndex (2,3,7),true,(59863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[35, 0, 71, 74, 18, 46, 41],⟨areaIndex (5,7,8),true,(114049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[35, 15, 18, 75, 71, 51, 43],⟨areaIndex (3,7,9),true,(134047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[34, 41, 20, 70, 33, 32],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 41, 68, 69, 83, 64, 63],⟨areaIndex (1,2,7),true,(11533/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[33, 6, 20, 60, 68, 56, 55],⟨areaIndex (2,3,7),true,(16729/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[34, 44, 24, 60, 85, 39, 38],⟨areaIndex (0,2,8),false,(29813/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[35, 45, 25, 61, 12, 55],⟨areaIndex (2,4,8),true,(232991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[36, 46, 26, 62, 14, 34],⟨areaIndex (2,5,8),false,(62029/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[37, 47, 27, 63, 67, 16],⟨areaIndex (3,4,8),true,(26807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 22, 56, 4, 89, 88, 87],⟨areaIndex (0,1,7),true,(29339/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[37, 12, 57, 24, 85, 15],⟨areaIndex (0,2,7),true,(5927/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(5927/50000)⟩, ⟨areaIndex (0,1,7),true,(29339/250000)⟩, ⟨areaIndex (3,4,8),true,(26807/250000)⟩,
   ⟨areaIndex (2,5,8),false,(62029/125000)⟩, ⟨areaIndex (2,4,8),true,(232991/1000000)⟩, ⟨areaIndex (0,2,8),false,(29813/40000)⟩,
   ⟨areaIndex (2,3,7),true,(16729/125000)⟩, ⟨areaIndex (1,2,7),true,(11533/100000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩,
   ⟨areaIndex (3,7,9),true,(134047/1000000)⟩, ⟨areaIndex (5,7,8),true,(114049/1000000)⟩, ⟨areaIndex (2,3,7),true,(59863/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[38, 50, 57, 4, 16, 22],⟨areaIndex (0,5,8),true,(60729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[39, 51, 58, 5, 18, 41],⟨areaIndex (1,4,8),false,(248111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 12, 58, 60, 65, 21, 4],⟨areaIndex (3,4,7),true,(72009/500000)⟩⟩, .regular ⟨.polynomial 22,[68, 13],⟨areaIndex (1,4,5),true,(713899/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[60, 16],⟨areaIndex (2,4,5),true,(716279/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 87, 11],⟨areaIndex (0,2,3),true,(86343/250000)⟩⟩,
   .regular ⟨.polynomial 25,[88, 82, 15],⟨areaIndex (0,3,9),true,(320047/1000000)⟩⟩, .regular ⟨.polynomial 26,[86, 6, 57],⟨areaIndex (0,4,5),true,(153729/500000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 73, 64],⟨areaIndex (1,2,8),true,(30133/100000)⟩⟩, .regular ⟨.polynomial 28,[76, 74, 21],⟨areaIndex (1,4,8),true,(302429/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[68, 66, 20],⟨areaIndex (2,5,8),true,(300049/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 63, 61],⟨areaIndex (3,4,5),true,(73307/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(73307/250000)⟩, ⟨areaIndex (2,5,8),true,(300049/1000000)⟩, ⟨areaIndex (1,4,8),true,(302429/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(30133/100000)⟩, ⟨areaIndex (0,4,5),true,(153729/500000)⟩, ⟨areaIndex (0,3,9),true,(320047/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(86343/250000)⟩, ⟨areaIndex (2,4,5),true,(716279/1000000)⟩, ⟨areaIndex (1,4,5),true,(713899/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(72009/500000)⟩, ⟨areaIndex (1,4,8),false,(248111/500000)⟩, ⟨areaIndex (0,5,8),true,(60729/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[103, 1, 28, 3, 17],⟨areaIndex (1,2,5),true,(15381/100000)⟩⟩, .regular ⟨.polynomial 32,[58, 28, 29, 76, 8],⟨areaIndex (0,2,3),false,(826497/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[30, 73, 97, 9, 59],⟨areaIndex (2,5,9),true,(52963/500000)⟩⟩, .regular ⟨.polynomial 34,[78, 0, 76, 10, 30],⟨areaIndex (2,4,9),true,(5573/50000)⟩⟩,
   .regular ⟨.polynomial 35,[102, 4, 8, 79, 54],⟨areaIndex (0,3,4),true,(26847/125000)⟩⟩, .regular ⟨.polynomial 3,[34, 67, 7, 12, 57],⟨areaIndex (2,4,8),true,(259077/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[88, 68, 8, 6, 58],⟨areaIndex (3,4,8),true,(116103/1000000)⟩⟩, .regular ⟨.polynomial 36,[14, 72, 3, 7, 55],⟨areaIndex (2,3,4),true,(119039/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 73, 4, 8, 34],⟨areaIndex (4,5,9),true,(649/2000)⟩⟩, .regular ⟨.polynomial 37,[3, 74, 5, 2, 35],⟨areaIndex (4,8,9),true,(121029/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[38, 72, 14, 11, 60],⟨areaIndex (0,5,8),true,(135009/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 73, 19, 12, 61],⟨areaIndex (1,5,8),true,(64801/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(64801/250000)⟩, ⟨areaIndex (0,5,8),true,(135009/1000000)⟩, ⟨areaIndex (4,8,9),true,(121029/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(649/2000)⟩, ⟨areaIndex (2,3,4),true,(119039/1000000)⟩, ⟨areaIndex (3,4,8),true,(116103/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(259077/1000000)⟩, ⟨areaIndex (0,3,4),true,(26847/125000)⟩, ⟨areaIndex (2,4,9),true,(5573/50000)⟩,
   ⟨areaIndex (2,5,9),true,(52963/500000)⟩, ⟨areaIndex (0,2,3),false,(826497/1000000)⟩, ⟨areaIndex (1,2,5),true,(15381/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[4, 51, 12, 31, 86, 91, 62],⟨areaIndex (1,3,7),true,(109663/1000000)⟩⟩, .regular ⟨.polynomial 8,[20, 90, 75, 32, 14, 92, 59],⟨areaIndex (1,5,7),true,(51633/250000)⟩⟩,
   .regular ⟨.polynomial 40,[42, 90, 15, 113, 3, 97, 31],⟨areaIndex (1,5,9),true,(10127/62500)⟩⟩, .regular ⟨.polynomial 41,[23, 88, 6, 102, 0, 7, 42],⟨areaIndex (1,4,9),true,(163137/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 86, 25, 44, 110, 23, 43],⟨areaIndex (0,4,7),true,(180291/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 18, 41, 45, 108, 87, 67],⟨areaIndex (0,7,8),true,(27297/250000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 86, 80, 37, 20, 88, 65],⟨areaIndex (2,4,7),true,(51633/250000)⟩⟩, .regular ⟨.polynomial 44,[84, 20, 15, 83, 92, 81, 45],⟨areaIndex (5,8,9),true,(153331/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[33, 3, 99],⟨areaIndex (0,1,4),true,(390647/1000000)⟩⟩, .regular ⟨.polynomial 13,[112, 10, 83],⟨areaIndex (0,4,5),true,(321009/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[74, 24, 84],⟨areaIndex (1,5,8),false,(121537/250000)⟩⟩, .regular ⟨.polynomial 16,[16, 87, 85],⟨areaIndex (3,4,5),true,(302103/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(302103/1000000)⟩, ⟨areaIndex (1,5,8),false,(121537/250000)⟩, ⟨areaIndex (0,4,5),true,(321009/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(390647/1000000)⟩, ⟨areaIndex (5,8,9),true,(153331/1000000)⟩, ⟨areaIndex (2,4,7),true,(51633/250000)⟩,
   ⟨areaIndex (0,7,8),true,(27297/250000)⟩, ⟨areaIndex (0,4,7),true,(180291/1000000)⟩, ⟨areaIndex (1,4,9),true,(163137/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(10127/62500)⟩, ⟨areaIndex (1,5,7),true,(51633/250000)⟩, ⟨areaIndex (1,3,7),true,(109663/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[86, 14, 4],⟨areaIndex (4,5,9),true,(1148/3125)⟩⟩, .support 17 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [28, 40] ⟨areaIndex (1,2,5),true,(77581/500000)⟩,
   .support 18 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [29, 36] ⟨areaIndex (1,2,4),true,(31033/200000)⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (0,2,5),true,(321009/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,5),false,(697897/1000000)⟩⟩, .regular ⟨.polynomial 21,[21],⟨areaIndex (2,4,5),false,(880961/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[37],⟨areaIndex (2,3,4),false,(283721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[91, 18, 125, 44, 9, 39, 7],⟨areaIndex (4,5,7),true,(17689/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[92, 19, 126, 45, 123, 34, 25],⟨areaIndex (4,7,8),true,(60701/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[31, 51, 127, 45, 22, 34, 97],⟨areaIndex (5,7,8),true,(1231/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[91, 15, 17, 46, 39, 107, 99],⟨areaIndex (3,7,9),true,(146191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[55, 96, 123, 17, 138, 38, 118],⟨areaIndex (1,2,7),true,(118011/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(118011/1000000)⟩, ⟨areaIndex (3,7,9),true,(146191/1000000)⟩, ⟨areaIndex (5,7,8),true,(1231/10000)⟩,
   ⟨areaIndex (4,7,8),true,(60701/500000)⟩, ⟨areaIndex (4,5,7),true,(17689/50000)⟩, ⟨areaIndex (2,3,4),false,(283721/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(880961/1000000)⟩, ⟨areaIndex (2,3,5),false,(697897/1000000)⟩, ⟨areaIndex (0,2,5),true,(321009/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(31033/200000)⟩, ⟨areaIndex (1,2,5),true,(77581/500000)⟩, ⟨areaIndex (4,5,9),true,(1148/3125)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[88, 98, 24, 38, 139, 93, 92],⟨areaIndex (0,2,8),false,(742517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[89, 99, 25, 39, 10, 44],⟨areaIndex (2,4,8),true,(262091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[90, 100, 26, 40, 12, 8],⟨areaIndex (2,5,8),false,(1467/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[91, 101, 27, 41, 121, 15],⟨areaIndex (3,4,8),true,(29787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[92, 102, 28, 42, 24, 15],⟨areaIndex (4,8,9),true,(71617/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 9, 111, 22, 144, 20, 142],⟨areaIndex (0,1,7),true,(124421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 10, 112, 23, 11, 91],⟨areaIndex (3,4,7),false,(991/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 105, 44, 5, 15, 21],⟨areaIndex (0,5,8),true,(143221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[14, 106, 45, 6, 17, 96],⟨areaIndex (1,4,8),false,(471873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[15, 107, 46, 7, 15],⟨areaIndex (2,4,8),false,(60989/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 12, 114, 116, 38, 22, 6],⟨areaIndex (3,4,7),true,(155327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[96, 109, 111, 7, 53, 145, 19],⟨areaIndex (0,2,8),true,(357503/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(357503/1000000)⟩, ⟨areaIndex (3,4,7),true,(155327/1000000)⟩, ⟨areaIndex (2,4,8),false,(60989/125000)⟩,
   ⟨areaIndex (1,4,8),false,(471873/1000000)⟩, ⟨areaIndex (0,5,8),true,(143221/1000000)⟩, ⟨areaIndex (3,4,7),false,(991/2500)⟩,
   ⟨areaIndex (0,1,7),true,(124421/1000000)⟩, ⟨areaIndex (4,8,9),true,(71617/500000)⟩, ⟨areaIndex (3,4,8),true,(29787/250000)⟩,
   ⟨areaIndex (2,5,8),false,(1467/3125)⟩, ⟨areaIndex (2,4,8),true,(262091/1000000)⟩, ⟨areaIndex (0,2,8),false,(742517/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[125, 14],⟨areaIndex (1,4,5),true,(14459/20000)⟩⟩, .regular ⟨.polynomial 23,[117, 16],⟨areaIndex (2,4,5),true,(180313/250000)⟩⟩,
   .regular ⟨.polynomial 25,[144, 138, 15],⟨areaIndex (0,3,9),true,(332191/1000000)⟩⟩, .regular ⟨.polynomial 26,[142, 7, 113],⟨areaIndex (0,4,5),true,(329221/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 129, 120],⟨areaIndex (1,2,8),true,(304011/1000000)⟩⟩, .regular ⟨.polynomial 28,[132, 130, 20],⟨areaIndex (1,4,8),true,(153701/500000)⟩⟩,
   .regular ⟨.polynomial 29,[124, 122, 20],⟨areaIndex (2,5,8),true,(3091/10000)⟩⟩, .regular ⟨.polynomial 30,[15, 119, 117],⟨areaIndex (3,4,5),true,(76287/250000)⟩⟩,
   .regular ⟨.polynomial 47,[118, 15, 36],⟨areaIndex (4,5,9),true,(77913/200000)⟩⟩, .regular ⟨.polynomial 31,[160, 2, 29, 4, 20],⟨areaIndex (1,2,5),true,(85073/500000)⟩⟩,
   .regular ⟨.polynomial 32,[115, 29, 30, 50, 8],⟨areaIndex (0,2,3),false,(16001/20000)⟩⟩, .regular ⟨.polynomial 33,[31, 55, 154, 9, 116],⟨areaIndex (2,5,9),true,(1823/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(1823/15625)⟩, ⟨areaIndex (0,2,3),false,(16001/20000)⟩, ⟨areaIndex (1,2,5),true,(85073/500000)⟩,
   ⟨areaIndex (4,5,9),true,(77913/200000)⟩, ⟨areaIndex (3,4,5),true,(76287/250000)⟩, ⟨areaIndex (2,5,8),true,(3091/10000)⟩,
   ⟨areaIndex (1,4,8),true,(153701/500000)⟩, ⟨areaIndex (1,2,8),true,(304011/1000000)⟩, ⟨areaIndex (0,4,5),true,(329221/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(332191/1000000)⟩, ⟨areaIndex (2,4,5),true,(180313/250000)⟩, ⟨areaIndex (1,4,5),true,(14459/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 48,[32, 128, 12, 130, 21],⟨areaIndex (0,2,7),true,(67209/500000)⟩⟩, .regular ⟨.polynomial 34,[53, 1, 134, 11, 32],⟨areaIndex (2,4,9),true,(29003/250000)⟩⟩,
   .regular ⟨.polynomial 35,[160, 6, 10, 54, 32],⟨areaIndex (0,3,4),true,(225139/1000000)⟩⟩, .regular ⟨.polynomial 49,[36, 7, 14, 55, 33],⟨areaIndex (1,3,4),true,(75717/500000)⟩⟩,
   .regular ⟨.polynomial 50,[37, 7, 15, 2, 34],⟨areaIndex (1,4,9),true,(81909/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 127, 11, 9, 117],⟨areaIndex (3,4,8),true,(61189/500000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 9, 1, 128, 118],⟨areaIndex (4,8,9),true,(153121/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 132, 5, 11, 115],⟨areaIndex (2,3,4),true,(122851/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[40, 130, 16, 13, 38],⟨areaIndex (0,5,8),true,(747/5000)⟩⟩, .regular ⟨.polynomial 5,[11, 131, 20, 14, 39],⟨areaIndex (1,5,8),true,(13581/50000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 56, 14, 34, 144, 149, 40],⟨areaIndex (1,3,7),true,(57371/500000)⟩⟩, .regular ⟨.polynomial 8,[21, 148, 133, 35, 16, 150, 25],⟨areaIndex (1,5,7),true,(218887/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(218887/1000000)⟩, ⟨areaIndex (1,3,7),true,(57371/500000)⟩, ⟨areaIndex (1,5,8),true,(13581/50000)⟩,
   ⟨areaIndex (0,5,8),true,(747/5000)⟩, ⟨areaIndex (2,3,4),true,(122851/1000000)⟩, ⟨areaIndex (4,8,9),true,(153121/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(61189/500000)⟩, ⟨areaIndex (1,4,9),true,(81909/500000)⟩, ⟨areaIndex (1,3,4),true,(75717/500000)⟩,
   ⟨areaIndex (0,3,4),true,(225139/1000000)⟩, ⟨areaIndex (2,4,9),true,(29003/250000)⟩, ⟨areaIndex (0,2,7),true,(67209/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[44, 148, 17, 171, 3, 155, 35],⟨areaIndex (1,5,9),true,(35609/200000)⟩⟩, .regular ⟨.polynomial 41,[24, 146, 16, 160, 0, 5, 44],⟨areaIndex (1,4,9),true,(22449/125000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 144, 27, 46, 168, 24, 45],⟨areaIndex (0,4,7),true,(98779/500000)⟩⟩, .regular ⟨.polynomial 43,[0, 20, 42, 47, 166, 145, 45],⟨areaIndex (0,7,8),true,(123371/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 144, 138, 40, 22, 146, 53],⟨areaIndex (2,4,7),true,(219681/1000000)⟩⟩, .regular ⟨.polynomial 44,[142, 22, 15, 141, 150, 139, 46],⟨areaIndex (5,8,9),true,(16983/100000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 3, 157],⟨areaIndex (0,1,4),true,(414979/1000000)⟩⟩, .regular ⟨.polynomial 52,[18, 4, 2],⟨areaIndex (0,2,4),true,(551657/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[171, 11, 142],⟨areaIndex (0,4,5),true,(1677/5000)⟩⟩, .regular ⟨.polynomial 14,[133, 27, 143],⟨areaIndex (1,5,8),false,(19247/40000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 146, 144],⟨areaIndex (3,4,5),true,(154189/500000)⟩⟩, .regular ⟨.polynomial 46,[145, 16, 5],⟨areaIndex (4,5,9),true,(415951/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(415951/1000000)⟩, ⟨areaIndex (3,4,5),true,(154189/500000)⟩, ⟨areaIndex (1,5,8),false,(19247/40000)⟩,
   ⟨areaIndex (0,4,5),true,(1677/5000)⟩, ⟨areaIndex (0,2,4),true,(551657/1000000)⟩, ⟨areaIndex (0,1,4),true,(414979/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(16983/100000)⟩, ⟨areaIndex (2,4,7),true,(219681/1000000)⟩, ⟨areaIndex (0,7,8),true,(123371/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(98779/500000)⟩, ⟨areaIndex (1,4,9),true,(22449/125000)⟩, ⟨areaIndex (1,5,9),true,(35609/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.support 18 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [31, 39] ⟨areaIndex (1,2,4),true,(163781/1000000)⟩, .support 53 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [8, 42] ⟨areaIndex (2,3,7),true,(134557/1000000)⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (0,2,5),true,(1677/5000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,5),false,(345811/500000)⟩⟩,
   .regular ⟨.polynomial 21,[20],⟨areaIndex (2,4,5),false,(877149/1000000)⟩⟩, .regular ⟨.polynomial 21,[39],⟨areaIndex (2,3,4),false,(69687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[150, 19, 184, 48, 9, 41, 7],⟨areaIndex (4,5,7),true,(3617/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[151, 20, 185, 49, 182, 37, 25],⟨areaIndex (4,7,8),true,(61601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[33, 6, 186, 31, 23, 37, 156],⟨areaIndex (5,7,8),true,(25521/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[150, 16, 18, 32, 42, 166, 158],⟨areaIndex (3,7,9),true,(38151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[114, 155, 182, 18, 197, 41, 177],⟨areaIndex (1,2,7),true,(29583/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[147, 4, 23, 174, 182, 27, 169],⟨areaIndex (2,3,7),true,(135633/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(135633/1000000)⟩, ⟨areaIndex (1,2,7),true,(29583/250000)⟩, ⟨areaIndex (3,7,9),true,(38151/250000)⟩,
   ⟨areaIndex (5,7,8),true,(25521/200000)⟩, ⟨areaIndex (4,7,8),true,(61601/500000)⟩, ⟨areaIndex (4,5,7),true,(3617/10000)⟩,
   ⟨areaIndex (2,3,4),false,(69687/250000)⟩, ⟨areaIndex (2,4,5),false,(877149/1000000)⟩, ⟨areaIndex (2,3,5),false,(345811/500000)⟩,
   ⟨areaIndex (0,2,5),true,(1677/5000)⟩, ⟨areaIndex (2,3,7),true,(134557/1000000)⟩, ⟨areaIndex (1,2,4),true,(163781/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[148, 158, 26, 42, 199, 153, 152],⟨areaIndex (0,2,8),false,(741921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[149, 159, 27, 43, 12, 47],⟨areaIndex (2,4,8),true,(10751/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[150, 160, 28, 44, 40, 9],⟨areaIndex (2,5,8),false,(460809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[151, 161, 29, 45, 35, 16],⟨areaIndex (3,4,8),true,(24701/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[152, 162, 30, 46, 26, 16],⟨areaIndex (4,8,9),true,(32797/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[12, 10, 171, 24, 204, 22, 202],⟨areaIndex (0,1,7),true,(127137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[13, 11, 172, 25, 22, 15],⟨areaIndex (0,2,7),true,(14249/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 12, 173, 26, 13, 152],⟨areaIndex (3,4,7),false,(48871/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 166, 49, 6, 17, 23],⟨areaIndex (0,5,8),true,(153753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[16, 167, 50, 7, 20, 157],⟨areaIndex (1,4,8),false,(460083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[17, 168, 51, 8, 17],⟨areaIndex (2,4,8),false,(475049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 14, 175, 177, 39, 24, 7],⟨areaIndex (3,4,7),true,(6417/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(6417/40000)⟩, ⟨areaIndex (2,4,8),false,(475049/1000000)⟩, ⟨areaIndex (1,4,8),false,(460083/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(153753/1000000)⟩, ⟨areaIndex (3,4,7),false,(48871/125000)⟩, ⟨areaIndex (0,2,7),true,(14249/100000)⟩,
   ⟨areaIndex (0,1,7),true,(127137/1000000)⟩, ⟨areaIndex (4,8,9),true,(32797/200000)⟩, ⟨areaIndex (3,4,8),true,(24701/200000)⟩,
   ⟨areaIndex (2,5,8),false,(460809/1000000)⟩, ⟨areaIndex (2,4,8),true,(10751/40000)⟩, ⟨areaIndex (0,2,8),false,(741921/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[185, 15],⟨areaIndex (1,4,5),true,(145491/200000)⟩⟩, .regular ⟨.polynomial 23,[177, 17],⟨areaIndex (2,4,5),true,(180763/250000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 35, 33],⟨areaIndex (0,2,4),true,(559729/1000000)⟩⟩, .regular ⟨.polynomial 25,[205, 199, 17],⟨areaIndex (0,3,9),true,(84651/250000)⟩⟩,
   .regular ⟨.polynomial 26,[203, 7, 174],⟨areaIndex (0,4,5),true,(339753/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 190, 181],⟨areaIndex (1,2,8),true,(76083/250000)⟩⟩,
   .regular ⟨.polynomial 28,[193, 191, 22],⟨areaIndex (1,4,8),true,(154601/500000)⟩⟩, .regular ⟨.polynomial 29,[185, 183, 22],⟨areaIndex (2,5,8),true,(62721/200000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 180, 178],⟨areaIndex (3,4,5),true,(61901/200000)⟩⟩, .regular ⟨.polynomial 47,[179, 16, 39],⟨areaIndex (4,5,9),true,(85363/200000)⟩⟩,
   .regular ⟨.polynomial 31,[221, 2, 31, 4, 21],⟨areaIndex (1,2,5),true,(176889/1000000)⟩⟩, .regular ⟨.polynomial 32,[176, 31, 32, 51, 9],⟨areaIndex (0,2,3),false,(78627/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(78627/100000)⟩, ⟨areaIndex (1,2,5),true,(176889/1000000)⟩, ⟨areaIndex (4,5,9),true,(85363/200000)⟩,
   ⟨areaIndex (3,4,5),true,(61901/200000)⟩, ⟨areaIndex (2,5,8),true,(62721/200000)⟩, ⟨areaIndex (1,4,8),true,(154601/500000)⟩,
   ⟨areaIndex (1,2,8),true,(76083/250000)⟩, ⟨areaIndex (0,4,5),true,(339753/1000000)⟩, ⟨areaIndex (0,3,9),true,(84651/250000)⟩,
   ⟨areaIndex (0,2,4),true,(559729/1000000)⟩, ⟨areaIndex (2,4,5),true,(180763/250000)⟩, ⟨areaIndex (1,4,5),true,(145491/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 55,[9, 190, 33, 43, 31],⟨areaIndex (0,2,7),true,(71673/500000)⟩⟩, .regular ⟨.polynomial 33,[34, 59, 216, 11, 178],⟨areaIndex (2,5,9),true,(60207/500000)⟩⟩,
   .regular ⟨.polynomial 34,[54, 0, 195, 12, 34],⟨areaIndex (2,4,9),true,(23723/200000)⟩⟩, .regular ⟨.polynomial 35,[12, 6, 10, 55, 34],⟨areaIndex (0,3,4),true,(245087/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[39, 7, 15, 56, 35],⟨areaIndex (1,3,4),true,(6387/40000)⟩⟩, .regular ⟨.polynomial 4,[0, 187, 10, 8, 177],⟨areaIndex (3,4,8),true,(125399/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 8, 52, 188, 178],⟨areaIndex (4,8,9),true,(33729/200000)⟩⟩, .regular ⟨.polynomial 36,[17, 192, 4, 10, 175],⟨areaIndex (2,3,4),true,(124623/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[41, 190, 15, 12, 39],⟨areaIndex (0,5,8),true,(157031/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 191, 20, 13, 40],⟨areaIndex (1,5,8),true,(278839/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 225, 12, 233, 56, 43, 187],⟨areaIndex (1,5,9),true,(190093/1000000)⟩⟩, .regular ⟨.polynomial 39,[3, 59, 14, 36, 205, 210, 42],⟨areaIndex (1,3,7),true,(3691/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(3691/31250)⟩, ⟨areaIndex (1,5,9),true,(190093/1000000)⟩, ⟨areaIndex (1,5,8),true,(278839/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(157031/1000000)⟩, ⟨areaIndex (2,3,4),true,(124623/1000000)⟩, ⟨areaIndex (4,8,9),true,(33729/200000)⟩,
   ⟨areaIndex (3,4,8),true,(125399/1000000)⟩, ⟨areaIndex (1,3,4),true,(6387/40000)⟩, ⟨areaIndex (0,3,4),true,(245087/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(23723/200000)⟩, ⟨areaIndex (2,5,9),true,(60207/500000)⟩, ⟨areaIndex (0,2,7),true,(71673/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 8,[22, 209, 194, 37, 16, 211, 25],⟨areaIndex (1,5,7),true,(226111/1000000)⟩⟩, .regular ⟨.polynomial 41,[24, 206, 15, 220, 2, 5, 45],⟨areaIndex (1,4,9),true,(189463/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 204, 26, 47, 228, 24, 46],⟨areaIndex (0,4,7),true,(207979/1000000)⟩⟩, .regular ⟨.polynomial 43,[0, 19, 43, 48, 226, 205, 46],⟨areaIndex (0,7,8),true,(131327/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 204, 198, 41, 21, 206, 54],⟨areaIndex (2,4,7),true,(3488/15625)⟩⟩, .regular ⟨.polynomial 57,[27, 231, 24, 41, 50, 29, 194],⟨areaIndex (3,5,7),true,(189583/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[203, 22, 15, 202, 211, 200, 48],⟨areaIndex (5,8,9),true,(175231/1000000)⟩⟩, .regular ⟨.polynomial 45,[37, 4, 218],⟨areaIndex (0,1,4),true,(107029/250000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 5, 3],⟨areaIndex (0,2,4),true,(574557/1000000)⟩⟩, .regular ⟨.polynomial 13,[232, 12, 203],⟨areaIndex (0,4,5),true,(343031/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 9, 4],⟨areaIndex (1,3,5),true,(266903/500000)⟩⟩, .regular ⟨.polynomial 14,[195, 28, 205],⟨areaIndex (1,5,8),false,(767/1600)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(767/1600)⟩, ⟨areaIndex (1,3,5),true,(266903/500000)⟩, ⟨areaIndex (0,4,5),true,(343031/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(574557/1000000)⟩, ⟨areaIndex (0,1,4),true,(107029/250000)⟩, ⟨areaIndex (5,8,9),true,(175231/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(189583/1000000)⟩, ⟨areaIndex (2,4,7),true,(3488/15625)⟩, ⟨areaIndex (0,7,8),true,(131327/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(207979/1000000)⟩, ⟨areaIndex (1,4,9),true,(189463/1000000)⟩, ⟨areaIndex (1,5,7),true,(226111/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 16,[18, 208, 206],⟨areaIndex (3,4,5),true,(311399/1000000)⟩⟩, .regular ⟨.polynomial 46,[207, 18, 6],⟨areaIndex (4,5,9),true,(109219/250000)⟩⟩,
   .support 18 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [32, 40] ⟨areaIndex (1,2,4),true,(83731/500000)⟩, .support 53 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [10, 43] ⟨areaIndex (2,3,7),true,(137917/1000000)⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (0,2,5),true,(343031/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,5),false,(688601/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[22],⟨areaIndex (2,4,5),false,(875377/1000000)⟩⟩, .regular ⟨.polynomial 21,[41],⟨areaIndex (2,3,4),false,(69237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[212, 20, 246, 50, 10, 43, 7],⟨areaIndex (4,5,7),true,(365711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[213, 21, 247, 51, 244, 38, 27],⟨areaIndex (4,7,8),true,(12401/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[34, 6, 248, 33, 25, 38, 218],⟨areaIndex (5,7,8),true,(32581/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[212, 18, 20, 34, 43, 228, 220],⟨areaIndex (3,7,9),true,(155191/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(155191/1000000)⟩, ⟨areaIndex (5,7,8),true,(32581/250000)⟩, ⟨areaIndex (4,7,8),true,(12401/100000)⟩,
   ⟨areaIndex (4,5,7),true,(365711/1000000)⟩, ⟨areaIndex (2,3,4),false,(69237/250000)⟩, ⟨areaIndex (2,4,5),false,(875377/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(688601/1000000)⟩, ⟨areaIndex (0,2,5),true,(343031/1000000)⟩, ⟨areaIndex (2,3,7),true,(137917/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(83731/500000)⟩, ⟨areaIndex (4,5,9),true,(109219/250000)⟩, ⟨areaIndex (3,4,5),true,(311399/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[176, 217, 244, 20, 259, 42, 239],⟨areaIndex (1,2,7),true,(118371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[209, 219, 27, 42, 260, 214, 213],⟨areaIndex (0,2,8),false,(148341/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[210, 220, 28, 43, 11, 48],⟨areaIndex (2,4,8),true,(271267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[211, 221, 29, 44, 40, 8],⟨areaIndex (2,5,8),false,(7146/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[212, 222, 30, 45, 35, 15],⟨areaIndex (3,4,8),true,(126063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[213, 223, 31, 46, 27, 15],⟨areaIndex (4,8,9),true,(34643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 9, 232, 25, 265, 22, 263],⟨areaIndex (0,1,7),true,(64301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[12, 10, 233, 26, 22, 14],⟨areaIndex (0,2,7),true,(74259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 11, 234, 27, 12, 213],⟨areaIndex (3,4,7),false,(388499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 227, 49, 6, 268, 25, 266],⟨areaIndex (0,1,8),true,(42611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 228, 50, 7, 17, 24],⟨areaIndex (0,5,8),true,(79667/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[16, 229, 51, 8, 20, 219],⟨areaIndex (1,4,8),false,(227151/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(227151/500000)⟩, ⟨areaIndex (0,5,8),true,(79667/500000)⟩, ⟨areaIndex (0,1,8),true,(42611/200000)⟩,
   ⟨areaIndex (3,4,7),false,(388499/1000000)⟩, ⟨areaIndex (0,2,7),true,(74259/500000)⟩, ⟨areaIndex (0,1,7),true,(64301/500000)⟩,
   ⟨areaIndex (4,8,9),true,(34643/200000)⟩, ⟨areaIndex (3,4,8),true,(126063/1000000)⟩, ⟨areaIndex (2,5,8),false,(7146/15625)⟩,
   ⟨areaIndex (2,4,8),true,(271267/1000000)⟩, ⟨areaIndex (0,2,8),false,(148341/200000)⟩, ⟨areaIndex (1,2,7),true,(118371/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[17, 230, 52, 9, 17],⟨areaIndex (2,4,8),false,(117193/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 14, 237, 239, 41, 24, 8],⟨areaIndex (3,4,7),true,(10181/62500)⟩⟩,
   .regular ⟨.polynomial 22,[247, 15],⟨areaIndex (1,4,5),true,(365087/500000)⟩⟩, .regular ⟨.polynomial 23,[239, 17],⟨areaIndex (2,4,5),true,(36193/50000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 37, 251],⟨areaIndex (0,1,4),true,(429581/1000000)⟩⟩, .regular ⟨.polynomial 54,[9, 38, 36],⟨areaIndex (0,2,4),true,(579729/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[268, 262, 18],⟨areaIndex (0,3,9),true,(341191/1000000)⟩⟩, .regular ⟨.polynomial 26,[266, 8, 237],⟨areaIndex (0,4,5),true,(172667/500000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 253, 244],⟨areaIndex (1,2,8),true,(304371/1000000)⟩⟩, .regular ⟨.polynomial 28,[256, 254, 23],⟨areaIndex (1,4,8),true,(31001/100000)⟩⟩,
   .regular ⟨.polynomial 29,[248, 246, 23],⟨areaIndex (2,5,8),true,(79081/250000)⟩⟩, .regular ⟨.polynomial 30,[18, 243, 241],⟨areaIndex (3,4,5),true,(312063/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(312063/1000000)⟩, ⟨areaIndex (2,5,8),true,(79081/250000)⟩, ⟨areaIndex (1,4,8),true,(31001/100000)⟩,
   ⟨areaIndex (1,2,8),true,(304371/1000000)⟩, ⟨areaIndex (0,4,5),true,(172667/500000)⟩, ⟨areaIndex (0,3,9),true,(341191/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(579729/1000000)⟩, ⟨areaIndex (0,1,4),true,(429581/1000000)⟩, ⟨areaIndex (2,4,5),true,(36193/50000)⟩,
   ⟨areaIndex (1,4,5),true,(365087/500000)⟩, ⟨areaIndex (3,4,7),true,(10181/62500)⟩, ⟨areaIndex (2,4,8),false,(117193/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 47,[242, 18, 41],⟨areaIndex (4,5,9),true,(220723/500000)⟩⟩, .regular ⟨.polynomial 60,[8, 258, 15, 260, 13],⟨areaIndex (0,1,7),true,(131553/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[285, 3, 33, 5, 24],⟨areaIndex (1,2,5),true,(180431/1000000)⟩⟩, .regular ⟨.polynomial 32,[240, 33, 34, 55, 11],⟨areaIndex (0,2,3),false,(389789/500000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 254, 35, 47, 33],⟨areaIndex (0,2,7),true,(149067/1000000)⟩⟩, .regular ⟨.polynomial 33,[36, 62, 280, 13, 242],⟨areaIndex (2,5,9),true,(30629/250000)⟩⟩,
   .regular ⟨.polynomial 34,[58, 0, 259, 14, 36],⟨areaIndex (2,4,9),true,(59967/500000)⟩⟩, .regular ⟨.polynomial 61,[261, 252, 260, 7, 35],⟨areaIndex (3,5,9),true,(248139/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 8, 12, 60, 37],⟨areaIndex (0,3,4),true,(25583/100000)⟩⟩, .regular ⟨.polynomial 49,[42, 9, 18, 61, 38],⟨areaIndex (1,3,4),true,(163649/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 252, 12, 10, 242],⟨areaIndex (3,4,8),true,(127001/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 10, 57, 253, 243],⟨areaIndex (4,8,9),true,(175223/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(175223/1000000)⟩, ⟨areaIndex (3,4,8),true,(127001/1000000)⟩, ⟨areaIndex (1,3,4),true,(163649/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(25583/100000)⟩, ⟨areaIndex (3,5,9),true,(248139/1000000)⟩, ⟨areaIndex (2,4,9),true,(59967/500000)⟩,
   ⟨areaIndex (2,5,9),true,(30629/250000)⟩, ⟨areaIndex (0,2,7),true,(149067/1000000)⟩, ⟨areaIndex (0,2,3),false,(389789/500000)⟩,
   ⟨areaIndex (1,2,5),true,(180431/1000000)⟩, ⟨areaIndex (0,1,7),true,(131553/1000000)⟩, ⟨areaIndex (4,5,9),true,(220723/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[20, 257, 5, 12, 240],⟨areaIndex (2,3,4),true,(125571/1000000)⟩⟩, .regular ⟨.polynomial 38,[44, 255, 17, 14, 42],⟨areaIndex (0,5,8),true,(10077/62500)⟩⟩,
   .regular ⟨.polynomial 5,[11, 256, 23, 15, 43],⟨areaIndex (1,5,8),true,(141511/500000)⟩⟩, .regular ⟨.polynomial 39,[2, 62, 15, 38, 269, 274, 44],⟨areaIndex (1,3,7),true,(7499/62500)⟩⟩,
   .regular ⟨.polynomial 8,[24, 273, 258, 39, 17, 275, 27],⟨areaIndex (1,5,7),true,(114923/500000)⟩⟩, .regular ⟨.polynomial 42,[8, 267, 27, 48, 291, 25, 47],⟨areaIndex (0,4,7),true,(213461/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 19, 44, 49, 289, 268, 47],⟨areaIndex (0,7,8),true,(135611/1000000)⟩⟩, .regular ⟨.polynomial 10,[28, 267, 261, 42, 21, 269, 55],⟨areaIndex (2,4,7),true,(112381/500000)⟩⟩,
   .regular ⟨.polynomial 62,[53, 12, 13, 57, 283, 20, 50],⟨areaIndex (1,4,9),true,(24433/125000)⟩⟩, .regular ⟨.polynomial 57,[29, 295, 25, 53, 52, 31, 258],⟨areaIndex (3,5,7),true,(193771/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[267, 23, 15, 266, 275, 264, 50],⟨areaIndex (5,8,9),true,(88863/500000)⟩⟩, .regular ⟨.polynomial 45,[21, 5, 282],⟨areaIndex (0,1,4),true,(219007/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(219007/500000)⟩, ⟨areaIndex (5,8,9),true,(88863/500000)⟩, ⟨areaIndex (3,5,7),true,(193771/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(24433/125000)⟩, ⟨areaIndex (2,4,7),true,(112381/500000)⟩, ⟨areaIndex (0,7,8),true,(135611/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(213461/1000000)⟩, ⟨areaIndex (1,5,7),true,(114923/500000)⟩, ⟨areaIndex (1,3,7),true,(7499/62500)⟩,
   ⟨areaIndex (1,5,8),true,(141511/500000)⟩, ⟨areaIndex (0,5,8),true,(10077/62500)⟩, ⟨areaIndex (2,3,4),true,(125571/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 52,[19, 6, 4],⟨areaIndex (0,2,4),true,(58729/100000)⟩⟩, .regular ⟨.polynomial 13,[296, 11, 267],⟨areaIndex (0,4,5),true,(10851/31250)⟩⟩,
   .regular ⟨.polynomial 58,[10, 9, 4],⟨areaIndex (1,3,5),true,(543601/1000000)⟩⟩, .regular ⟨.polynomial 14,[259, 29, 269],⟨areaIndex (1,5,8),false,(478567/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 272, 270],⟨areaIndex (3,4,5),true,(313001/1000000)⟩⟩, .regular ⟨.polynomial 46,[271, 17, 6],⟨areaIndex (4,5,9),true,(445949/1000000)⟩⟩,
   .support 18 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [33, 42] ⟨areaIndex (1,2,4),true,(169203/1000000)⟩, .support 53 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [11, 46] ⟨areaIndex (2,3,7),true,(27881/200000)⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (0,2,5),true,(10851/31250)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,5),false,(686999/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[21],⟨areaIndex (2,4,5),false,(874429/1000000)⟩⟩, .regular ⟨.polynomial 21,[43],⟨areaIndex (2,3,4),false,(13807/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(13807/50000)⟩, ⟨areaIndex (2,4,5),false,(874429/1000000)⟩, ⟨areaIndex (2,3,5),false,(686999/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(10851/31250)⟩, ⟨areaIndex (2,3,7),true,(27881/200000)⟩, ⟨areaIndex (1,2,4),true,(169203/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(445949/1000000)⟩, ⟨areaIndex (3,4,5),true,(313001/1000000)⟩, ⟨areaIndex (1,5,8),false,(478567/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(543601/1000000)⟩, ⟨areaIndex (0,4,5),true,(10851/31250)⟩, ⟨areaIndex (0,2,4),true,(58729/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[276, 20, 310, 34, 307, 38, 25],⟨areaIndex (4,7,8),true,(1557/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[33, 5, 311, 32, 11, 45, 8],⟨areaIndex (4,5,7),true,(73627/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[34, 6, 312, 33, 24, 39, 282],⟨areaIndex (5,7,8),true,(65921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[276, 19, 21, 34, 44, 292, 284],⟨areaIndex (3,7,9),true,(156277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[240, 281, 308, 21, 323, 43, 303],⟨areaIndex (1,2,7),true,(14797/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[273, 283, 26, 43, 324, 278, 277],⟨areaIndex (0,2,8),false,(92701/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[274, 284, 27, 44, 11, 50],⟨areaIndex (2,4,8),true,(272397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[275, 285, 28, 45, 40, 8],⟨areaIndex (2,5,8),false,(455653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[276, 286, 29, 46, 34, 15],⟨areaIndex (3,4,8),true,(127331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[277, 287, 30, 47, 24, 15],⟨areaIndex (4,8,9),true,(177439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,0,1, false⟩,[58, 9, 303, 305, 22, 60],⟨areaIndex (0,1,7),true,(833/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[12, 9, 297, 27, 22, 14],⟨areaIndex (0,2,7),true,(151713/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(151713/1000000)⟩, ⟨areaIndex (0,1,7),true,(833/6250)⟩, ⟨areaIndex (4,8,9),true,(177439/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(127331/1000000)⟩, ⟨areaIndex (2,5,8),false,(455653/1000000)⟩, ⟨areaIndex (2,4,8),true,(272397/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(92701/125000)⟩, ⟨areaIndex (1,2,7),true,(14797/125000)⟩, ⟨areaIndex (3,7,9),true,(156277/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(65921/500000)⟩, ⟨areaIndex (4,5,7),true,(73627/200000)⟩, ⟨areaIndex (4,7,8),true,(1557/12500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 10, 298, 28, 12, 277],⟨areaIndex (3,4,7),false,(387137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 291, 50, 6, 332, 25, 330],⟨areaIndex (0,1,8),true,(13613/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 292, 51, 7, 17, 24],⟨areaIndex (0,5,8),true,(8127/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[16, 293, 52, 8, 20, 283],⟨areaIndex (1,4,8),false,(14091/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[17, 294, 53, 9, 17],⟨areaIndex (2,4,8),false,(93021/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 14, 301, 303, 40, 24, 8],⟨areaIndex (3,4,7),true,(32837/200000)⟩⟩,
   .regular ⟨.polynomial 22,[311, 15],⟨areaIndex (1,4,5),true,(182923/250000)⟩⟩, .regular ⟨.polynomial 23,[303, 18],⟨areaIndex (2,4,5),true,(72441/100000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 38, 315],⟨areaIndex (0,1,4),true,(439741/1000000)⟩⟩, .regular ⟨.polynomial 54,[9, 39, 37],⟨areaIndex (0,2,4),true,(36871/62500)⟩⟩,
   .regular ⟨.polynomial 25,[332, 326, 18],⟨areaIndex (0,3,9),true,(342277/1000000)⟩⟩, .regular ⟨.polynomial 26,[330, 8, 301],⟨areaIndex (0,4,5),true,(17427/50000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(17427/50000)⟩, ⟨areaIndex (0,3,9),true,(342277/1000000)⟩, ⟨areaIndex (0,2,4),true,(36871/62500)⟩,
   ⟨areaIndex (0,1,4),true,(439741/1000000)⟩, ⟨areaIndex (2,4,5),true,(72441/100000)⟩, ⟨areaIndex (1,4,5),true,(182923/250000)⟩,
   ⟨areaIndex (3,4,7),true,(32837/200000)⟩, ⟨areaIndex (2,4,8),false,(93021/200000)⟩, ⟨areaIndex (1,4,8),false,(14091/31250)⟩,
   ⟨areaIndex (0,5,8),true,(8127/50000)⟩, ⟨areaIndex (0,1,8),true,(13613/62500)⟩, ⟨areaIndex (3,4,7),false,(387137/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 27,[19, 317, 308],⟨areaIndex (1,2,8),true,(38047/125000)⟩⟩, .regular ⟨.polynomial 28,[320, 318, 24],⟨areaIndex (1,4,8),true,(1941/6250)⟩⟩,
   .regular ⟨.polynomial 29,[312, 310, 23],⟨areaIndex (2,5,8),true,(158921/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 307, 305],⟨areaIndex (3,4,5),true,(313331/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[306, 18, 41],⟨areaIndex (4,5,9),true,(89633/200000)⟩⟩, .regular ⟨.polynomial 60,[8, 322, 15, 324, 13],⟨areaIndex (0,1,7),true,(67809/500000)⟩⟩,
   .regular ⟨.polynomial 31,[349, 3, 33, 5, 24],⟨areaIndex (1,2,5),true,(182371/1000000)⟩⟩, .regular ⟨.polynomial 32,[304, 33, 34, 54, 11],⟨areaIndex (0,2,3),false,(38793/50000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 318, 35, 48, 33],⟨areaIndex (0,2,7),true,(75997/500000)⟩⟩, .regular ⟨.polynomial 33,[36, 62, 344, 13, 306],⟨areaIndex (2,5,9),true,(123659/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[57, 0, 323, 14, 36],⟨areaIndex (2,4,9),true,(120667/1000000)⟩⟩, .regular ⟨.polynomial 61,[325, 316, 324, 7, 35],⟨areaIndex (3,5,9),true,(62323/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(62323/250000)⟩, ⟨areaIndex (2,4,9),true,(120667/1000000)⟩, ⟨areaIndex (2,5,9),true,(123659/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(75997/500000)⟩, ⟨areaIndex (0,2,3),false,(38793/50000)⟩, ⟨areaIndex (1,2,5),true,(182371/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(67809/500000)⟩, ⟨areaIndex (4,5,9),true,(89633/200000)⟩, ⟨areaIndex (3,4,5),true,(313331/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(158921/500000)⟩, ⟨areaIndex (1,4,8),true,(1941/6250)⟩, ⟨areaIndex (1,2,8),true,(38047/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 35,[14, 8, 12, 59, 37],⟨areaIndex (0,3,4),true,(261441/1000000)⟩⟩, .regular ⟨.polynomial 49,[42, 9, 18, 60, 38],⟨areaIndex (1,3,4),true,(165703/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 316, 12, 10, 306],⟨areaIndex (3,4,8),true,(6393/50000)⟩⟩, .regular ⟨.polynomial 51,[13, 10, 54, 317, 307],⟨areaIndex (4,8,9),true,(89249/500000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 321, 5, 12, 304],⟨areaIndex (2,3,4),true,(12609/100000)⟩⟩, .regular ⟨.polynomial 38,[44, 319, 17, 14, 42],⟨areaIndex (0,5,8),true,(163619/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 320, 23, 15, 43],⟨areaIndex (1,5,8),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 39,[2, 62, 15, 38, 333, 338, 44],⟨areaIndex (1,3,7),true,(120961/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[24, 337, 322, 39, 17, 339, 27],⟨areaIndex (1,5,7),true,(232073/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 331, 27, 48, 355, 25, 47],⟨areaIndex (0,4,7),true,(5411/25000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 330, 324, 41, 20, 332, 54],⟨areaIndex (2,4,7),true,(45109/200000)⟩⟩, .regular ⟨.polynomial 62,[52, 11, 12, 56, 346, 19, 49],⟨areaIndex (1,4,9),true,(99647/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(99647/500000)⟩, ⟨areaIndex (2,4,7),true,(45109/200000)⟩, ⟨areaIndex (0,4,7),true,(5411/25000)⟩,
   ⟨areaIndex (1,5,7),true,(232073/1000000)⟩, ⟨areaIndex (1,3,7),true,(120961/1000000)⟩, ⟨areaIndex (1,5,8),true,(57071/200000)⟩,
   ⟨areaIndex (0,5,8),true,(163619/1000000)⟩, ⟨areaIndex (2,3,4),true,(12609/100000)⟩, ⟨areaIndex (4,8,9),true,(89249/500000)⟩,
   ⟨areaIndex (3,4,8),true,(6393/50000)⟩, ⟨areaIndex (1,3,4),true,(165703/1000000)⟩, ⟨areaIndex (0,3,4),true,(261441/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 57,[28, 358, 24, 52, 51, 30, 321],⟨areaIndex (3,5,7),true,(196203/1000000)⟩⟩, .regular ⟨.polynomial 44,[330, 22, 14, 329, 338, 327, 49],⟨areaIndex (5,8,9),true,(44751/250000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 4, 345],⟨areaIndex (0,1,4),true,(222529/500000)⟩⟩, .regular ⟨.polynomial 52,[18, 5, 4],⟨areaIndex (0,2,4),true,(593979/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[359, 10, 330],⟨areaIndex (0,4,5),true,(349619/1000000)⟩⟩, .regular ⟨.polynomial 58,[9, 8, 4],⟨areaIndex (1,3,5),true,(549237/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[322, 28, 332],⟨areaIndex (1,5,8),false,(478017/1000000)⟩⟩, .regular ⟨.polynomial 63,[59, 341, 6],⟨areaIndex (2,3,5),true,(6697/15625)⟩⟩,
   .regular ⟨.polynomial 16,[17, 336, 334],⟨areaIndex (3,4,5),true,(15693/50000)⟩⟩, .regular ⟨.polynomial 46,[335, 17, 7],⟨areaIndex (4,5,9),true,(225251/500000)⟩⟩,
   .support 18 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [33, 42] ⟨areaIndex (1,2,4),true,(85107/500000)⟩, .support 53 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [12, 46] ⟨areaIndex (2,3,7),true,(140191/1000000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(140191/1000000)⟩, ⟨areaIndex (1,2,4),true,(85107/500000)⟩, ⟨areaIndex (4,5,9),true,(225251/500000)⟩,
   ⟨areaIndex (3,4,5),true,(15693/50000)⟩, ⟨areaIndex (2,3,5),true,(6697/15625)⟩, ⟨areaIndex (1,5,8),false,(478017/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(549237/1000000)⟩, ⟨areaIndex (0,4,5),true,(349619/1000000)⟩, ⟨areaIndex (0,2,4),true,(593979/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(222529/500000)⟩, ⟨areaIndex (5,8,9),true,(44751/250000)⟩, ⟨areaIndex (3,5,7),true,(196203/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 19,[7],⟨areaIndex (0,2,5),true,(349619/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,5),false,(34307/50000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (3,4,5),false,(8928/15625)⟩⟩, .regular ⟨.polynomial 21,[22],⟨areaIndex (2,4,5),false,(87391/100000)⟩⟩,
   .regular ⟨.polynomial 21,[44],⟨areaIndex (2,3,4),false,(27559/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[341, 21, 375, 35, 372, 39, 26],⟨areaIndex (4,7,8),true,(124951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[34, 6, 376, 33, 13, 46, 9],⟨areaIndex (4,5,7),true,(92383/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[35, 7, 377, 34, 25, 40, 347],⟨areaIndex (5,7,8),true,(132711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[341, 21, 22, 35, 45, 357, 349],⟨areaIndex (3,7,9),true,(6271/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[337, 347, 26, 43, 388, 342, 341],⟨areaIndex (0,2,8),false,(370771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[338, 348, 27, 44, 11, 50],⟨areaIndex (2,4,8),true,(273149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[339, 349, 28, 45, 40, 7],⟨areaIndex (2,5,8),false,(454621/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(454621/1000000)⟩, ⟨areaIndex (2,4,8),true,(273149/1000000)⟩, ⟨areaIndex (0,2,8),false,(370771/500000)⟩,
   ⟨areaIndex (3,7,9),true,(6271/40000)⟩, ⟨areaIndex (5,7,8),true,(132711/1000000)⟩, ⟨areaIndex (4,5,7),true,(92383/250000)⟩,
   ⟨areaIndex (4,7,8),true,(124951/1000000)⟩, ⟨areaIndex (2,3,4),false,(27559/100000)⟩, ⟨areaIndex (2,4,5),false,(87391/100000)⟩,
   ⟨areaIndex (3,4,5),false,(8928/15625)⟩, ⟨areaIndex (2,3,5),false,(34307/50000)⟩, ⟨areaIndex (0,2,5),true,(349619/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[340, 350, 29, 46, 34, 15],⟨areaIndex (3,4,8),true,(64023/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[341, 351, 30, 47, 25, 15],⟨areaIndex (4,8,9),true,(7189/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,0,1, false⟩,[58, 8, 367, 369, 23, 60],⟨areaIndex (0,1,7),true,(27343/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 8, 361, 28, 23, 14],⟨areaIndex (0,2,7),true,(76721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 9, 362, 29, 11, 13],⟨areaIndex (3,4,7),false,(192753/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 355, 50, 6, 396, 26, 394],⟨areaIndex (0,1,8),true,(221043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 356, 51, 7, 17, 25],⟨areaIndex (0,5,8),true,(82181/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[15, 357, 52, 8, 20, 347],⟨areaIndex (1,4,8),false,(449017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[16, 358, 53, 9, 16],⟨areaIndex (2,4,8),false,(115767/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 13, 365, 367, 40, 24, 8],⟨areaIndex (3,4,7),true,(164901/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[375, 14],⟨areaIndex (1,4,5),true,(732561/1000000)⟩⟩, .regular ⟨.polynomial 23,[367, 17],⟨areaIndex (2,4,5),true,(724801/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(724801/1000000)⟩, ⟨areaIndex (1,4,5),true,(732561/1000000)⟩, ⟨areaIndex (3,4,7),true,(164901/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(115767/250000)⟩, ⟨areaIndex (1,4,8),false,(449017/1000000)⟩, ⟨areaIndex (0,5,8),true,(82181/500000)⟩,
   ⟨areaIndex (0,1,8),true,(221043/1000000)⟩, ⟨areaIndex (3,4,7),false,(192753/500000)⟩, ⟨areaIndex (0,2,7),true,(76721/500000)⟩,
   ⟨areaIndex (0,1,7),true,(27343/200000)⟩, ⟨areaIndex (4,8,9),true,(7189/40000)⟩, ⟨areaIndex (3,4,8),true,(64023/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 59,[9, 38, 379],⟨areaIndex (0,1,4),true,(89231/200000)⟩⟩, .regular ⟨.polynomial 54,[9, 39, 38],⟨areaIndex (0,2,4),true,(595427/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[396, 390, 17],⟨areaIndex (0,3,9),true,(13711/40000)⟩⟩, .regular ⟨.polynomial 26,[394, 8, 365],⟨areaIndex (0,4,5),true,(175181/500000)⟩⟩,
   .regular ⟨.polynomial 28,[383, 381, 22],⟨areaIndex (1,4,8),true,(310951/1000000)⟩⟩, .regular ⟨.polynomial 64,[29, 375, 40],⟨areaIndex (2,3,5),true,(214697/500000)⟩⟩,
   .regular ⟨.polynomial 29,[376, 374, 22],⟨areaIndex (2,5,8),true,(318711/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 371, 369],⟨areaIndex (3,4,5),true,(157023/500000)⟩⟩,
   .regular ⟨.polynomial 47,[370, 18, 42],⟨areaIndex (4,5,9),true,(451729/1000000)⟩⟩, .regular ⟨.polynomial 60,[8, 386, 15, 388, 13],⟨areaIndex (0,1,7),true,(138189/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[413, 3, 33, 69, 24],⟨areaIndex (1,2,5),true,(45869/250000)⟩⟩, .regular ⟨.polynomial 32,[368, 33, 34, 54, 11],⟨areaIndex (0,2,3),false,(773733/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(773733/1000000)⟩, ⟨areaIndex (1,2,5),true,(45869/250000)⟩, ⟨areaIndex (0,1,7),true,(138189/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(451729/1000000)⟩, ⟨areaIndex (3,4,5),true,(157023/500000)⟩, ⟨areaIndex (2,5,8),true,(318711/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(214697/500000)⟩, ⟨areaIndex (1,4,8),true,(310951/1000000)⟩, ⟨areaIndex (0,4,5),true,(175181/500000)⟩,
   ⟨areaIndex (0,3,9),true,(13711/40000)⟩, ⟨areaIndex (0,2,4),true,(595427/1000000)⟩, ⟨areaIndex (0,1,4),true,(89231/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 55,[10, 382, 35, 49, 32],⟨areaIndex (0,2,7),true,(38399/250000)⟩⟩, .regular ⟨.polynomial 33,[36, 62, 408, 13, 370],⟨areaIndex (2,5,9),true,(24863/200000)⟩⟩,
   .regular ⟨.polynomial 34,[57, 0, 387, 14, 36],⟨areaIndex (2,4,9),true,(24217/200000)⟩⟩, .regular ⟨.polynomial 61,[9, 380, 388, 7, 34],⟨areaIndex (3,5,9),true,(250879/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 8, 12, 59, 36],⟨areaIndex (0,3,4),true,(132261/500000)⟩⟩, .regular ⟨.polynomial 49,[42, 9, 18, 60, 37],⟨areaIndex (1,3,4),true,(166863/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 380, 13, 10, 370],⟨areaIndex (3,4,8),true,(128373/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 10, 55, 381, 371],⟨areaIndex (4,8,9),true,(90179/500000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 385, 5, 12, 368],⟨areaIndex (2,3,4),true,(63197/500000)⟩⟩, .regular ⟨.polynomial 38,[44, 383, 17, 14, 41],⟨areaIndex (0,5,8),true,(164981/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 384, 23, 15, 42],⟨areaIndex (1,5,8),true,(143343/500000)⟩⟩, .regular ⟨.polynomial 39,[2, 62, 15, 102, 17, 402, 43],⟨areaIndex (1,3,7),true,(121799/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(121799/1000000)⟩, ⟨areaIndex (1,5,8),true,(143343/500000)⟩, ⟨areaIndex (0,5,8),true,(164981/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(63197/500000)⟩, ⟨areaIndex (4,8,9),true,(90179/500000)⟩, ⟨areaIndex (3,4,8),true,(128373/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(166863/1000000)⟩, ⟨areaIndex (0,3,4),true,(132261/500000)⟩, ⟨areaIndex (3,5,9),true,(250879/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(24217/200000)⟩, ⟨areaIndex (2,5,9),true,(24863/200000)⟩, ⟨areaIndex (0,2,7),true,(38399/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 8,[24, 401, 386, 103, 17, 403, 27],⟨areaIndex (1,5,7),true,(233347/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 395, 27, 48, 419, 25, 47],⟨areaIndex (0,4,7),true,(109059/500000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 394, 388, 105, 21, 396, 55],⟨areaIndex (2,4,7),true,(226049/1000000)⟩⟩, .regular ⟨.polynomial 62,[52, 11, 12, 57, 410, 19, 49],⟨areaIndex (1,4,9),true,(3152/15625)⟩⟩,
   .regular ⟨.polynomial 57,[28, 422, 24, 52, 51, 30, 385],⟨areaIndex (3,5,7),true,(197573/1000000)⟩⟩, .regular ⟨.polynomial 44,[394, 22, 14, 393, 402, 391, 48],⟨areaIndex (5,8,9),true,(44949/250000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 4, 409],⟨areaIndex (0,1,4),true,(449307/1000000)⟩⟩, .regular ⟨.polynomial 52,[18, 5, 4],⟨areaIndex (0,2,4),true,(597763/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[423, 10, 394],⟨areaIndex (0,4,5),true,(350981/1000000)⟩⟩, .regular ⟨.polynomial 58,[9, 8, 4],⟨areaIndex (1,3,5),true,(552719/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[386, 29, 396],⟨areaIndex (1,5,8),false,(238813/500000)⟩⟩, .regular ⟨.polynomial 63,[59, 405, 6],⟨areaIndex (2,3,5),true,(107691/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(107691/250000)⟩, ⟨areaIndex (1,5,8),false,(238813/500000)⟩, ⟨areaIndex (1,3,5),true,(552719/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(350981/1000000)⟩, ⟨areaIndex (0,2,4),true,(597763/1000000)⟩, ⟨areaIndex (0,1,4),true,(449307/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(44949/250000)⟩, ⟨areaIndex (3,5,7),true,(197573/1000000)⟩, ⟨areaIndex (1,4,9),true,(3152/15625)⟩,
   ⟨areaIndex (2,4,7),true,(226049/1000000)⟩, ⟨areaIndex (0,4,7),true,(109059/500000)⟩, ⟨areaIndex (1,5,7),true,(233347/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 16,[17, 400, 398],⟨areaIndex (3,4,5),true,(314373/1000000)⟩⟩, .regular ⟨.polynomial 46,[399, 17, 7],⟨areaIndex (4,5,9),true,(226577/500000)⟩⟩,
   .support 18 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [97, 42] ⟨areaIndex (1,2,4),true,(85389/500000)⟩, .support 53 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [12, 46] ⟨areaIndex (2,3,7),true,(2201/15625)⟩,
   .regular ⟨.polynomial 19,[7],⟨areaIndex (0,2,5),true,(350981/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,5),false,(685627/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (3,4,5),false,(142309/250000)⟩⟩, .regular ⟨.polynomial 21,[22],⟨areaIndex (2,4,5),false,(436803/500000)⟩⟩,
   .regular ⟨.polynomial 21,[44],⟨areaIndex (2,3,4),false,(275199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[405, 21, 439, 35, 436, 40, 26],⟨areaIndex (4,7,8),true,(125203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[34, 6, 440, 33, 13, 46, 9],⟨areaIndex (4,5,7),true,(370369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[35, 7, 441, 34, 25, 40, 411],⟨areaIndex (5,7,8),true,(66617/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(66617/500000)⟩, ⟨areaIndex (4,5,7),true,(370369/1000000)⟩, ⟨areaIndex (4,7,8),true,(125203/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(275199/1000000)⟩, ⟨areaIndex (2,4,5),false,(436803/500000)⟩, ⟨areaIndex (3,4,5),false,(142309/250000)⟩,
   ⟨areaIndex (2,3,5),false,(685627/1000000)⟩, ⟨areaIndex (0,2,5),true,(350981/1000000)⟩, ⟨areaIndex (2,3,7),true,(2201/15625)⟩,
   ⟨areaIndex (1,2,4),true,(85389/500000)⟩, ⟨areaIndex (4,5,9),true,(226577/500000)⟩, ⟨areaIndex (3,4,5),true,(314373/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[405, 21, 22, 35, 45, 421, 413],⟨areaIndex (3,7,9),true,(31409/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[401, 411, 26, 44, 452, 406, 405],⟨areaIndex (0,2,8),false,(148299/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[402, 412, 27, 45, 11, 50],⟨areaIndex (2,4,8),true,(68417/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[403, 413, 28, 46, 40, 7],⟨areaIndex (2,5,8),false,(453953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[404, 414, 29, 47, 34, 15],⟨areaIndex (3,4,8),true,(16061/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[405, 415, 30, 48, 25, 15],⟨areaIndex (4,8,9),true,(181117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,0,1, false⟩,[58, 8, 431, 433, 23, 60],⟨areaIndex (0,1,7),true,(69421/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 8, 425, 28, 23, 14],⟨areaIndex (0,2,7),true,(38613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 9, 426, 29, 11, 13],⟨areaIndex (3,4,7),false,(19199/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 419, 50, 6, 460, 26, 458],⟨areaIndex (0,1,8),true,(55747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 420, 51, 7, 17, 25],⟨areaIndex (0,5,8),true,(165409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[15, 421, 52, 8, 20, 411],⟨areaIndex (1,4,8),false,(44793/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(44793/100000)⟩, ⟨areaIndex (0,5,8),true,(165409/1000000)⟩, ⟨areaIndex (0,1,8),true,(55747/250000)⟩,
   ⟨areaIndex (3,4,7),false,(19199/50000)⟩, ⟨areaIndex (0,2,7),true,(38613/250000)⟩, ⟨areaIndex (0,1,7),true,(69421/500000)⟩,
   ⟨areaIndex (4,8,9),true,(181117/1000000)⟩, ⟨areaIndex (3,4,8),true,(16061/125000)⟩, ⟨areaIndex (2,5,8),false,(453953/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(68417/250000)⟩, ⟨areaIndex (0,2,8),false,(148299/200000)⟩, ⟨areaIndex (3,7,9),true,(31409/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[16, 422, 53, 9, 16],⟨areaIndex (2,4,8),false,(92379/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 13, 429, 431, 40, 24, 8],⟨areaIndex (3,4,7),true,(165333/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[439, 14],⟨areaIndex (1,4,5),true,(183271/250000)⟩⟩, .regular ⟨.polynomial 23,[431, 17],⟨areaIndex (2,4,5),true,(725053/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 38, 443],⟨areaIndex (0,1,4),true,(11249/25000)⟩⟩, .regular ⟨.polynomial 54,[9, 39, 38],⟨areaIndex (0,2,4),true,(598619/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[460, 454, 17],⟨areaIndex (0,3,9),true,(68609/200000)⟩⟩, .regular ⟨.polynomial 26,[458, 8, 429],⟨areaIndex (0,4,5),true,(351409/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[447, 445, 22],⟨areaIndex (1,4,8),true,(311203/1000000)⟩⟩, .regular ⟨.polynomial 64,[29, 439, 40],⟨areaIndex (2,3,5),true,(431437/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[440, 438, 22],⟨areaIndex (2,5,8),true,(159617/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 435, 433],⟨areaIndex (3,4,5),true,(39311/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(39311/125000)⟩, ⟨areaIndex (2,5,8),true,(159617/500000)⟩, ⟨areaIndex (2,3,5),true,(431437/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(311203/1000000)⟩, ⟨areaIndex (0,4,5),true,(351409/1000000)⟩, ⟨areaIndex (0,3,9),true,(68609/200000)⟩,
   ⟨areaIndex (0,2,4),true,(598619/1000000)⟩, ⟨areaIndex (0,1,4),true,(11249/25000)⟩, ⟨areaIndex (2,4,5),true,(725053/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(183271/250000)⟩, ⟨areaIndex (3,4,7),true,(165333/1000000)⟩, ⟨areaIndex (2,4,8),false,(92379/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 47,[434, 18, 42],⟨areaIndex (4,5,9),true,(453913/1000000)⟩⟩, .regular ⟨.polynomial 60,[8, 450, 15, 452, 13],⟨areaIndex (0,1,7),true,(69859/500000)⟩⟩,
   .regular ⟨.polynomial 31,[477, 3, 33, 133, 24],⟨areaIndex (1,2,5),true,(184113/1000000)⟩⟩, .regular ⟨.polynomial 32,[432, 33, 34, 54, 11],⟨areaIndex (0,2,3),false,(96557/125000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 446, 35, 49, 32],⟨areaIndex (0,2,7),true,(154543/1000000)⟩⟩, .regular ⟨.polynomial 33,[36, 62, 472, 13, 434],⟨areaIndex (2,5,9),true,(24939/200000)⟩⟩,
   .regular ⟨.polynomial 34,[57, 0, 451, 14, 36],⟨areaIndex (2,4,9),true,(24267/200000)⟩⟩, .regular ⟨.polynomial 61,[9, 444, 452, 7, 34],⟨areaIndex (3,5,9),true,(10083/40000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 8, 12, 59, 36],⟨areaIndex (0,3,4),true,(133169/500000)⟩⟩, .regular ⟨.polynomial 49,[42, 9, 18, 60, 37],⟨areaIndex (1,3,4),true,(167541/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 444, 13, 10, 434],⟨areaIndex (3,4,8),true,(12869/100000)⟩⟩, .regular ⟨.polynomial 51,[14, 10, 55, 445, 435],⟨areaIndex (4,8,9),true,(36303/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(36303/200000)⟩, ⟨areaIndex (3,4,8),true,(12869/100000)⟩, ⟨areaIndex (1,3,4),true,(167541/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(133169/500000)⟩, ⟨areaIndex (3,5,9),true,(10083/40000)⟩, ⟨areaIndex (2,4,9),true,(24267/200000)⟩,
   ⟨areaIndex (2,5,9),true,(24939/200000)⟩, ⟨areaIndex (0,2,7),true,(154543/1000000)⟩, ⟨areaIndex (0,2,3),false,(96557/125000)⟩,
   ⟨areaIndex (1,2,5),true,(184113/1000000)⟩, ⟨areaIndex (0,1,7),true,(69859/500000)⟩, ⟨areaIndex (4,5,9),true,(453913/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 36,[20, 449, 5, 12, 432],⟨areaIndex (2,3,4),true,(126581/1000000)⟩⟩, .regular ⟨.polynomial 38,[44, 447, 17, 14, 41],⟨areaIndex (0,5,8),true,(10361/62500)⟩⟩,
   .regular ⟨.polynomial 5,[11, 448, 23, 15, 42],⟨areaIndex (1,5,8),true,(71871/250000)⟩⟩, .regular ⟨.polynomial 39,[2, 62, 15, 166, 17, 466, 43],⟨areaIndex (1,3,7),true,(122353/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[24, 465, 450, 167, 17, 467, 27],⟨areaIndex (1,5,7),true,(46819/200000)⟩⟩, .regular ⟨.polynomial 42,[8, 459, 27, 48, 483, 25, 47],⟨areaIndex (0,4,7),true,(21911/100000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 458, 452, 169, 21, 460, 55],⟨areaIndex (2,4,7),true,(45277/200000)⟩⟩, .regular ⟨.polynomial 62,[52, 11, 12, 57, 474, 19, 49],⟨areaIndex (1,4,9),true,(203259/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[28, 486, 24, 52, 51, 30, 449],⟨areaIndex (3,5,7),true,(99231/500000)⟩⟩, .regular ⟨.polynomial 44,[458, 22, 14, 457, 466, 455, 48],⟨areaIndex (5,8,9),true,(22539/125000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 4, 473],⟨areaIndex (0,1,4),true,(112957/250000)⟩⟩, .regular ⟨.polynomial 52,[18, 5, 4],⟨areaIndex (0,2,4),true,(300019/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(300019/500000)⟩, ⟨areaIndex (0,1,4),true,(112957/250000)⟩, ⟨areaIndex (5,8,9),true,(22539/125000)⟩,
   ⟨areaIndex (3,5,7),true,(99231/500000)⟩, ⟨areaIndex (1,4,9),true,(203259/1000000)⟩, ⟨areaIndex (2,4,7),true,(45277/200000)⟩,
   ⟨areaIndex (0,4,7),true,(21911/100000)⟩, ⟨areaIndex (1,5,7),true,(46819/200000)⟩, ⟨areaIndex (1,3,7),true,(122353/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(71871/250000)⟩, ⟨areaIndex (0,5,8),true,(10361/62500)⟩, ⟨areaIndex (2,3,4),true,(126581/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 13,[487, 10, 458],⟨areaIndex (0,4,5),true,(10993/31250)⟩⟩, .regular ⟨.polynomial 58,[9, 8, 4],⟨areaIndex (1,3,5),true,(55491/100000)⟩⟩,
   .regular ⟨.polynomial 14,[450, 29, 460],⟨areaIndex (1,5,8),false,(238687/500000)⟩⟩, .regular ⟨.polynomial 63,[59, 469, 6],⟨areaIndex (2,3,5),true,(216163/500000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 464, 462],⟨areaIndex (3,4,5),true,(31469/100000)⟩⟩, .regular ⟨.polynomial 46,[463, 17, 7],⟨areaIndex (4,5,9),true,(454827/1000000)⟩⟩,
   .support 18 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [161, 42] ⟨areaIndex (1,2,4),true,(85551/500000)⟩, .support 53 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [12, 46] ⟨areaIndex (2,3,7),true,(35353/250000)⟩,
   .regular ⟨.polynomial 19,[7],⟨areaIndex (0,2,5),true,(10993/31250)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,5),false,(68531/100000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (3,4,5),false,(283837/500000)⟩⟩, .regular ⟨.polynomial 21,[22],⟨areaIndex (2,4,5),false,(873419/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(873419/1000000)⟩, ⟨areaIndex (3,4,5),false,(283837/500000)⟩, ⟨areaIndex (2,3,5),false,(68531/100000)⟩,
   ⟨areaIndex (0,2,5),true,(10993/31250)⟩, ⟨areaIndex (2,3,7),true,(35353/250000)⟩, ⟨areaIndex (1,2,4),true,(85551/500000)⟩,
   ⟨areaIndex (4,5,9),true,(454827/1000000)⟩, ⟨areaIndex (3,4,5),true,(31469/100000)⟩, ⟨areaIndex (2,3,5),true,(216163/500000)⟩,
   ⟨areaIndex (1,5,8),false,(238687/500000)⟩, ⟨areaIndex (1,3,5),true,(55491/100000)⟩, ⟨areaIndex (0,4,5),true,(10993/31250)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 21,[44],⟨areaIndex (2,3,4),false,(274947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[469, 21, 503, 35, 500, 40, 26],⟨areaIndex (4,7,8),true,(125359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[34, 6, 504, 33, 13, 46, 9],⟨areaIndex (4,5,7),true,(92721/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[35, 7, 505, 34, 25, 40, 475],⟨areaIndex (5,7,8),true,(3339/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[469, 21, 22, 35, 45, 485, 477],⟨areaIndex (3,7,9),true,(15721/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[465, 475, 26, 44, 516, 470, 469],⟨areaIndex (0,2,8),false,(148293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[466, 476, 27, 45, 11, 50],⟨areaIndex (2,4,8),true,(136999/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[467, 477, 28, 46, 40, 7],⟨areaIndex (2,5,8),false,(226767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[468, 478, 29, 47, 34, 15],⟨areaIndex (3,4,8),true,(64381/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[469, 479, 30, 48, 25, 15],⟨areaIndex (4,8,9),true,(181999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,0,1, false⟩,[58, 8, 495, 497, 23, 60],⟨areaIndex (0,1,7),true,(70053/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 8, 489, 28, 23, 14],⟨areaIndex (0,2,7),true,(155069/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(155069/1000000)⟩, ⟨areaIndex (0,1,7),true,(70053/500000)⟩, ⟨areaIndex (4,8,9),true,(181999/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(64381/500000)⟩, ⟨areaIndex (2,5,8),false,(226767/500000)⟩, ⟨areaIndex (2,4,8),true,(136999/500000)⟩,
   ⟨areaIndex (0,2,8),false,(148293/200000)⟩, ⟨areaIndex (3,7,9),true,(15721/100000)⟩, ⟨areaIndex (5,7,8),true,(3339/25000)⟩,
   ⟨areaIndex (4,5,7),true,(92721/250000)⟩, ⟨areaIndex (4,7,8),true,(125359/1000000)⟩, ⟨areaIndex (2,3,4),false,(274947/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 9, 490, 29, 11, 13],⟨areaIndex (3,4,7),false,(23933/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 483, 50, 6, 524, 26, 522],⟨areaIndex (0,1,8),true,(224151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 484, 51, 7, 17, 25],⟨areaIndex (0,5,8),true,(16603/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[15, 485, 52, 8, 20, 475],⟨areaIndex (1,4,8),false,(223637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 12, 492, 494, 39, 23, 7],⟨areaIndex (3,4,7),true,(165601/1000000)⟩⟩, .regular ⟨.polynomial 22,[502, 13],⟨areaIndex (1,4,5),true,(73341/100000)⟩⟩,
   .regular ⟨.polynomial 23,[494, 16],⟨areaIndex (2,4,5),true,(725209/1000000)⟩⟩, .regular ⟨.polynomial 59,[8, 37, 506],⟨areaIndex (0,1,4),true,(56527/125000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 38, 37],⟨areaIndex (0,2,4),true,(150141/250000)⟩⟩, .regular ⟨.polynomial 25,[523, 517, 16],⟨areaIndex (0,3,9),true,(34321/100000)⟩⟩,
   .regular ⟨.polynomial 26,[521, 7, 492],⟨areaIndex (0,4,5),true,(35203/100000)⟩⟩, .regular ⟨.polynomial 28,[510, 508, 21],⟨areaIndex (1,4,8),true,(311359/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(311359/1000000)⟩, ⟨areaIndex (0,4,5),true,(35203/100000)⟩, ⟨areaIndex (0,3,9),true,(34321/100000)⟩,
   ⟨areaIndex (0,2,4),true,(150141/250000)⟩, ⟨areaIndex (0,1,4),true,(56527/125000)⟩, ⟨areaIndex (2,4,5),true,(725209/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(73341/100000)⟩, ⟨areaIndex (3,4,7),true,(165601/1000000)⟩, ⟨areaIndex (1,4,8),false,(223637/500000)⟩,
   ⟨areaIndex (0,5,8),true,(16603/100000)⟩, ⟨areaIndex (0,1,8),true,(224151/1000000)⟩, ⟨areaIndex (3,4,7),false,(23933/62500)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 64,[28, 502, 39],⟨areaIndex (2,3,5),true,(216437/500000)⟩⟩, .regular ⟨.polynomial 29,[503, 501, 21],⟨areaIndex (2,5,8),true,(7989/25000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 498, 496],⟨areaIndex (3,4,5),true,(157381/500000)⟩⟩, .regular ⟨.polynomial 47,[497, 17, 41],⟨areaIndex (4,5,9),true,(455311/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 513, 14, 515, 12],⟨areaIndex (0,1,7),true,(70317/500000)⟩⟩, .regular ⟨.polynomial 31,[540, 3, 32, 196, 23],⟨areaIndex (1,2,5),true,(184487/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[495, 32, 33, 53, 11],⟨areaIndex (0,2,3),false,(30867/40000)⟩⟩, .regular ⟨.polynomial 55,[10, 509, 34, 48, 31],⟨areaIndex (0,2,7),true,(1241/8000)⟩⟩,
   .regular ⟨.polynomial 33,[35, 61, 535, 13, 497],⟨areaIndex (2,5,9),true,(3123/25000)⟩⟩, .regular ⟨.polynomial 34,[56, 0, 514, 14, 35],⟨areaIndex (2,4,9),true,(121487/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[9, 507, 515, 7, 33],⟨areaIndex (3,5,9),true,(50577/200000)⟩⟩, .regular ⟨.polynomial 35,[14, 8, 12, 58, 35],⟨areaIndex (0,3,4),true,(33431/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(33431/125000)⟩, ⟨areaIndex (3,5,9),true,(50577/200000)⟩, ⟨areaIndex (2,4,9),true,(121487/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(3123/25000)⟩, ⟨areaIndex (0,2,7),true,(1241/8000)⟩, ⟨areaIndex (0,2,3),false,(30867/40000)⟩,
   ⟨areaIndex (1,2,5),true,(184487/1000000)⟩, ⟨areaIndex (0,1,7),true,(70317/500000)⟩, ⟨areaIndex (4,5,9),true,(455311/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(157381/500000)⟩, ⟨areaIndex (2,5,8),true,(7989/25000)⟩, ⟨areaIndex (2,3,5),true,(216437/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 49,[41, 9, 18, 59, 36],⟨areaIndex (1,3,4),true,(167951/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 507, 13, 10, 497],⟨areaIndex (3,4,8),true,(64443/500000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 10, 54, 508, 498],⟨areaIndex (4,8,9),true,(729/4000)⟩⟩, .regular ⟨.polynomial 36,[20, 512, 5, 12, 495],⟨areaIndex (2,3,4),true,(25339/200000)⟩⟩,
   .regular ⟨.polynomial 38,[43, 510, 17, 14, 40],⟨areaIndex (0,5,8),true,(83127/500000)⟩⟩, .regular ⟨.polynomial 5,[11, 511, 23, 15, 41],⟨areaIndex (1,5,8),true,(143989/500000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 61, 15, 229, 17, 529, 42],⟨areaIndex (1,3,7),true,(30677/250000)⟩⟩, .regular ⟨.polynomial 42,[7, 521, 26, 46, 545, 24, 45],⟨areaIndex (0,4,7),true,(219713/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 520, 514, 231, 20, 522, 53],⟨areaIndex (2,4,7),true,(226599/1000000)⟩⟩, .regular ⟨.polynomial 62,[50, 10, 11, 55, 536, 18, 47],⟨areaIndex (1,4,9),true,(204223/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[27, 548, 23, 50, 49, 29, 511],⟨areaIndex (3,5,7),true,(49763/250000)⟩⟩, .regular ⟨.polynomial 44,[520, 21, 13, 519, 528, 517, 46],⟨areaIndex (5,8,9),true,(180639/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(180639/1000000)⟩, ⟨areaIndex (3,5,7),true,(49763/250000)⟩, ⟨areaIndex (1,4,9),true,(204223/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(226599/1000000)⟩, ⟨areaIndex (0,4,7),true,(219713/1000000)⟩, ⟨areaIndex (1,3,7),true,(30677/250000)⟩,
   ⟨areaIndex (1,5,8),true,(143989/500000)⟩, ⟨areaIndex (0,5,8),true,(83127/500000)⟩, ⟨areaIndex (2,3,4),true,(25339/200000)⟩,
   ⟨areaIndex (4,8,9),true,(729/4000)⟩, ⟨areaIndex (3,4,8),true,(64443/500000)⟩, ⟨areaIndex (1,3,4),true,(167951/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 45,[19, 4, 535],⟨areaIndex (0,1,4),true,(453347/1000000)⟩⟩, .regular ⟨.polynomial 52,[17, 5, 4],⟨areaIndex (0,2,4),true,(601437/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[549, 9, 520],⟨areaIndex (0,4,5),true,(176127/500000)⟩⟩, .regular ⟨.polynomial 14,[511, 27, 521],⟨areaIndex (1,5,8),false,(238609/500000)⟩⟩,
   .regular ⟨.polynomial 63,[56, 530, 5],⟨areaIndex (2,3,5),true,(54183/125000)⟩⟩, .regular ⟨.polynomial 16,[15, 525, 523],⟨areaIndex (3,4,5),true,(157443/500000)⟩⟩,
   .regular ⟨.polynomial 46,[524, 15, 6],⟨areaIndex (4,5,9),true,(455889/1000000)⟩⟩, .support 18 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [222, 39] ⟨areaIndex (1,2,4),true,(171297/1000000)⟩,
   .support 53 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [11, 43] ⟨areaIndex (2,3,7),true,(70889/500000)⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (0,2,5),true,(176127/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,5),false,(342557/500000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (3,4,5),false,(70817/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(70817/125000)⟩, ⟨areaIndex (2,3,5),false,(342557/500000)⟩, ⟨areaIndex (0,2,5),true,(176127/500000)⟩,
   ⟨areaIndex (2,3,7),true,(70889/500000)⟩, ⟨areaIndex (1,2,4),true,(171297/1000000)⟩, ⟨areaIndex (4,5,9),true,(455889/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(157443/500000)⟩, ⟨areaIndex (2,3,5),true,(54183/125000)⟩, ⟨areaIndex (1,5,8),false,(238609/500000)⟩,
   ⟨areaIndex (0,4,5),true,(176127/500000)⟩, ⟨areaIndex (0,2,4),true,(601437/1000000)⟩, ⟨areaIndex (0,1,4),true,(453347/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 21,[20],⟨areaIndex (2,4,5),false,(174661/200000)⟩⟩, .regular ⟨.polynomial 21,[42],⟨areaIndex (2,3,4),false,(274791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[530, 19, 564, 33, 561, 38, 24],⟨areaIndex (4,7,8),true,(25091/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[32, 6, 565, 31, 12, 44, 9],⟨areaIndex (4,5,7),true,(185601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[33, 7, 566, 32, 23, 38, 536],⟨areaIndex (5,7,8),true,(133763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[530, 20, 21, 33, 43, 546, 538],⟨areaIndex (3,7,9),true,(157313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[526, 536, 24, 42, 577, 531, 530],⟨areaIndex (0,2,8),false,(370723/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[527, 537, 25, 43, 11, 48],⟨areaIndex (2,4,8),true,(137101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[528, 538, 26, 44, 38, 7],⟨areaIndex (2,5,8),false,(453279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,4, false⟩,[529, 539, 27, 45, 32, 15],⟨areaIndex (3,4,8),true,(12893/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[530, 540, 28, 46, 24, 15],⟨areaIndex (4,8,9),true,(45639/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,1, false⟩,[55, 8, 556, 558, 22, 57],⟨areaIndex (0,1,7),true,(140869/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(140869/1000000)⟩, ⟨areaIndex (4,8,9),true,(45639/250000)⟩, ⟨areaIndex (3,4,8),true,(12893/100000)⟩,
   ⟨areaIndex (2,5,8),false,(453279/1000000)⟩, ⟨areaIndex (2,4,8),true,(137101/500000)⟩, ⟨areaIndex (0,2,8),false,(370723/500000)⟩,
   ⟨areaIndex (3,7,9),true,(157313/1000000)⟩, ⟨areaIndex (5,7,8),true,(133763/1000000)⟩, ⟨areaIndex (4,5,7),true,(185601/500000)⟩,
   ⟨areaIndex (4,7,8),true,(25091/200000)⟩, ⟨areaIndex (2,3,4),false,(274791/1000000)⟩, ⟨areaIndex (2,4,5),false,(174661/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 8, 550, 27, 22, 14],⟨areaIndex (0,2,7),true,(19431/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 9, 551, 28, 11, 13],⟨areaIndex (3,4,7),false,(382197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 544, 48, 6, 585, 25, 583],⟨areaIndex (0,1,8),true,(112429/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 545, 49, 7, 17, 24],⟨areaIndex (0,5,8),true,(166409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[15, 546, 50, 8, 20, 536],⟨areaIndex (1,4,8),false,(111717/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[16, 547, 51, 9, 16],⟨areaIndex (2,4,8),false,(92149/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 13, 554, 556, 38, 24, 8],⟨areaIndex (3,4,7),true,(33153/200000)⟩⟩, .regular ⟨.polynomial 22,[564, 14],⟨areaIndex (1,4,5),true,(733613/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[556, 17],⟨areaIndex (2,4,5),true,(145061/200000)⟩⟩, .regular ⟨.polynomial 59,[9, 37, 568],⟨areaIndex (0,1,4),true,(226791/500000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 38, 37],⟨areaIndex (0,2,4),true,(3761/6250)⟩⟩, .regular ⟨.polynomial 25,[585, 579, 17],⟨areaIndex (0,3,9),true,(343313/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(343313/1000000)⟩, ⟨areaIndex (0,2,4),true,(3761/6250)⟩, ⟨areaIndex (0,1,4),true,(226791/500000)⟩,
   ⟨areaIndex (2,4,5),true,(145061/200000)⟩, ⟨areaIndex (1,4,5),true,(733613/1000000)⟩, ⟨areaIndex (3,4,7),true,(33153/200000)⟩,
   ⟨areaIndex (2,4,8),false,(92149/200000)⟩, ⟨areaIndex (1,4,8),false,(111717/250000)⟩, ⟨areaIndex (0,5,8),true,(166409/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(112429/500000)⟩, ⟨areaIndex (3,4,7),false,(382197/1000000)⟩, ⟨areaIndex (0,2,7),true,(19431/125000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 26,[583, 8, 554],⟨areaIndex (0,4,5),true,(352409/1000000)⟩⟩, .regular ⟨.polynomial 28,[572, 570, 22],⟨areaIndex (1,4,8),true,(62291/200000)⟩⟩,
   .regular ⟨.polynomial 29,[564, 562, 21],⟨areaIndex (2,5,8),true,(319763/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 559, 557],⟨areaIndex (3,4,5),true,(31493/100000)⟩⟩,
   .regular ⟨.polynomial 47,[558, 17, 40],⟨areaIndex (4,5,9),true,(91239/200000)⟩⟩, .regular ⟨.polynomial 60,[7, 574, 14, 576, 12],⟨areaIndex (0,1,7),true,(141193/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[601, 3, 32, 257, 23],⟨areaIndex (1,2,5),true,(92357/500000)⟩⟩, .regular ⟨.polynomial 32,[556, 32, 33, 51, 10],⟨areaIndex (0,2,3),false,(192799/250000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 570, 34, 47, 31],⟨areaIndex (0,2,7),true,(155483/1000000)⟩⟩, .regular ⟨.polynomial 33,[35, 59, 596, 12, 558],⟨areaIndex (2,5,9),true,(125057/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[54, 0, 575, 13, 35],⟨areaIndex (2,4,9),true,(121581/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 7, 10, 55, 34],⟨areaIndex (0,3,4),true,(268131/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(268131/1000000)⟩, ⟨areaIndex (2,4,9),true,(121581/1000000)⟩, ⟨areaIndex (2,5,9),true,(125057/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(155483/1000000)⟩, ⟨areaIndex (0,2,3),false,(192799/250000)⟩, ⟨areaIndex (1,2,5),true,(92357/500000)⟩,
   ⟨areaIndex (0,1,7),true,(141193/1000000)⟩, ⟨areaIndex (4,5,9),true,(91239/200000)⟩, ⟨areaIndex (3,4,5),true,(31493/100000)⟩,
   ⟨areaIndex (2,5,8),true,(319763/1000000)⟩, ⟨areaIndex (1,4,8),true,(62291/200000)⟩, ⟨areaIndex (0,4,5),true,(352409/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 49,[40, 8, 16, 56, 35],⟨areaIndex (1,3,4),true,(84101/500000)⟩⟩, .regular ⟨.polynomial 4,[0, 567, 11, 9, 557],⟨areaIndex (3,4,8),true,(64503/500000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 9, 52, 568, 558],⟨areaIndex (4,8,9),true,(91357/500000)⟩⟩, .regular ⟨.polynomial 36,[18, 572, 4, 11, 555],⟨areaIndex (2,3,4),true,(63383/500000)⟩⟩,
   .regular ⟨.polynomial 38,[42, 570, 15, 13, 39],⟨areaIndex (0,5,8),true,(166547/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 571, 21, 14, 40],⟨areaIndex (1,5,8),true,(72071/250000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 587, 572, 289, 15, 589, 24],⟨areaIndex (1,5,7),true,(234837/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 581, 24, 45, 605, 22, 44],⟨areaIndex (0,4,7),true,(220081/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 580, 574, 291, 18, 582, 52],⟨areaIndex (2,4,7),true,(226731/1000000)⟩⟩, .regular ⟨.polynomial 44,[578, 18, 10, 577, 586, 575, 43],⟨areaIndex (5,8,9),true,(90421/500000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 2, 593],⟨areaIndex (0,1,4),true,(227137/500000)⟩⟩, .regular ⟨.polynomial 13,[606, 6, 577],⟨areaIndex (0,4,5),true,(352547/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(352547/1000000)⟩, ⟨areaIndex (0,1,4),true,(227137/500000)⟩, ⟨areaIndex (5,8,9),true,(90421/500000)⟩,
   ⟨areaIndex (2,4,7),true,(226731/1000000)⟩, ⟨areaIndex (0,4,7),true,(220081/1000000)⟩, ⟨areaIndex (1,5,7),true,(234837/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(72071/250000)⟩, ⟨areaIndex (0,5,8),true,(166547/1000000)⟩, ⟨areaIndex (2,3,4),true,(63383/500000)⟩,
   ⟨areaIndex (4,8,9),true,(91357/500000)⟩, ⟨areaIndex (3,4,8),true,(64503/500000)⟩, ⟨areaIndex (1,3,4),true,(84101/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 16,[10, 580, 578],⟨areaIndex (3,4,5),true,(157503/500000)⟩⟩, .regular ⟨.polynomial 46,[579, 10, 3],⟨areaIndex (4,5,9),true,(114139/250000)⟩⟩,
   .support 18 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [277, 33] ⟨areaIndex (1,2,4),true,(85709/500000)⟩, .support 53 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [6, 37] ⟨areaIndex (2,3,7),true,(142023/1000000)⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (0,2,5),true,(352547/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,5),false,(342497/500000)⟩⟩,
   .regular ⟨.polynomial 21,[14],⟨areaIndex (2,4,5),false,(436617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[23, 3, 617, 22, 7, 34, 6],⟨areaIndex (4,5,7),true,(185699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[581, 11, 12, 23, 32, 597, 589],⟨areaIndex (3,7,9),true,(157377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,4, false⟩,[577, 587, 15, 31, 6, 36],⟨areaIndex (2,4,8),true,(34291/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[3, 2, 596, 13, 3],⟨areaIndex (2,4,7),false,(102209/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 589, 32, 1, 630, 12, 628],⟨areaIndex (0,1,8),true,(56323/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(56323/250000)⟩, ⟨areaIndex (2,4,7),false,(102209/250000)⟩, ⟨areaIndex (2,4,8),true,(34291/125000)⟩,
   ⟨areaIndex (3,7,9),true,(157377/1000000)⟩, ⟨areaIndex (4,5,7),true,(185699/500000)⟩, ⟨areaIndex (2,4,5),false,(436617/500000)⟩,
   ⟨areaIndex (2,3,5),false,(342497/500000)⟩, ⟨areaIndex (0,2,5),true,(352547/1000000)⟩, ⟨areaIndex (2,3,7),true,(142023/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(85709/500000)⟩, ⟨areaIndex (4,5,9),true,(114139/250000)⟩, ⟨areaIndex (3,4,5),true,(157503/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[5, 590, 33, 2, 7, 12],⟨areaIndex (0,5,8),true,(166643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[6, 591, 34, 3, 30, 41],⟨areaIndex (1,5,8),true,(72077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[7, 592, 35, 4, 7],⟨areaIndex (2,4,8),false,(460471/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(460471/1000000)⟩, ⟨areaIndex (1,5,8),true,(72077/250000)⟩, ⟨areaIndex (0,5,8),true,(166643/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(56323/250000)⟩,
   ⟨areaIndex (0,2,5),true,(352547/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(343313/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(166643/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(14797/125000)⟩, ⟨areaIndex (1,2,8),true,(38047/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(733613/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(62291/200000)⟩,
   ⟨areaIndex (1,5,7),true,(234837/1000000)⟩, ⟨areaIndex (1,5,8),true,(72077/250000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(342497/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(226731/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(102209/250000)⟩, ⟨areaIndex (2,4,8),true,(34291/125000)⟩, ⟨areaIndex (2,4,8),false,(460471/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(157503/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(157377/1000000)⟩, ⟨areaIndex (4,5,7),true,(185699/500000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(114139/250000)⟩]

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
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hsub : exported.all (state48.contains) = true := by decide +kernel
  intro e he
  exact hb49 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmpStage0
