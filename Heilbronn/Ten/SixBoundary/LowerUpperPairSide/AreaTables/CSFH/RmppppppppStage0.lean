module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((63897/500000),(335227/500000)), ((14861/125000),(589857/1000000)), ((713113/1000000),(845931/1000000)), ((78443/125000),(907/1000)), ((713113/1000000),(845931/1000000)), ((78443/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((388551/1000000),(19887/31250)), ((280107/1000000),(33963/62500)), ((2743/25000),(113759/250000)), ((58689/125000),(111269/125000)), ((911607/1000000),(1)), ((2427/8000),(582831/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) true, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(608979805383/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(702511362903/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(286887/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(845931/1000000)⟩, ⟨areaIndex (2,3,9),false,(1385377323/8000000000)⟩, ⟨areaIndex (2,3,5),false,(933680491/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(118800451491/125000000000)⟩, ⟨areaIndex (1,4,5),false,(845931/1000000)⟩, ⟨areaIndex (0,4,5),false,(368913046893/500000000000)⟩,
   ⟨areaIndex (0,2,9),false,(607968899601/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(82504584597/125000000000)⟩, ⟨areaIndex (0,1,4),false,(190385709399/250000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(297488637097/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(713113/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(25701976097/200000000000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(154069/1000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(88941941/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(713113/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (608979805383/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (702511362903/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (286887/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (845931/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (1385377323/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (933680491/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (118800451491/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (845931/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (368913046893/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (607968899601/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (82504584597/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (190385709399/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (297488637097/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (713113/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,7) true true
      [((-1),[9]), ((1),[2, 9]), ((1),[3, 8]), ((-1),[2, 3])] (25701976097/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (154069/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (88941941/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (713113/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,0,2,7,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 4 2 3 5 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 4 2 5 8 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 7 2 3 5 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 4 2 3 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 4 2 5 7 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 1 5 0 2 4 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 5 2 7 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 1 7 2 4 5 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 0 3 4 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 8 0 1 7 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 8 1 5 7 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 9 1 4 5 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 3 4 2 5 7 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 7 2 3 5 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 5 8 2 3 4 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 7 8 1 2 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,3,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,4,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,3,5,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,5,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (5,7,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 25, 18],⟨areaIndex (2,3,8),false,(747681/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 26, 17],⟨areaIndex (2,4,8),false,(659931/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 24, 15],⟨areaIndex (2,5,7),false,(20657/62500)⟩⟩, .regular ⟨.polynomial 2,[4, 29, 25],⟨areaIndex (5,7,9),false,(16141/31250)⟩⟩,
   .regular ⟨.polynomial 3,[5, 29, 16],⟨areaIndex (2,8,9),false,(16141/31250)⟩⟩, .regular ⟨.polynomial 4,[55, 51, 54, 52, 16],⟨areaIndex (0,2,5),true,(121157/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[56, 33, 53, 45, 15],⟨areaIndex (1,2,4),true,(123309/1000000)⟩⟩, .regular ⟨.polynomial 6,[57, 31, 1, 46, 16],⟨areaIndex (1,2,5),true,(124693/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[55, 33, 2, 36, 11],⟨areaIndex (0,2,8),true,(118357/1000000)⟩⟩, .regular ⟨.polynomial 8,[56, 32, 0, 38, 7],⟨areaIndex (0,2,7),true,(117173/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 41, 49, 43, 11],⟨areaIndex (1,2,3),true,(5419/50000)⟩⟩, .regular ⟨.polynomial 10,[45, 35, 42, 41, 16],⟨areaIndex (2,4,9),true,(46387/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(46387/250000)⟩, ⟨areaIndex (1,2,3),true,(5419/50000)⟩, ⟨areaIndex (0,2,7),true,(117173/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(118357/1000000)⟩, ⟨areaIndex (1,2,5),true,(124693/1000000)⟩, ⟨areaIndex (1,2,4),true,(123309/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(121157/1000000)⟩, ⟨areaIndex (2,8,9),false,(16141/31250)⟩, ⟨areaIndex (5,7,9),false,(16141/31250)⟩,
   ⟨areaIndex (2,5,7),false,(20657/62500)⟩, ⟨areaIndex (2,4,8),false,(659931/1000000)⟩, ⟨areaIndex (2,3,8),false,(747681/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[45, 35, 44, 37, 11],⟨areaIndex (2,5,7),true,(102307/1000000)⟩⟩, .regular ⟨.polynomial 12,[45, 37, 44, 0, 18],⟨areaIndex (2,7,9),true,(105711/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 9, 2, 39, 38],⟨areaIndex (2,4,8),false,(604723/1000000)⟩⟩, .regular ⟨.polynomial 14,[40, 1, 39, 38, 10],⟨areaIndex (2,5,7),true,(143991/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[63, 36, 61, 50, 1],⟨areaIndex (0,3,4),true,(133363/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 34, 53, 47, 24],⟨areaIndex (2,4,7),true,(119067/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 31, 61, 2, 19],⟨areaIndex (0,5,7),true,(52651/500000)⟩⟩, .regular ⟨.polynomial 18,[11, 32, 54, 3, 20],⟨areaIndex (1,5,7),true,(191767/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[57, 34, 0, 36, 20],⟨areaIndex (1,5,8),true,(135269/1000000)⟩⟩, .regular ⟨.polynomial 20,[58, 33, 0, 36, 27],⟨areaIndex (4,5,8),true,(110251/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 34, 57, 36, 18],⟨areaIndex (1,5,8),true,(31897/200000)⟩⟩, .regular ⟨.polynomial 22,[53, 37, 7, 1, 23],⟨areaIndex (2,5,8),true,(134971/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(134971/1000000)⟩, ⟨areaIndex (1,5,8),true,(31897/200000)⟩, ⟨areaIndex (4,5,8),true,(110251/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(135269/1000000)⟩, ⟨areaIndex (1,5,7),true,(191767/1000000)⟩, ⟨areaIndex (0,5,7),true,(52651/500000)⟩,
   ⟨areaIndex (2,4,7),true,(119067/1000000)⟩, ⟨areaIndex (0,3,4),true,(133363/1000000)⟩, ⟨areaIndex (2,5,7),true,(143991/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(604723/1000000)⟩, ⟨areaIndex (2,7,9),true,(105711/1000000)⟩, ⟨areaIndex (2,5,7),true,(102307/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[54, 37, 8, 39, 25],⟨areaIndex (4,5,7),true,(68837/200000)⟩⟩, .regular ⟨.polynomial 24,[55, 37, 1, 40, 26],⟨areaIndex (4,5,8),true,(75779/500000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 38, 50, 40, 22],⟨areaIndex (2,5,8),true,(150883/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 41, 50, 2, 24],⟨areaIndex (4,7,8),true,(2607/20000)⟩⟩,
   .regular ⟨.polynomial 27,[51, 41, 14, 42, 25],⟨areaIndex (7,8,9),true,(433/4000)⟩⟩, .regular ⟨.polynomial 28,[60, 44, 53, 48, 31],⟨areaIndex (3,5,9),true,(32141/100000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 77, 54, 13, 61, 76, 35],⟨areaIndex (0,4,9),true,(372399/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 0, 43, 78, 55, 76, 26],⟨areaIndex (0,4,5),true,(362141/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[65, 74, 2, 22, 63, 13, 33],⟨areaIndex (0,3,7),true,(159421/1000000)⟩⟩, .regular ⟨.polynomial 32,[3, 26, 57, 71, 64, 70, 38],⟨areaIndex (1,4,9),true,(121897/500000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 0, 47, 27, 58, 70, 41],⟨areaIndex (2,7,9),true,(158463/1000000)⟩⟩, .regular ⟨.polynomial 34,[82, 12, 63, 84, 80, 27, 42],⟨areaIndex (0,2,8),true,(7153/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(7153/40000)⟩, ⟨areaIndex (2,7,9),true,(158463/1000000)⟩, ⟨areaIndex (1,4,9),true,(121897/500000)⟩,
   ⟨areaIndex (0,3,7),true,(159421/1000000)⟩, ⟨areaIndex (0,4,5),true,(362141/1000000)⟩, ⟨areaIndex (0,4,9),true,(372399/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(32141/100000)⟩, ⟨areaIndex (7,8,9),true,(433/4000)⟩, ⟨areaIndex (4,7,8),true,(2607/20000)⟩,
   ⟨areaIndex (2,5,8),true,(150883/1000000)⟩, ⟨areaIndex (4,5,8),true,(75779/500000)⟩, ⟨areaIndex (4,5,7),true,(68837/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[59, 71, 7, 28, 1, 13, 31],⟨areaIndex (1,5,7),true,(200019/1000000)⟩⟩, .regular ⟨.polynomial 36,[52, 78, 61, 73, 25, 0, 40],⟨areaIndex (1,7,9),true,(76437/500000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 11, 58, 32, 83, 71, 41],⟨areaIndex (0,3,8),true,(113403/1000000)⟩⟩, .regular ⟨.polynomial 38,[1, 3, 81, 79, 87, 62, 34],⟨areaIndex (0,1,7),true,(119907/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[53, 80, 2, 13, 75, 63, 35],⟨areaIndex (1,5,7),true,(219849/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 80, 0, 29, 77, 65, 48],⟨areaIndex (2,7,9),true,(81179/500000)⟩⟩,
   .regular ⟨.polynomial 41,[26, 61, 55, 76, 0, 63, 43],⟨areaIndex (3,4,7),true,(101743/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 25, 67, 0, 74, 18, 48],⟨areaIndex (4,7,9),true,(30179/200000)⟩⟩,
   .regular ⟨.polynomial 43,[78, 56, 63, 17, 75, 18, 46],⟨areaIndex (3,5,8),true,(73993/500000)⟩⟩, .regular ⟨.polynomial 44,[37, 16, 80, 68, 84, 59, 46],⟨areaIndex (1,7,8),true,(61699/500000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 90, 1],⟨areaIndex (0,3,5),true,(354389/1000000)⟩⟩, .regular ⟨.polynomial 46,[83, 1, 19],⟨areaIndex (1,4,8),true,(86687/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(86687/250000)⟩, ⟨areaIndex (0,3,5),true,(354389/1000000)⟩, ⟨areaIndex (1,7,8),true,(61699/500000)⟩,
   ⟨areaIndex (3,5,8),true,(73993/500000)⟩, ⟨areaIndex (4,7,9),true,(30179/200000)⟩, ⟨areaIndex (3,4,7),true,(101743/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(81179/500000)⟩, ⟨areaIndex (1,5,7),true,(219849/1000000)⟩, ⟨areaIndex (0,1,7),true,(119907/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(113403/1000000)⟩, ⟨areaIndex (1,7,9),true,(76437/500000)⟩, ⟨areaIndex (1,5,7),true,(200019/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[52, 72, 18],⟨areaIndex (2,3,5),true,(842237/1000000)⟩⟩, .regular ⟨.polynomial 48,[22, 50, 61],⟨areaIndex (2,8,9),false,(458629/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[64, 62, 21],⟨areaIndex (5,7,9),true,(1177/4000)⟩⟩, .regular ⟨.polynomial 50,[72],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[62, 14, 94, 12, 35, 90, 71],⟨areaIndex (3,4,7),true,(28577/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[62, 11, 95, 43, 6, 4, 23],⟨areaIndex (3,5,7),true,(409887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[63, 12, 96, 44, 22, 84, 69],⟨areaIndex (4,5,7),true,(378331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[63, 29, 99, 100, 22, 2, 1],⟨areaIndex (3,7,8),true,(160831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[64, 30, 100, 101, 98, 12, 5],⟨areaIndex (7,8,9),true,(3927/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[64, 2, 16, 93, 46, 91, 8],⟨areaIndex (2,3,7),true,(50233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[65, 3, 17, 94, 97, 46, 82],⟨areaIndex (2,7,9),true,(293/1600)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[66, 33, 36, 11, 48, 93, 10],⟨areaIndex (2,3,8),true,(208901/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(208901/500000)⟩, ⟨areaIndex (2,7,9),true,(293/1600)⟩, ⟨areaIndex (2,3,7),true,(50233/250000)⟩,
   ⟨areaIndex (7,8,9),true,(3927/31250)⟩, ⟨areaIndex (3,7,8),true,(160831/1000000)⟩, ⟨areaIndex (4,5,7),true,(378331/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(409887/1000000)⟩, ⟨areaIndex (3,4,7),true,(28577/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (5,7,9),true,(1177/4000)⟩, ⟨areaIndex (2,8,9),false,(458629/1000000)⟩, ⟨areaIndex (2,3,5),true,(842237/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[8, 15, 33, 0, 8],⟨areaIndex (2,3,8),false,(608131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[0, 5, 84, 3, 12, 34],⟨areaIndex (2,5,7),true,(89327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[63, 11, 3, 0, 63],⟨areaIndex (2,5,7),false,(225137/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(225137/1000000)⟩, ⟨areaIndex (2,5,7),true,(89327/500000)⟩, ⟨areaIndex (2,3,8),false,(608131/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def zeroTest : BaryTest := ⟨(2,9,8), 7,5,7, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (2,8,9),false,(458629/1000000)⟩, ⟨areaIndex (7,8,9),true,(3927/31250)⟩, ⟨areaIndex (2,7,9),true,(293/1600)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),false,(225137/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(1177/4000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hsub : zeroInputs.all (state5.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb6 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-206716997/28664312500) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppppppStage0
