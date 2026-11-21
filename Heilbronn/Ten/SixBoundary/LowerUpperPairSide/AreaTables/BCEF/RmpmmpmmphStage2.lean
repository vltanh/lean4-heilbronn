module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpH-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmphStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((697543/2000000),(108201/200000)), ((142807/1000000),(277799/1000000)), ((7263/12500),(880923/1000000)), ((632301/1000000),(907/1000)), ((142807/1000000),(277799/1000000)), ((402569/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((94483/200000),(761583/1000000)), ((7509/31250),(269687/500000)), ((22807/40000),(848209/1000000)), ((24137/40000),(845143/1000000)), ((29671/40000),(1)), ((31499/250000),(457347/1000000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (5,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(242875945763/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(816437331/1000000000)⟩, ⟨areaIndex (1,4,9),false,(857193/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(277799/1000000)⟩, ⟨areaIndex (1,3,9),false,(167367790443/250000000000)⟩, ⟨areaIndex (1,3,5),false,(986718949/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(857193/1000000)⟩, ⟨areaIndex (1,2,3),false,(167367803/250000000)⟩, ⟨areaIndex (0,5,9),false,(1302457/2000000)⟩,
   ⟨areaIndex (0,3,5),false,(1302457/2000000)⟩, ⟨areaIndex (0,3,4),false,(1221477005387/2000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(142807/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(757124054237/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(722201/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(6024081331/40000000000)⟩, ⟨areaIndex (0,5,7),true,(24956078239/200000000000)⟩,
   ⟨areaIndex (0,4,8),true,(177218241863/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(108534520571/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(1918397979/12500000000)⟩, ⟨areaIndex (0,2,4),true,(68790751167/200000000000)⟩,
   ⟨areaIndex (0,2,3),true,(12837837017/25000000000)⟩, ⟨areaIndex (0,1,9),true,(6150724009/31250000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(142807/1000000)⟩, ⟨areaIndex (0,1,3),true,(778522994613/2000000000000)⟩, ⟨areaIndex (0,1,2),true,(211523636863/2000000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (242875945763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (816437331/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (857193/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (277799/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (167367790443/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (986718949/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (857193/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (167367803/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (1302457/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (1302457/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (1221477005387/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (142807/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (757124054237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (722201/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (6024081331/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (24956078239/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (177218241863/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (108534520571/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (1918397979/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (68790751167/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (12837837017/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (6150724009/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (142807/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (778522994613/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (211523636863/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (1,3,4) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 0 2 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 0 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 4 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 0 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 0 3 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 4 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 1 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (1,2,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 3 2 4 5 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 3 2 5 7 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 8 0 2 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,4,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 7 0 1 3 4

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 8 1 2 3 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[39, 36, 16],⟨areaIndex (0,3,4),true,(181609/500000)⟩⟩, .regular ⟨.polynomial 0,[11, 40, 17],⟨areaIndex (0,4,8),false,(424739/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[41, 36, 17],⟨areaIndex (0,3,5),true,(168301/500000)⟩⟩, .regular ⟨.polynomial 2,[40, 36, 15],⟨areaIndex (0,4,9),true,(403069/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[39, 37, 15],⟨areaIndex (0,5,9),true,(15539/50000)⟩⟩, .regular ⟨.polynomial 4,[11, 31, 21],⟨areaIndex (1,4,8),false,(671193/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[52, 22, 45, 35, 16],⟨areaIndex (1,3,8),true,(169247/1000000)⟩⟩, .regular ⟨.polynomial 6,[49, 23, 46, 31, 17],⟨areaIndex (2,3,8),true,(183873/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[49, 25, 46, 32, 18],⟨areaIndex (2,4,5),true,(79027/500000)⟩⟩, .regular ⟨.polynomial 8,[52, 29, 5, 39, 11],⟨areaIndex (0,2,9),true,(6737/62500)⟩⟩,
   .regular ⟨.polynomial 9,[28, 56, 43, 42, 0, 37, 14],⟨areaIndex (0,2,7),true,(21561/200000)⟩⟩, .regular ⟨.polynomial 10,[22, 57, 44, 39, 6, 38, 15],⟨areaIndex (0,5,7),true,(202423/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(202423/1000000)⟩, ⟨areaIndex (0,2,7),true,(21561/200000)⟩, ⟨areaIndex (0,2,9),true,(6737/62500)⟩,
   ⟨areaIndex (2,4,5),true,(79027/500000)⟩, ⟨areaIndex (2,3,8),true,(183873/1000000)⟩, ⟨areaIndex (1,3,8),true,(169247/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(671193/1000000)⟩, ⟨areaIndex (0,5,9),true,(15539/50000)⟩, ⟨areaIndex (0,4,9),true,(403069/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(168301/500000)⟩, ⟨areaIndex (0,4,8),false,(424739/1000000)⟩, ⟨areaIndex (0,3,4),true,(181609/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[34, 5, 31, 41, 33, 39, 19],⟨areaIndex (4,7,8),true,(162593/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 34, 28, 54, 52, 4, 14],⟨areaIndex (0,5,8),true,(17221/100000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 33, 30, 3, 53, 36, 12],⟨areaIndex (2,3,7),true,(123497/1000000)⟩⟩, .regular ⟨.polynomial 14,[32, 46, 40, 0, 43, 37, 21],⟨areaIndex (2,5,7),true,(112807/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[45, 35, 32, 47, 9, 38, 10],⟨areaIndex (2,3,7),true,(34101/250000)⟩⟩, .regular ⟨.polynomial 16,[56, 3, 32],⟨areaIndex (0,3,5),true,(35821/100000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 51, 29],⟨areaIndex (0,5,9),true,(388423/1000000)⟩⟩, .regular ⟨.polynomial 18,[50, 46, 2],⟨areaIndex (1,2,3),true,(80601/250000)⟩⟩,
   .regular ⟨.polynomial 19,[42, 39, 7],⟨areaIndex (2,4,8),true,(348593/1000000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (1,2,5),true,(80601/250000)⟩⟩,
   .regular ⟨.polynomial 21,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[47],⟨areaIndex (2,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(80601/250000)⟩,
   ⟨areaIndex (2,4,8),true,(348593/1000000)⟩, ⟨areaIndex (1,2,3),true,(80601/250000)⟩, ⟨areaIndex (0,5,9),true,(388423/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(35821/100000)⟩, ⟨areaIndex (2,3,7),true,(34101/250000)⟩, ⟨areaIndex (2,5,7),true,(112807/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(123497/1000000)⟩, ⟨areaIndex (0,5,8),true,(17221/100000)⟩, ⟨areaIndex (4,7,8),true,(162593/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[33, 39, 10, 63, 34, 62],⟨areaIndex (0,4,8),false,(211511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[34, 40, 11, 64, 70, 31, 50],⟨areaIndex (1,4,8),false,(571579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[35, 41, 12, 65, 70, 31],⟨areaIndex (1,5,8),false,(345809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[36, 42, 13, 66, 68, 28, 18],⟨areaIndex (2,4,8),false,(255781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[36, 39, 61, 16, 75, 6, 58],⟨areaIndex (1,2,7),true,(63791/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[30, 45, 8, 21, 69, 11, 67],⟨areaIndex (0,5,8),true,(53281/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[2, 17, 49, 52, 54, 22],⟨areaIndex (2,3,7),true,(159593/1000000)⟩⟩, .regular ⟨.polynomial 1,[70, 1, 46],⟨areaIndex (0,3,5),true,(99781/250000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 59, 1],⟨areaIndex (1,2,3),true,(15207/40000)⟩⟩, .regular ⟨.polynomial 24,[77, 56, 1, 11, 38],⟨areaIndex (0,2,5),true,(195821/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 80, 67, 62, 15, 61, 38],⟨areaIndex (0,5,7),true,(26651/125000)⟩⟩, .regular ⟨.polynomial 25,[26, 28, 48, 2, 14, 63, 41],⟨areaIndex (2,5,8),true,(380351/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(380351/1000000)⟩, ⟨areaIndex (0,5,7),true,(26651/125000)⟩, ⟨areaIndex (0,2,5),true,(195821/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(15207/40000)⟩, ⟨areaIndex (0,3,5),true,(99781/250000)⟩, ⟨areaIndex (2,3,7),true,(159593/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(53281/250000)⟩, ⟨areaIndex (1,2,7),true,(63791/500000)⟩, ⟨areaIndex (2,4,8),false,(255781/500000)⟩,
   ⟨areaIndex (1,5,8),false,(345809/500000)⟩, ⟨areaIndex (1,4,8),false,(571579/1000000)⟩, ⟨areaIndex (0,4,8),false,(211511/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 11,[58, 29, 55, 65, 15, 63, 43],⟨areaIndex (4,7,8),true,(172261/1000000)⟩⟩, .regular ⟨.polynomial 26,[21, 30, 56, 65, 1, 64, 44],⟨areaIndex (5,7,8),true,(186531/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 17, 53, 79, 77, 29, 39],⟨areaIndex (0,5,8),true,(56899/250000)⟩⟩, .regular ⟨.polynomial 14,[56, 10, 64, 8, 67, 61, 45],⟨areaIndex (2,5,7),true,(30643/250000)⟩⟩,
   .regular ⟨.polynomial 15,[69, 59, 56, 11, 33, 62, 14],⟨areaIndex (2,3,7),true,(165803/1000000)⟩⟩, .regular ⟨.polynomial 16,[80, 2, 56],⟨areaIndex (0,3,5),true,(103399/250000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 75, 53],⟨areaIndex (0,5,9),true,(49901/125000)⟩⟩, .regular ⟨.polynomial 18,[14, 70, 2],⟨areaIndex (1,2,3),true,(77277/200000)⟩⟩,
   .regular ⟨.polynomial 19,[66, 63, 7],⟨areaIndex (2,4,8),true,(358261/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 64, 7],⟨areaIndex (2,5,8),true,(402103/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (1,2,5),true,(77277/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[55, 58, 80, 12, 94, 0, 77],⟨areaIndex (1,2,7),true,(136719/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(136719/1000000)⟩, ⟨areaIndex (1,2,5),true,(77277/200000)⟩, ⟨areaIndex (2,5,8),true,(402103/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(358261/1000000)⟩, ⟨areaIndex (1,2,3),true,(77277/200000)⟩, ⟨areaIndex (0,5,9),true,(49901/125000)⟩,
   ⟨areaIndex (0,3,5),true,(103399/250000)⟩, ⟨areaIndex (2,3,7),true,(165803/1000000)⟩, ⟨areaIndex (2,5,7),true,(30643/250000)⟩,
   ⟨areaIndex (0,5,8),true,(56899/250000)⟩, ⟨areaIndex (5,7,8),true,(186531/1000000)⟩, ⟨areaIndex (4,7,8),true,(172261/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[49, 64, 3, 40, 14, 6, 86],⟨areaIndex (0,5,8),true,(245393/1000000)⟩⟩, .regular ⟨.polynomial 1,[88, 0, 64],⟨areaIndex (0,3,5),true,(431393/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[94, 73, 0, 3, 55],⟨areaIndex (0,2,5),true,(117169/500000)⟩⟩, .regular ⟨.polynomial 10,[62, 97, 84, 79, 8, 78, 55],⟨areaIndex (0,5,7),true,(214707/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[74, 45, 71, 81, 7, 79, 59],⟨areaIndex (4,7,8),true,(43401/250000)⟩⟩, .regular ⟨.polynomial 26,[13, 46, 72, 81, 7, 80, 60],⟨areaIndex (5,7,8),true,(192021/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 9, 69, 95, 93, 45, 55],⟨areaIndex (0,5,8),true,(246483/1000000)⟩⟩, .regular ⟨.polynomial 14,[72, 7, 80, 14, 83, 77, 61],⟨areaIndex (2,5,7),true,(62299/500000)⟩⟩,
   .regular ⟨.polynomial 15,[85, 75, 72, 8, 49, 78, 30],⟨areaIndex (2,3,7),true,(16729/100000)⟩⟩, .regular ⟨.polynomial 28,[99, 70, 7, 12, 6, 73, 34],⟨areaIndex (0,4,8),true,(247079/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[97, 0, 74],⟨areaIndex (0,3,4),true,(433079/1000000)⟩⟩, .regular ⟨.polynomial 16,[98, 4, 74],⟨areaIndex (0,3,5),true,(432483/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(432483/1000000)⟩, ⟨areaIndex (0,3,4),true,(433079/1000000)⟩, ⟨areaIndex (0,4,8),true,(247079/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(16729/100000)⟩, ⟨areaIndex (2,5,7),true,(62299/500000)⟩, ⟨areaIndex (0,5,8),true,(246483/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(192021/1000000)⟩, ⟨areaIndex (4,7,8),true,(43401/250000)⟩, ⟨areaIndex (0,5,7),true,(214707/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(117169/500000)⟩, ⟨areaIndex (0,3,5),true,(431393/1000000)⟩, ⟨areaIndex (0,5,8),true,(245393/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[8, 93, 71],⟨areaIndex (0,5,9),true,(400707/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 88, 4],⟨areaIndex (1,2,3),true,(397009/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[84, 81, 9],⟨areaIndex (2,4,8),true,(89901/250000)⟩⟩, .regular ⟨.polynomial 27,[7, 82, 9],⟨areaIndex (2,5,8),true,(409619/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[80, 78, 11],⟨areaIndex (3,4,7),true,(89901/250000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(397009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[74, 77, 99, 14, 113, 0, 96],⟨areaIndex (1,2,7),true,(138237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[68, 83, 4, 59, 16, 7, 105],⟨areaIndex (0,5,8),true,(129313/500000)⟩⟩,
   .regular ⟨.polynomial 1,[107, 0, 83],⟨areaIndex (0,3,5),true,(222313/500000)⟩⟩, .regular ⟨.polynomial 23,[2, 96, 12],⟨areaIndex (1,2,3),true,(398527/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[116, 94, 11, 0, 76],⟨areaIndex (0,2,3),true,(516501/1000000)⟩⟩, .regular ⟨.polynomial 32,[117, 6, 12, 98, 77],⟨areaIndex (0,3,7),true,(105143/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(105143/500000)⟩, ⟨areaIndex (0,2,3),true,(516501/1000000)⟩, ⟨areaIndex (1,2,3),true,(398527/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(222313/500000)⟩, ⟨areaIndex (0,5,8),true,(129313/500000)⟩, ⟨areaIndex (1,2,7),true,(138237/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(397009/1000000)⟩, ⟨areaIndex (3,4,7),true,(89901/250000)⟩, ⟨areaIndex (2,5,8),true,(409619/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(89901/250000)⟩, ⟨areaIndex (1,2,3),true,(397009/1000000)⟩, ⟨areaIndex (0,5,9),true,(400707/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[116, 95, 3, 6, 77],⟨areaIndex (0,2,5),true,(244307/1000000)⟩⟩, .regular ⟨.polynomial 10,[84, 119, 106, 101, 12, 100, 77],⟨areaIndex (0,5,7),true,(42983/200000)⟩⟩,
   .regular ⟨.polynomial 11,[96, 67, 93, 103, 11, 101, 81],⟨areaIndex (4,7,8),true,(17379/100000)⟩⟩, .regular ⟨.polynomial 26,[19, 68, 94, 103, 11, 102, 82],⟨areaIndex (5,7,8),true,(96789/500000)⟩⟩,
   .regular ⟨.polynomial 33,[122, 98, 17, 9, 121, 19, 82],⟨areaIndex (0,2,7),true,(17493/125000)⟩⟩, .regular ⟨.polynomial 14,[94, 10, 102, 20, 105, 99, 83],⟨areaIndex (2,5,7),true,(125011/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[107, 97, 94, 11, 71, 100, 52],⟨areaIndex (2,3,7),true,(167537/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 92, 10, 16, 6, 95, 56],⟨areaIndex (0,4,8),true,(254293/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 8, 1],⟨areaIndex (0,2,3),true,(517767/1000000)⟩⟩, .regular ⟨.polynomial 29,[120, 1, 97],⟨areaIndex (0,3,4),true,(440293/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 115, 93],⟨areaIndex (0,5,9),true,(80183/200000)⟩⟩, .regular ⟨.polynomial 18,[16, 110, 4],⟨areaIndex (1,2,3),true,(199387/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(199387/500000)⟩, ⟨areaIndex (0,5,9),true,(80183/200000)⟩, ⟨areaIndex (0,3,4),true,(440293/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(517767/1000000)⟩, ⟨areaIndex (0,4,8),true,(254293/1000000)⟩, ⟨areaIndex (2,3,7),true,(167537/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(125011/1000000)⟩, ⟨areaIndex (0,2,7),true,(17493/125000)⟩, ⟨areaIndex (5,7,8),true,(96789/500000)⟩,
   ⟨areaIndex (4,7,8),true,(17379/100000)⟩, ⟨areaIndex (0,5,7),true,(42983/200000)⟩, ⟨areaIndex (0,2,5),true,(244307/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[106, 103, 9],⟨areaIndex (2,4,8),true,(35979/100000)⟩⟩, .regular ⟨.polynomial 27,[7, 104, 9],⟨areaIndex (2,5,8),true,(411589/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (1,2,5),true,(199387/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[97, 103, 7, 126, 6, 111],⟨areaIndex (2,3,8),true,(184521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[96, 99, 121, 14, 135, 1, 118],⟨areaIndex (1,2,7),true,(138489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[90, 105, 4, 1, 16, 20, 127],⟨areaIndex (0,5,8),true,(26519/100000)⟩⟩,
   .regular ⟨.polynomial 1,[129, 0, 105],⟨areaIndex (0,3,5),true,(45119/100000)⟩⟩, .regular ⟨.polynomial 23,[2, 118, 12],⟨areaIndex (1,2,3),true,(199513/500000)⟩⟩,
   .regular ⟨.polynomial 31,[138, 116, 10, 0, 98],⟨areaIndex (0,2,3),true,(520111/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 109, 132, 117, 103],⟨areaIndex (2,3,8),true,(92439/500000)⟩⟩,
   .regular ⟨.polynomial 24,[138, 117, 3, 7, 99],⟨areaIndex (0,2,5),true,(49551/200000)⟩⟩, .regular ⟨.polynomial 10,[106, 141, 128, 123, 12, 122, 99],⟨areaIndex (0,5,7),true,(6717/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(6717/31250)⟩, ⟨areaIndex (0,2,5),true,(49551/200000)⟩, ⟨areaIndex (2,3,8),true,(92439/500000)⟩,
   ⟨areaIndex (0,2,3),true,(520111/1000000)⟩, ⟨areaIndex (1,2,3),true,(199513/500000)⟩, ⟨areaIndex (0,3,5),true,(45119/100000)⟩,
   ⟨areaIndex (0,5,8),true,(26519/100000)⟩, ⟨areaIndex (1,2,7),true,(138489/1000000)⟩, ⟨areaIndex (2,3,8),true,(184521/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(199387/500000)⟩, ⟨areaIndex (2,5,8),true,(411589/1000000)⟩, ⟨areaIndex (2,4,8),true,(35979/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 11,[118, 89, 115, 125, 11, 123, 103],⟨areaIndex (4,7,8),true,(21727/125000)⟩⟩, .regular ⟨.polynomial 26,[19, 90, 116, 125, 11, 124, 104],⟨areaIndex (5,7,8),true,(48489/250000)⟩⟩,
   .regular ⟨.polynomial 14,[115, 9, 123, 19, 126, 120, 104],⟨areaIndex (2,5,7),true,(125079/1000000)⟩⟩, .regular ⟨.polynomial 15,[128, 118, 115, 10, 92, 121, 73],⟨areaIndex (2,3,7),true,(83789/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 113, 9, 15, 5, 116, 77],⟨areaIndex (0,4,8),true,(16107/62500)⟩⟩, .regular ⟨.polynomial 29,[140, 0, 117],⟨areaIndex (0,3,4),true,(6933/15625)⟩⟩,
   .regular ⟨.polynomial 17,[6, 135, 113],⟨areaIndex (0,5,9),true,(25059/62500)⟩⟩, .regular ⟨.polynomial 18,[14, 130, 3],⟨areaIndex (1,2,3),true,(399067/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[126, 123, 7],⟨areaIndex (2,4,8),true,(44977/125000)⟩⟩, .regular ⟨.polynomial 27,[6, 124, 7],⟨areaIndex (2,5,8),true,(82407/200000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (1,2,5),true,(399067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[115, 118, 140, 11, 154, 0, 137],⟨areaIndex (1,2,7),true,(13853/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(13853/100000)⟩, ⟨areaIndex (1,2,5),true,(399067/1000000)⟩, ⟨areaIndex (2,5,8),true,(82407/200000)⟩,
   ⟨areaIndex (2,4,8),true,(44977/125000)⟩, ⟨areaIndex (1,2,3),true,(399067/1000000)⟩, ⟨areaIndex (0,5,9),true,(25059/62500)⟩,
   ⟨areaIndex (0,3,4),true,(6933/15625)⟩, ⟨areaIndex (0,4,8),true,(16107/62500)⟩, ⟨areaIndex (2,3,7),true,(83789/500000)⟩,
   ⟨areaIndex (2,5,7),true,(125079/1000000)⟩, ⟨areaIndex (5,7,8),true,(48489/250000)⟩, ⟨areaIndex (4,7,8),true,(21727/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[109, 124, 3, 14, 13, 17, 146],⟨areaIndex (0,5,8),true,(268487/1000000)⟩⟩, .regular ⟨.polynomial 1,[148, 0, 124],⟨areaIndex (0,3,5),true,(454487/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 137, 10],⟨areaIndex (1,2,3),true,(99777/250000)⟩⟩, .regular ⟨.polynomial 31,[157, 135, 9, 0, 117],⟨areaIndex (0,2,3),true,(104349/200000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 128, 151, 136, 122],⟨areaIndex (2,3,8),true,(185127/1000000)⟩⟩, .regular ⟨.polynomial 24,[157, 136, 3, 6, 118],⟨areaIndex (0,2,5),true,(124611/500000)⟩⟩,
   .regular ⟨.polynomial 10,[125, 160, 147, 142, 11, 141, 118],⟨areaIndex (0,5,7),true,(53737/250000)⟩⟩, .regular ⟨.polynomial 11,[137, 108, 134, 144, 10, 142, 122],⟨areaIndex (4,7,8),true,(8691/50000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 109, 135, 144, 10, 143, 123],⟨areaIndex (5,7,8),true,(38807/200000)⟩⟩, .regular ⟨.polynomial 14,[134, 9, 142, 17, 145, 139, 123],⟨areaIndex (2,5,7),true,(125091/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[147, 137, 134, 10, 111, 140, 92],⟨areaIndex (2,3,7),true,(5237/31250)⟩⟩, .regular ⟨.polynomial 28,[7, 132, 9, 14, 5, 135, 96],⟨areaIndex (0,4,8),true,(259351/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(259351/1000000)⟩, ⟨areaIndex (2,3,7),true,(5237/31250)⟩, ⟨areaIndex (2,5,7),true,(125091/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(38807/200000)⟩, ⟨areaIndex (4,7,8),true,(8691/50000)⟩, ⟨areaIndex (0,5,7),true,(53737/250000)⟩,
   ⟨areaIndex (0,2,5),true,(124611/500000)⟩, ⟨areaIndex (2,3,8),true,(185127/1000000)⟩, ⟨areaIndex (0,2,3),true,(104349/200000)⟩,
   ⟨areaIndex (1,2,3),true,(99777/250000)⟩, ⟨areaIndex (0,3,5),true,(454487/1000000)⟩, ⟨areaIndex (0,5,8),true,(268487/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[159, 0, 136],⟨areaIndex (0,3,4),true,(445351/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 148, 2],⟨areaIndex (1,2,3),true,(199557/500000)⟩⟩,
   .regular ⟨.polynomial 19,[144, 141, 6],⟨areaIndex (2,4,8),true,(17991/50000)⟩⟩, .regular ⟨.polynomial 27,[5, 142, 6],⟨areaIndex (2,5,8),true,(206063/500000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (1,2,5),true,(199557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[133, 136, 158, 10, 172, 0, 155],⟨areaIndex (1,2,7),true,(138537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[127, 142, 3, 13, 12, 16, 164],⟨areaIndex (0,5,8),true,(270109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[128, 143, 4, 14, 128],⟨areaIndex (2,3,8),false,(181809/500000)⟩⟩,
   .regular ⟨.polynomial 1,[167, 1, 143],⟨areaIndex (0,3,5),true,(456109/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 156, 10],⟨areaIndex (1,2,3),true,(399121/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[176, 154, 9, 0, 136],⟨areaIndex (0,2,3),true,(104503/200000)⟩⟩, .regular ⟨.polynomial 6,[0, 147, 170, 155, 141],⟨areaIndex (2,3,8),true,(46311/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(46311/250000)⟩, ⟨areaIndex (0,2,3),true,(104503/200000)⟩, ⟨areaIndex (1,2,3),true,(399121/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(456109/1000000)⟩, ⟨areaIndex (2,3,8),false,(181809/500000)⟩, ⟨areaIndex (0,5,8),true,(270109/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(138537/1000000)⟩, ⟨areaIndex (1,2,5),true,(199557/500000)⟩, ⟨areaIndex (2,5,8),true,(206063/500000)⟩,
   ⟨areaIndex (2,4,8),true,(17991/50000)⟩, ⟨areaIndex (1,2,3),true,(199557/500000)⟩, ⟨areaIndex (0,3,4),true,(445351/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[176, 155, 3, 7, 137],⟨areaIndex (0,2,5),true,(2499/10000)⟩⟩, .regular ⟨.polynomial 26,[15, 126, 152, 161, 9, 160, 140],⟨areaIndex (5,7,8),true,(3881/20000)⟩⟩,
   .regular ⟨.polynomial 14,[151, 8, 159, 15, 162, 156, 140],⟨areaIndex (2,5,7),true,(31273/250000)⟩⟩, .regular ⟨.polynomial 15,[164, 154, 151, 9, 128, 157, 109],⟨areaIndex (2,3,7),true,(33517/200000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 149, 7, 13, 3, 152, 113],⟨areaIndex (0,4,8),true,(52029/200000)⟩⟩, .regular ⟨.polynomial 29,[176, 0, 153],⟨areaIndex (0,3,4),true,(89229/200000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 165, 2],⟨areaIndex (1,2,3),true,(199561/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 158, 5],⟨areaIndex (2,5,8),true,(206071/500000)⟩⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (1,2,5),true,(199561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[149, 152, 174, 26, 188, 0, 171],⟨areaIndex (1,2,7),true,(69269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[143, 158, 19, 10, 9, 13, 180],⟨areaIndex (0,5,8),true,(270901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[144, 159, 20, 11, 2, 171, 168],⟨areaIndex (1,5,8),true,(88549/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(88549/200000)⟩, ⟨areaIndex (0,5,8),true,(270901/1000000)⟩, ⟨areaIndex (1,2,7),true,(69269/500000)⟩,
   ⟨areaIndex (1,2,5),true,(199561/500000)⟩, ⟨areaIndex (2,5,8),true,(206071/500000)⟩, ⟨areaIndex (1,2,3),true,(199561/500000)⟩,
   ⟨areaIndex (0,3,4),true,(89229/200000)⟩, ⟨areaIndex (0,4,8),true,(52029/200000)⟩, ⟨areaIndex (2,3,7),true,(33517/200000)⟩,
   ⟨areaIndex (2,5,7),true,(31273/250000)⟩, ⟨areaIndex (5,7,8),true,(3881/20000)⟩, ⟨areaIndex (0,2,5),true,(2499/10000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[183, 1, 159],⟨areaIndex (0,3,5),true,(456901/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 172, 9],⟨areaIndex (1,2,3),true,(399123/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[192, 170, 8, 0, 152],⟨areaIndex (0,2,3),true,(104577/200000)⟩⟩, .regular ⟨.polynomial 6,[0, 163, 186, 171, 157],⟨areaIndex (2,3,8),true,(1853/10000)⟩⟩,
   .regular ⟨.polynomial 24,[192, 171, 3, 7, 153],⟨areaIndex (0,2,5),true,(15639/62500)⟩⟩, .regular ⟨.polynomial 26,[14, 142, 168, 177, 9, 176, 156],⟨areaIndex (5,7,8),true,(194053/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[167, 8, 175, 14, 178, 172, 156],⟨areaIndex (2,5,7),true,(125093/1000000)⟩⟩, .regular ⟨.polynomial 15,[180, 170, 167, 9, 144, 173, 125],⟨areaIndex (2,3,7),true,(83793/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 165, 7, 29, 3, 168, 129],⟨areaIndex (0,4,8),true,(26053/100000)⟩⟩, .regular ⟨.polynomial 29,[192, 0, 169],⟨areaIndex (0,3,4),true,(44653/100000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 181, 2],⟨areaIndex (1,2,3),true,(99781/250000)⟩⟩, .regular ⟨.polynomial 27,[4, 174, 5],⟨areaIndex (2,5,8),true,(206073/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(206073/500000)⟩, ⟨areaIndex (1,2,3),true,(99781/250000)⟩, ⟨areaIndex (0,3,4),true,(44653/100000)⟩,
   ⟨areaIndex (0,4,8),true,(26053/100000)⟩, ⟨areaIndex (2,3,7),true,(83793/500000)⟩, ⟨areaIndex (2,5,7),true,(125093/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(194053/1000000)⟩, ⟨areaIndex (0,2,5),true,(15639/62500)⟩, ⟨areaIndex (2,3,8),true,(1853/10000)⟩,
   ⟨areaIndex (0,2,3),true,(104577/200000)⟩, ⟨areaIndex (1,2,3),true,(399123/1000000)⟩, ⟨areaIndex (0,3,5),true,(456901/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[1],⟨areaIndex (1,2,5),true,(99781/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[165, 168, 190, 42, 204, 0, 187],⟨areaIndex (1,2,7),true,(138539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[159, 174, 35, 10, 9, 13, 196],⟨areaIndex (0,5,8),true,(271287/1000000)⟩⟩, .regular ⟨.polynomial 1,[198, 0, 174],⟨areaIndex (0,3,5),true,(457287/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 187, 8],⟨areaIndex (1,2,3),true,(3193/8000)⟩⟩, .regular ⟨.polynomial 31,[207, 185, 7, 0, 167],⟨areaIndex (0,2,3),true,(261533/500000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 178, 201, 186, 172],⟨areaIndex (2,3,8),true,(11583/62500)⟩⟩, .regular ⟨.polynomial 24,[207, 186, 3, 6, 168],⟨areaIndex (0,2,5),true,(250381/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 157, 183, 192, 8, 191, 171],⟨areaIndex (5,7,8),true,(97027/500000)⟩⟩, .regular ⟨.polynomial 28,[3, 178, 5, 42, 1, 181, 142],⟨areaIndex (0,4,8),true,(130359/500000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 179, 194, 43, 9, 182, 143],⟨areaIndex (1,4,8),true,(382211/1000000)⟩⟩, .regular ⟨.polynomial 29,[206, 1, 183],⟨areaIndex (0,3,4),true,(223359/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(223359/500000)⟩, ⟨areaIndex (1,4,8),true,(382211/1000000)⟩, ⟨areaIndex (0,4,8),true,(130359/500000)⟩,
   ⟨areaIndex (5,7,8),true,(97027/500000)⟩, ⟨areaIndex (0,2,5),true,(250381/1000000)⟩, ⟨areaIndex (2,3,8),true,(11583/62500)⟩,
   ⟨areaIndex (0,2,3),true,(261533/500000)⟩, ⟨areaIndex (1,2,3),true,(3193/8000)⟩, ⟨areaIndex (0,3,5),true,(457287/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(271287/1000000)⟩, ⟨areaIndex (1,2,7),true,(138539/1000000)⟩, ⟨areaIndex (1,2,5),true,(99781/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 27,[17, 187, 3],⟨areaIndex (2,5,8),true,(412147/1000000)⟩⟩, .regular ⟨.polynomial 20,[8],⟨areaIndex (1,2,5),true,(3193/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[171, 186, 47, 7, 6, 10, 208],⟨areaIndex (0,5,8),true,(10859/40000)⟩⟩, .regular ⟨.polynomial 1,[210, 0, 186],⟨areaIndex (0,3,5),true,(18299/40000)⟩⟩,
   .regular ⟨.polynomial 31,[218, 196, 4, 11, 178],⟨areaIndex (0,2,3),true,(523153/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 189, 212, 197, 183],⟨areaIndex (2,3,8),true,(185341/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[218, 197, 2, 4, 179],⟨areaIndex (0,2,5),true,(125229/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 188, 3, 52, 0, 191, 152],⟨areaIndex (0,4,8),true,(260809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[185, 191, 5, 215, 1, 153],⟨areaIndex (2,5,8),false,(612181/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(612181/1000000)⟩, ⟨areaIndex (0,4,8),true,(260809/1000000)⟩, ⟨areaIndex (0,2,5),true,(125229/500000)⟩,
   ⟨areaIndex (2,3,8),true,(185341/1000000)⟩, ⟨areaIndex (0,2,3),true,(523153/1000000)⟩, ⟨areaIndex (0,3,5),true,(18299/40000)⟩,
   ⟨areaIndex (0,5,8),true,(10859/40000)⟩, ⟨areaIndex (1,2,5),true,(3193/8000)⟩, ⟨areaIndex (2,5,8),true,(412147/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(778522994613/2000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(523153/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(68790751167/200000000000)⟩, ⟨areaIndex (0,3,5),true,(18299/40000)⟩, ⟨areaIndex (0,3,5),false,(1302457/2000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(260809/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(211511/500000)⟩, ⟨areaIndex (1,2,3),true,(3193/8000)⟩, ⟨areaIndex (1,2,3),false,(167367803/250000000)⟩,
   ⟨areaIndex (1,3,4),true,(722201/1000000)⟩, ⟨areaIndex (1,3,5),true,(757124054237/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(986718949/1000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(169247/1000000)⟩, ⟨areaIndex (1,4,5),true,(142807/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(277799/1000000)⟩, ⟨areaIndex (1,4,8),true,(382211/1000000)⟩, ⟨areaIndex (1,4,8),false,(571579/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(88549/200000)⟩, ⟨areaIndex (1,5,8),false,(345809/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,8),true,(185341/1000000)⟩, ⟨areaIndex (2,3,8),false,(181809/500000)⟩, ⟨areaIndex (2,4,5),true,(79027/500000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(17991/50000)⟩,
   ⟨areaIndex (2,4,8),false,(255781/500000)⟩, ⟨areaIndex (2,5,8),true,(412147/1000000)⟩, ⟨areaIndex (2,5,8),false,(612181/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(242875945763/1000000000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(8691/50000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmphStage2
