module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((63829/500000),(697543/2000000)), ((1678/15625),(284933/1000000)), ((673943/1000000),(26121/31250)), ((86199/125000),(907/1000)), ((1678/15625),(284933/1000000)), ((86199/125000),(993631/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((270039/500000),(726869/1000000)), ((335539/1000000),(525277/1000000)), ((20689/40000),(26121/31250)), ((155307/250000),(273/320)), ((199419/250000),(1)), ((680741/2000000),(557779/1000000))]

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
   Bracket.fact (4,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(34553962893/62500000000)⟩, ⟨areaIndex (2,3,4),false,(839918757/1000000000)⟩, ⟨areaIndex (1,3,9),false,(15805563273/31250000000)⟩,
   ⟨areaIndex (1,3,4),false,(13947/15625)⟩, ⟨areaIndex (1,2,4),false,(4553/6250)⟩, ⟨areaIndex (1,2,3),false,(4129571/6250000)⟩,
   ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,4),false,(6343709249/7812500000)⟩, ⟨areaIndex (0,2,8),false,(7131033/10000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(715067/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(26481505641/200000000000)⟩, ⟨areaIndex (1,2,7),true,(13052802639/100000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(14102470649/80000000000)⟩, ⟨areaIndex (0,4,7),true,(602843888383/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(984341557619/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(364013490067/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(177303137937/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(459387180463/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(952692315807/2000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(253184742881/500000000000)⟩, ⟨areaIndex (0,1,9),true,(15584167951/125000000000)⟩, ⟨areaIndex (0,1,8),true,(11903337849/100000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(1678/15625)⟩, ⟨areaIndex (0,1,3),true,(1468790751/7812500000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (34553962893/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (839918757/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (15805563273/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (13947/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (4553/6250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (4129571/6250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1133259/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (6343709249/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (7131033/10000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (715067/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (26481505641/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (13052802639/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (14102470649/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (602843888383/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (984341557619/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (364013490067/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (177303137937/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (459387180463/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (952692315807/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (253184742881/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (15584167951/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (11903337849/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1678/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (1468790751/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 0 2 7 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 4 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 3 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 1 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 7 0 1 2 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,8,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (1,3,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 9 1 3 4 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 9 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,2,4,5)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,4,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 5 0 2 4 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[36, 33, 15],⟨areaIndex (0,3,5),true,(9057/25000)⟩⟩, .regular ⟨.polynomial 1,[35, 33, 12],⟨areaIndex (0,4,9),true,(487421/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 29, 19],⟨areaIndex (1,4,8),false,(44163/62500)⟩⟩, .regular ⟨.polynomial 3,[50, 20, 39, 32, 10],⟨areaIndex (1,3,8),true,(103431/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 21, 40, 29, 11],⟨areaIndex (2,3,8),true,(137481/1000000)⟩⟩, .regular ⟨.polynomial 5,[46, 24, 40, 30, 12],⟨areaIndex (2,4,5),true,(67021/500000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 23, 43, 28, 7],⟨areaIndex (0,4,8),true,(21623/100000)⟩⟩, .regular ⟨.polynomial 7,[46, 3, 28, 54, 45, 35, 12],⟨areaIndex (0,7,8),true,(105453/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 4, 29, 37, 30, 36, 13],⟨areaIndex (4,7,8),true,(38619/250000)⟩⟩, .regular ⟨.polynomial 9,[8, 31, 24, 50, 45, 3, 10],⟨areaIndex (0,5,8),true,(7517/40000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 31, 27, 41, 6, 33, 7],⟨areaIndex (2,3,7),true,(24981/200000)⟩⟩, .regular ⟨.polynomial 11,[59, 29, 52, 39, 57, 0, 15],⟨areaIndex (0,3,7),true,(114843/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(114843/1000000)⟩, ⟨areaIndex (2,3,7),true,(24981/200000)⟩, ⟨areaIndex (0,5,8),true,(7517/40000)⟩,
   ⟨areaIndex (4,7,8),true,(38619/250000)⟩, ⟨areaIndex (0,7,8),true,(105453/1000000)⟩, ⟨areaIndex (0,4,8),true,(21623/100000)⟩,
   ⟨areaIndex (2,4,5),true,(67021/500000)⟩, ⟨areaIndex (2,3,8),true,(137481/1000000)⟩, ⟨areaIndex (1,3,8),true,(103431/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(44163/62500)⟩, ⟨areaIndex (0,4,9),true,(487421/1000000)⟩, ⟨areaIndex (0,3,5),true,(9057/25000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 4, 33],⟨areaIndex (0,2,8),true,(93939/250000)⟩⟩, .regular ⟨.polynomial 13,[49, 3, 28],⟨areaIndex (0,3,5),true,(14957/40000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 46, 27],⟨areaIndex (0,3,9),true,(300843/1000000)⟩⟩, .regular ⟨.polynomial 15,[46, 43, 4],⟨areaIndex (1,2,3),true,(348433/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 37, 7],⟨areaIndex (2,4,8),true,(85119/250000)⟩⟩, .regular ⟨.polynomial 17,[34, 31, 8],⟨areaIndex (3,4,7),true,(85119/250000)⟩⟩,
   .regular ⟨.polynomial 18,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 19,[44],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[28, 41, 12, 59, 5, 44, 32],⟨areaIndex (3,7,9),true,(60053/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[28, 38, 14, 57, 67, 24],⟨areaIndex (1,4,8),false,(675843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[29, 39, 15, 58, 63, 23],⟨areaIndex (2,4,8),false,(296483/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[29, 2, 55, 11, 71, 7, 53],⟨areaIndex (1,2,7),true,(14291/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(14291/100000)⟩, ⟨areaIndex (2,4,8),false,(296483/500000)⟩, ⟨areaIndex (1,4,8),false,(675843/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(60053/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,4,7),true,(85119/250000)⟩, ⟨areaIndex (2,4,8),true,(85119/250000)⟩, ⟨areaIndex (1,2,3),true,(348433/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(300843/1000000)⟩, ⟨areaIndex (0,3,5),true,(14957/40000)⟩, ⟨areaIndex (0,2,8),true,(93939/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[29, 13, 52, 0, 68, 11, 60],⟨areaIndex (0,7,8),true,(3443/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[26, 7, 48, 14, 73, 72, 71],⟨areaIndex (0,1,7),true,(105659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[27, 43, 9, 21, 74, 73, 72],⟨areaIndex (0,1,8),true,(133867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[28, 44, 10, 22, 68, 64],⟨areaIndex (0,4,8),true,(252253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[29, 45, 11, 23, 68, 14, 63],⟨areaIndex (0,5,8),true,(222013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[30, 46, 12, 24, 34, 33],⟨areaIndex (1,2,8),false,(155089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[7, 21, 51, 53, 55, 25],⟨areaIndex (2,3,7),true,(16301/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[8, 22, 52, 54, 55, 47, 43],⟨areaIndex (3,7,9),true,(122171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[32, 23, 46, 49, 57, 1],⟨areaIndex (2,3,8),true,(138677/1000000)⟩⟩, .regular ⟨.polynomial 0,[69, 4, 48],⟨areaIndex (0,3,5),true,(408013/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 66, 43],⟨areaIndex (0,8,9),true,(8093/25000)⟩⟩, .regular ⟨.polynomial 21,[63, 61, 3],⟨areaIndex (1,3,9),true,(308171/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(308171/1000000)⟩, ⟨areaIndex (0,8,9),true,(8093/25000)⟩, ⟨areaIndex (0,3,5),true,(408013/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(138677/1000000)⟩, ⟨areaIndex (3,7,9),true,(122171/1000000)⟩, ⟨areaIndex (2,3,7),true,(16301/125000)⟩,
   ⟨areaIndex (1,2,8),false,(155089/250000)⟩, ⟨areaIndex (0,5,8),true,(222013/1000000)⟩, ⟨areaIndex (0,4,8),true,(252253/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(133867/1000000)⟩, ⟨areaIndex (0,1,7),true,(105659/1000000)⟩, ⟨areaIndex (0,7,8),true,(3443/25000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[61, 57, 3, 59, 13],⟨areaIndex (2,3,7),true,(26119/200000)⟩⟩, .regular ⟨.polynomial 23,[62, 51, 0, 54, 37],⟨areaIndex (2,3,8),true,(138709/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[67, 70, 20, 81, 66, 36, 44],⟨areaIndex (1,4,7),true,(68069/250000)⟩⟩, .regular ⟨.polynomial 8,[62, 35, 60, 68, 22, 67, 44],⟨areaIndex (4,7,8),true,(163129/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 23, 55, 81, 76, 34, 41],⟨areaIndex (0,5,8),true,(11649/50000)⟩⟩, .regular ⟨.polynomial 10,[70, 62, 58, 17, 37, 64, 19],⟨areaIndex (2,3,7),true,(26459/200000)⟩⟩,
   .regular ⟨.polynomial 11,[90, 24, 83, 70, 88, 0, 46],⟨areaIndex (0,3,7),true,(6189/50000)⟩⟩, .regular ⟨.polynomial 25,[68, 53, 62, 63, 37, 11, 24],⟨areaIndex (4,7,9),true,(79/800)⟩⟩,
   .regular ⟨.polynomial 26,[85, 79, 24],⟨areaIndex (0,2,5),true,(131673/500000)⟩⟩, .regular ⟨.polynomial 13,[81, 4, 60],⟨areaIndex (0,3,5),true,(20949/50000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 78, 14],⟨areaIndex (0,3,9),true,(338951/1000000)⟩⟩, .regular ⟨.polynomial 27,[81, 79, 3],⟨areaIndex (0,4,9),true,(493171/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(493171/1000000)⟩, ⟨areaIndex (0,3,9),true,(338951/1000000)⟩, ⟨areaIndex (0,3,5),true,(20949/50000)⟩,
   ⟨areaIndex (0,2,5),true,(131673/500000)⟩, ⟨areaIndex (4,7,9),true,(79/800)⟩, ⟨areaIndex (0,3,7),true,(6189/50000)⟩,
   ⟨areaIndex (2,3,7),true,(26459/200000)⟩, ⟨areaIndex (0,5,8),true,(11649/50000)⟩, ⟨areaIndex (4,7,8),true,(163129/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(68069/250000)⟩, ⟨areaIndex (2,3,8),true,(138709/1000000)⟩, ⟨areaIndex (2,3,7),true,(26119/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 15,[24, 76, 6],⟨areaIndex (1,2,3),true,(73641/200000)⟩⟩, .regular ⟨.polynomial 16,[72, 70, 9],⟨areaIndex (2,4,8),true,(349129/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[67, 64, 10],⟨areaIndex (3,4,7),true,(349129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[59, 72, 26, 90, 4, 75, 63],⟨areaIndex (3,7,9),true,(5003/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[59, 69, 24, 88, 26, 80, 13],⟨areaIndex (1,7,8),true,(57491/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[59, 1, 85, 10, 101, 4, 83],⟨areaIndex (1,2,7),true,(146777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[24, 75, 1, 0, 18, 78, 66],⟨areaIndex (3,7,9),true,(125257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[57, 0, 81, 83, 28, 91, 20],⟨areaIndex (0,7,8),true,(18193/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[57, 5, 79, 14, 104, 103, 102],⟨areaIndex (0,1,7),true,(52893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[58, 74, 7, 19, 105, 104, 103],⟨areaIndex (0,1,8),true,(134867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[59, 75, 8, 20, 13, 12, 93],⟨areaIndex (0,5,8),true,(247361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[60, 76, 9, 21, 64, 63],⟨areaIndex (1,2,8),false,(309829/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(309829/500000)⟩, ⟨areaIndex (0,5,8),true,(247361/1000000)⟩, ⟨areaIndex (0,1,8),true,(134867/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(52893/500000)⟩, ⟨areaIndex (0,7,8),true,(18193/125000)⟩, ⟨areaIndex (3,7,9),true,(125257/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(146777/1000000)⟩, ⟨areaIndex (1,7,8),true,(57491/500000)⟩, ⟨areaIndex (3,7,9),true,(5003/40000)⟩,
   ⟨areaIndex (3,4,7),true,(349129/1000000)⟩, ⟨areaIndex (2,4,8),true,(349129/1000000)⟩, ⟨areaIndex (1,2,3),true,(73641/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[60, 20, 74, 77, 85, 18],⟨areaIndex (2,3,8),true,(27799/200000)⟩⟩, .regular ⟨.polynomial 28,[100, 5, 82],⟨areaIndex (0,2,8),true,(415847/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[98, 3, 77],⟨areaIndex (0,3,5),true,(433361/1000000)⟩⟩, .regular ⟨.polynomial 20,[7, 95, 72],⟨areaIndex (0,8,9),true,(41443/125000)⟩⟩,
   .regular ⟨.polynomial 21,[92, 90, 9],⟨areaIndex (1,3,9),true,(311257/1000000)⟩⟩, .regular ⟨.polynomial 24,[94, 97, 14, 108, 93, 17, 71],⟨areaIndex (1,4,7),true,(275123/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[89, 62, 87, 95, 16, 94, 71],⟨areaIndex (4,7,8),true,(164347/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 17, 82, 108, 103, 61, 68],⟨areaIndex (0,5,8),true,(6193/25000)⟩⟩,
   .regular ⟨.polynomial 10,[97, 89, 85, 14, 64, 91, 46],⟨areaIndex (2,3,7),true,(132827/1000000)⟩⟩, .regular ⟨.polynomial 29,[110, 84, 19, 6, 7, 88, 50],⟨areaIndex (0,4,8),true,(129147/500000)⟩⟩,
   .regular ⟨.polynomial 11,[118, 19, 111, 98, 116, 1, 74],⟨areaIndex (0,3,7),true,(124963/1000000)⟩⟩, .regular ⟨.polynomial 25,[96, 81, 90, 91, 65, 16, 52],⟨areaIndex (4,7,9),true,(49603/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(49603/500000)⟩, ⟨areaIndex (0,3,7),true,(124963/1000000)⟩, ⟨areaIndex (0,4,8),true,(129147/500000)⟩,
   ⟨areaIndex (2,3,7),true,(132827/1000000)⟩, ⟨areaIndex (0,5,8),true,(6193/25000)⟩, ⟨areaIndex (4,7,8),true,(164347/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(275123/1000000)⟩, ⟨areaIndex (1,3,9),true,(311257/1000000)⟩, ⟨areaIndex (0,8,9),true,(41443/125000)⟩,
   ⟨areaIndex (0,3,5),true,(433361/1000000)⟩, ⟨areaIndex (0,2,8),true,(415847/1000000)⟩, ⟨areaIndex (2,3,8),true,(27799/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[108, 4, 87],⟨areaIndex (0,3,5),true,(10843/25000)⟩⟩, .regular ⟨.polynomial 14,[2, 105, 18],⟨areaIndex (0,3,9),true,(17161/50000)⟩⟩,
   .regular ⟨.polynomial 27,[108, 106, 2],⟨areaIndex (0,4,9),true,(493627/1000000)⟩⟩, .regular ⟨.polynomial 15,[21, 103, 6],⟨areaIndex (1,2,3),true,(93151/250000)⟩⟩,
   .regular ⟨.polynomial 16,[99, 97, 9],⟨areaIndex (2,4,8),true,(350347/1000000)⟩⟩, .regular ⟨.polynomial 17,[94, 91, 10],⟨areaIndex (3,4,7),true,(350347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[86, 99, 22, 117, 4, 102, 90],⟨areaIndex (3,7,9),true,(1963/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[86, 96, 9, 115, 22, 107, 13],⟨areaIndex (1,7,8),true,(115323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[86, 1, 112, 9, 128, 4, 110],⟨areaIndex (1,2,7),true,(147581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[21, 102, 1, 0, 16, 105, 93],⟨areaIndex (3,7,9),true,(31439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[84, 0, 108, 110, 24, 118, 18],⟨areaIndex (0,7,8),true,(18409/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[84, 5, 106, 14, 131, 130, 129],⟨areaIndex (0,1,7),true,(21159/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(21159/200000)⟩, ⟨areaIndex (0,7,8),true,(18409/125000)⟩, ⟨areaIndex (3,7,9),true,(31439/250000)⟩,
   ⟨areaIndex (1,2,7),true,(147581/1000000)⟩, ⟨areaIndex (1,7,8),true,(115323/1000000)⟩, ⟨areaIndex (3,7,9),true,(1963/15625)⟩,
   ⟨areaIndex (3,4,7),true,(350347/1000000)⟩, ⟨areaIndex (2,4,8),true,(350347/1000000)⟩, ⟨areaIndex (1,2,3),true,(93151/250000)⟩,
   ⟨areaIndex (0,4,9),true,(493627/1000000)⟩, ⟨areaIndex (0,3,9),true,(17161/50000)⟩, ⟨areaIndex (0,3,5),true,(10843/25000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[85, 101, 7, 23, 132, 131, 130],⟨areaIndex (0,1,8),true,(13501/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[86, 102, 8, 24, 40, 12, 120],⟨areaIndex (0,5,8),true,(126991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[87, 103, 9, 25, 91, 90],⟨areaIndex (1,2,8),false,(15489/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[87, 20, 101, 104, 112, 18],⟨areaIndex (2,3,8),true,(34771/250000)⟩⟩,
   .regular ⟨.polynomial 28,[127, 5, 109],⟨areaIndex (0,2,8),true,(16703/40000)⟩⟩, .regular ⟨.polynomial 0,[125, 3, 104],⟨areaIndex (0,3,5),true,(219991/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 122, 99],⟨areaIndex (0,8,9),true,(41659/125000)⟩⟩, .regular ⟨.polynomial 21,[119, 117, 9],⟨areaIndex (1,3,9),true,(77939/250000)⟩⟩,
   .regular ⟨.polynomial 24,[121, 124, 14, 135, 120, 17, 98],⟨areaIndex (1,4,7),true,(137733/500000)⟩⟩, .regular ⟨.polynomial 8,[116, 89, 114, 122, 16, 121, 98],⟨areaIndex (4,7,8),true,(82259/500000)⟩⟩,
   .regular ⟨.polynomial 10,[123, 115, 111, 13, 90, 117, 72],⟨areaIndex (2,3,7),true,(66469/500000)⟩⟩, .regular ⟨.polynomial 29,[136, 110, 18, 5, 6, 114, 76],⟨areaIndex (0,4,8),true,(26161/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(26161/100000)⟩, ⟨areaIndex (2,3,7),true,(66469/500000)⟩, ⟨areaIndex (4,7,8),true,(82259/500000)⟩,
   ⟨areaIndex (1,4,7),true,(137733/500000)⟩, ⟨areaIndex (1,3,9),true,(77939/250000)⟩, ⟨areaIndex (0,8,9),true,(41659/125000)⟩,
   ⟨areaIndex (0,3,5),true,(219991/500000)⟩, ⟨areaIndex (0,2,8),true,(16703/40000)⟩, ⟨areaIndex (2,3,8),true,(34771/250000)⟩,
   ⟨areaIndex (1,2,8),false,(15489/25000)⟩, ⟨areaIndex (0,5,8),true,(126991/500000)⟩, ⟨areaIndex (0,1,8),true,(13501/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 11,[144, 18, 137, 124, 142, 1, 100],⟨areaIndex (0,3,7),true,(25027/200000)⟩⟩, .regular ⟨.polynomial 25,[122, 107, 116, 117, 91, 15, 78],⟨areaIndex (4,7,9),true,(1241/12500)⟩⟩,
   .regular ⟨.polynomial 27,[132, 130, 0],⟨areaIndex (0,4,9),true,(493701/1000000)⟩⟩, .regular ⟨.polynomial 15,[18, 127, 4],⟨areaIndex (1,2,3),true,(373519/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[123, 121, 6],⟨areaIndex (2,4,8),true,(175259/500000)⟩⟩, .regular ⟨.polynomial 17,[118, 115, 7],⟨areaIndex (3,4,7),true,(175259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[109, 119, 6, 138, 18, 130, 9],⟨areaIndex (1,7,8),true,(115363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[109, 21, 135, 6, 151, 3, 133],⟨areaIndex (1,2,7),true,(147743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[17, 125, 1, 0, 12, 128, 116],⟨areaIndex (3,7,9),true,(31459/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[107, 0, 131, 133, 20, 141, 14],⟨areaIndex (0,7,8),true,(9227/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[107, 4, 129, 11, 154, 153, 152],⟨areaIndex (0,1,7),true,(105797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[108, 124, 6, 19, 155, 154, 153],⟨areaIndex (0,1,8),true,(135031/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(135031/1000000)⟩, ⟨areaIndex (0,1,7),true,(105797/1000000)⟩, ⟨areaIndex (0,7,8),true,(9227/62500)⟩,
   ⟨areaIndex (3,7,9),true,(31459/250000)⟩, ⟨areaIndex (1,2,7),true,(147743/1000000)⟩, ⟨areaIndex (1,7,8),true,(115363/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(175259/500000)⟩, ⟨areaIndex (2,4,8),true,(175259/500000)⟩, ⟨areaIndex (1,2,3),true,(373519/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(493701/1000000)⟩, ⟨areaIndex (4,7,9),true,(1241/12500)⟩, ⟨areaIndex (0,3,7),true,(25027/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[109, 125, 7, 20, 63, 18, 143],⟨areaIndex (0,5,8),true,(51333/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[110, 126, 8, 21, 114, 113],⟨areaIndex (1,2,8),false,(309773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[110, 16, 124, 127, 135, 15],⟨areaIndex (2,3,8),true,(139103/1000000)⟩⟩, .regular ⟨.polynomial 28,[150, 5, 132],⟨areaIndex (0,2,8),true,(83587/200000)⟩⟩,
   .regular ⟨.polynomial 0,[148, 3, 127],⟨areaIndex (0,3,5),true,(88533/200000)⟩⟩, .regular ⟨.polynomial 20,[7, 145, 122],⟨areaIndex (0,8,9),true,(5213/15625)⟩⟩,
   .regular ⟨.polynomial 21,[142, 140, 9],⟨areaIndex (1,3,9),true,(77959/250000)⟩⟩, .regular ⟨.polynomial 24,[144, 147, 13, 158, 143, 16, 121],⟨areaIndex (1,4,7),true,(68879/250000)⟩⟩,
   .regular ⟨.polynomial 8,[139, 112, 137, 145, 15, 144, 121],⟨areaIndex (4,7,8),true,(82271/500000)⟩⟩, .regular ⟨.polynomial 10,[146, 138, 134, 13, 113, 140, 95],⟨areaIndex (2,3,7),true,(831/6250)⟩⟩,
   .regular ⟨.polynomial 29,[159, 133, 17, 5, 6, 137, 99],⟨areaIndex (0,4,8),true,(262767/1000000)⟩⟩, .regular ⟨.polynomial 11,[167, 17, 160, 147, 165, 1, 123],⟨areaIndex (0,3,7),true,(3129/25000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(3129/25000)⟩, ⟨areaIndex (0,4,8),true,(262767/1000000)⟩, ⟨areaIndex (2,3,7),true,(831/6250)⟩,
   ⟨areaIndex (4,7,8),true,(82271/500000)⟩, ⟨areaIndex (1,4,7),true,(68879/250000)⟩, ⟨areaIndex (1,3,9),true,(77959/250000)⟩,
   ⟨areaIndex (0,8,9),true,(5213/15625)⟩, ⟨areaIndex (0,3,5),true,(88533/200000)⟩, ⟨areaIndex (0,2,8),true,(83587/200000)⟩,
   ⟨areaIndex (2,3,8),true,(139103/1000000)⟩, ⟨areaIndex (1,2,8),false,(309773/500000)⟩, ⟨areaIndex (0,5,8),true,(51333/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[145, 130, 139, 140, 114, 15, 101],⟨areaIndex (4,7,9),true,(24823/250000)⟩⟩, .regular ⟨.polynomial 27,[155, 153, 0],⟨areaIndex (0,4,9),true,(493713/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 150, 4],⟨areaIndex (1,2,3),true,(373703/1000000)⟩⟩, .regular ⟨.polynomial 16,[146, 144, 6],⟨areaIndex (2,4,8),true,(175271/500000)⟩⟩,
   .regular ⟨.polynomial 17,[141, 138, 7],⟨areaIndex (3,4,7),true,(175271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[132, 142, 6, 161, 18, 153, 9],⟨areaIndex (1,7,8),true,(115369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[132, 21, 158, 6, 174, 3, 156],⟨areaIndex (1,2,7),true,(5911/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[17, 148, 1, 0, 12, 151, 139],⟨areaIndex (3,7,9),true,(125849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[130, 0, 154, 156, 20, 164, 14],⟨areaIndex (0,7,8),true,(18463/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[130, 146, 5, 18, 84, 16, 164],⟨areaIndex (0,5,8),true,(51559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[131, 147, 6, 19, 135, 134],⟨areaIndex (1,2,8),false,(123909/200000)⟩⟩, .regular ⟨.polynomial 28,[170, 2, 152],⟨areaIndex (0,2,8),true,(418007/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(418007/1000000)⟩, ⟨areaIndex (1,2,8),false,(123909/200000)⟩, ⟨areaIndex (0,5,8),true,(51559/200000)⟩,
   ⟨areaIndex (0,7,8),true,(18463/125000)⟩, ⟨areaIndex (3,7,9),true,(125849/1000000)⟩, ⟨areaIndex (1,2,7),true,(5911/40000)⟩,
   ⟨areaIndex (1,7,8),true,(115369/1000000)⟩, ⟨areaIndex (3,4,7),true,(175271/500000)⟩, ⟨areaIndex (2,4,8),true,(175271/500000)⟩,
   ⟨areaIndex (1,2,3),true,(373703/1000000)⟩, ⟨areaIndex (0,4,9),true,(493713/1000000)⟩, ⟨areaIndex (4,7,9),true,(24823/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 0,[168, 2, 147],⟨areaIndex (0,3,5),true,(88759/200000)⟩⟩, .regular ⟨.polynomial 21,[161, 159, 5],⟨areaIndex (1,3,9),true,(311849/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[163, 166, 9, 177, 162, 12, 140],⟨areaIndex (1,4,7),true,(275523/1000000)⟩⟩, .regular ⟨.polynomial 8,[158, 131, 156, 164, 11, 163, 140],⟨areaIndex (4,7,8),true,(82273/500000)⟩⟩,
   .regular ⟨.polynomial 10,[165, 157, 153, 9, 132, 159, 114],⟨areaIndex (2,3,7),true,(33241/250000)⟩⟩, .regular ⟨.polynomial 29,[178, 152, 13, 4, 5, 156, 118],⟨areaIndex (0,4,8),true,(263223/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[186, 13, 179, 166, 184, 1, 142],⟨areaIndex (0,3,7),true,(31291/250000)⟩⟩, .regular ⟨.polynomial 15,[12, 167, 2],⟨areaIndex (1,2,3),true,(373739/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[163, 161, 4],⟨areaIndex (2,4,8),true,(175273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[148, 158, 3, 177, 34, 169, 6],⟨areaIndex (1,7,8),true,(11537/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[148, 14, 174, 3, 190, 2, 172],⟨areaIndex (1,2,7),true,(73891/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[12, 164, 1, 0, 9, 167, 155],⟨areaIndex (3,7,9),true,(125851/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(125851/1000000)⟩, ⟨areaIndex (1,2,7),true,(73891/500000)⟩, ⟨areaIndex (1,7,8),true,(11537/100000)⟩,
   ⟨areaIndex (2,4,8),true,(175273/500000)⟩, ⟨areaIndex (1,2,3),true,(373739/1000000)⟩, ⟨areaIndex (0,3,7),true,(31291/250000)⟩,
   ⟨areaIndex (0,4,8),true,(263223/1000000)⟩, ⟨areaIndex (2,3,7),true,(33241/250000)⟩, ⟨areaIndex (4,7,8),true,(82273/500000)⟩,
   ⟨areaIndex (1,4,7),true,(275523/1000000)⟩, ⟨areaIndex (1,3,9),true,(311849/1000000)⟩, ⟨areaIndex (0,3,5),true,(88759/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[172, 170, 0],⟨areaIndex (1,3,9),true,(311851/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(311851/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(4553/6250)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(311851/1000000)⟩, ⟨areaIndex (1,7,8),true,(11537/100000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(175273/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state12.contains) = true := by decide +kernel
  intro e he
  exact hb13 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhStage0
