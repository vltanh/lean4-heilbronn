module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15977/125000),(697543/2000000)), ((108301/1000000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((690097/1000000),(907/1000)), ((108301/1000000),(268273/1000000)), ((690097/1000000),(986529/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((270423/500000),(726503/1000000)), ((13431/40000),(104903/200000)), ((135879/250000),(26121/31250)), ((38863/62500),(850313/1000000)), ((449419/500000),(1)), ((680741/2000000),(278637/500000))]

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
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(22082483331/40000000000)⟩, ⟨areaIndex (2,3,4),false,(419547147/500000000)⟩, ⟨areaIndex (1,3,9),false,(1010525917041/2000000000000)⟩,
   ⟨areaIndex (1,3,4),false,(891699/1000000)⟩, ⟨areaIndex (1,2,8),false,(618663079723/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(727571/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(659906897/1000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,5),false,(858713/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(811288405419/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(22211025873/31250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(731727/1000000)⟩, ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩,
   ⟨areaIndex (1,2,7),true,(544855377/4000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(92757935229/500000000000)⟩,
   ⟨areaIndex (0,4,9),true,(1058826662601/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(1002941731239/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(747147857027/2000000000000)⟩, ⟨areaIndex (0,2,7),true,(177768260241/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(460067862893/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(476663191197/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(506761343983/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(11032459417/80000000000)⟩, ⟨areaIndex (0,1,8),true,(15371233581/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(108301/1000000)⟩, ⟨areaIndex (0,1,3),true,(188711594581/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (22082483331/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (419547147/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (1010525917041/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (891699/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (618663079723/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (727571/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (659906897/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (858713/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (811288405419/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (22211025873/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (731727/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (27615620147/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (544855377/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (92757935229/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (1058826662601/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1002941731239/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (747147857027/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (177768260241/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (460067862893/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (476663191197/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (506761343983/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (11032459417/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (15371233581/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (108301/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (188711594581/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 0 2 7 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 2 4 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 3 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 7 1 3 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 7 0 1 2 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,2,7,8)

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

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

def relation19 : Relation := .fan (0,2,8) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,3,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 9 1 3 4 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,2,4,5)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (0,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 5 0 2 4 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (0,3,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[35, 32, 15],⟨areaIndex (0,3,5),true,(74303/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 27, 18],⟨areaIndex (1,4,8),false,(705699/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 19, 37, 30, 11],⟨areaIndex (1,3,8),true,(13189/125000)⟩⟩, .regular ⟨.polynomial 3,[44, 20, 38, 27, 12],⟨areaIndex (2,3,8),true,(68823/500000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 23, 38, 28, 13],⟨areaIndex (2,4,5),true,(33549/250000)⟩⟩, .regular ⟨.polynomial 5,[45, 22, 41, 26, 6],⟨areaIndex (0,4,8),true,(21957/100000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 3, 26, 52, 43, 33, 12],⟨areaIndex (0,7,8),true,(21533/200000)⟩⟩, .regular ⟨.polynomial 7,[29, 4, 27, 35, 28, 34, 13],⟨areaIndex (4,7,8),true,(15731/100000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 29, 23, 48, 43, 3, 9],⟨areaIndex (0,5,8),true,(191233/1000000)⟩⟩, .regular ⟨.polynomial 9,[37, 29, 26, 39, 6, 31, 7],⟨areaIndex (2,3,7),true,(25657/200000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 28, 50, 37, 55, 0, 15],⟨areaIndex (0,3,7),true,(57843/500000)⟩⟩, .regular ⟨.polynomial 11,[49, 4, 31],⟨areaIndex (0,2,8),true,(378433/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(378433/1000000)⟩, ⟨areaIndex (0,3,7),true,(57843/500000)⟩, ⟨areaIndex (2,3,7),true,(25657/200000)⟩,
   ⟨areaIndex (0,5,8),true,(191233/1000000)⟩, ⟨areaIndex (4,7,8),true,(15731/100000)⟩, ⟨areaIndex (0,7,8),true,(21533/200000)⟩,
   ⟨areaIndex (0,4,8),true,(21957/100000)⟩, ⟨areaIndex (2,4,5),true,(33549/250000)⟩, ⟨areaIndex (2,3,8),true,(68823/500000)⟩,
   ⟨areaIndex (1,3,8),true,(13189/125000)⟩, ⟨areaIndex (1,4,8),false,(705699/1000000)⟩, ⟨areaIndex (0,3,5),true,(74303/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 3, 27],⟨areaIndex (0,3,5),true,(377233/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 44, 26],⟨areaIndex (0,3,9),true,(150843/500000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 41, 4],⟨areaIndex (1,2,3),true,(178749/500000)⟩⟩, .regular ⟨.polynomial 15,[37, 35, 7],⟨areaIndex (2,4,8),true,(34331/100000)⟩⟩,
   .regular ⟨.polynomial 16,[33, 30, 8],⟨areaIndex (3,4,7),true,(34331/100000)⟩⟩, .regular ⟨.polynomial 17,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 18,[42],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[29, 39, 12, 57, 5, 42, 31],⟨areaIndex (3,7,9),true,(24061/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[29, 37, 14, 55, 65, 23],⟨areaIndex (1,4,8),false,(674849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[29, 36, 12, 56, 61, 22, 16],⟨areaIndex (2,4,8),false,(591187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[29, 2, 53, 11, 69, 7, 51],⟨areaIndex (1,2,7),true,(29123/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[29, 13, 50, 0, 66, 11, 58],⟨areaIndex (0,7,8),true,(139051/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(139051/1000000)⟩, ⟨areaIndex (1,2,7),true,(29123/200000)⟩, ⟨areaIndex (2,4,8),false,(591187/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(674849/1000000)⟩, ⟨areaIndex (3,7,9),true,(24061/200000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,7),true,(34331/100000)⟩, ⟨areaIndex (2,4,8),true,(34331/100000)⟩,
   ⟨areaIndex (1,2,3),true,(178749/500000)⟩, ⟨areaIndex (0,3,9),true,(150843/500000)⟩, ⟨areaIndex (0,3,5),true,(377233/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[25, 7, 46, 14, 71, 70, 69],⟨areaIndex (0,1,7),true,(105947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[26, 42, 9, 21, 72, 71, 70],⟨areaIndex (0,1,8),true,(134669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[27, 43, 10, 22, 66, 62],⟨areaIndex (0,4,8),true,(258003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[28, 44, 11, 23, 66, 14, 61],⟨areaIndex (0,5,8),true,(1403/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[6, 20, 48, 50, 52, 24],⟨areaIndex (2,3,7),true,(65413/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[7, 21, 49, 51, 52, 45, 41],⟨areaIndex (3,7,9),true,(122259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[30, 22, 44, 47, 54, 1],⟨areaIndex (2,3,8),true,(138949/1000000)⟩⟩, .regular ⟨.polynomial 19,[69, 7, 51],⟨areaIndex (0,2,8),true,(409819/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[67, 4, 47],⟨areaIndex (0,3,5),true,(5131/12500)⟩⟩, .regular ⟨.polynomial 20,[60, 58, 3],⟨areaIndex (1,3,9),true,(308259/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[58, 54, 3, 56, 12],⟨areaIndex (2,3,7),true,(131031/1000000)⟩⟩, .regular ⟨.polynomial 22,[59, 49, 0, 52, 35],⟨areaIndex (2,3,8),true,(17373/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(17373/125000)⟩, ⟨areaIndex (2,3,7),true,(131031/1000000)⟩, ⟨areaIndex (1,3,9),true,(308259/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(5131/12500)⟩, ⟨areaIndex (0,2,8),true,(409819/1000000)⟩, ⟨areaIndex (2,3,8),true,(138949/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(122259/1000000)⟩, ⟨areaIndex (2,3,7),true,(65413/500000)⟩, ⟨areaIndex (0,5,8),true,(1403/6250)⟩,
   ⟨areaIndex (0,4,8),true,(258003/1000000)⟩, ⟨areaIndex (0,1,8),true,(134669/1000000)⟩, ⟨areaIndex (0,1,7),true,(105947/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[64, 67, 19, 78, 63, 69, 43],⟨areaIndex (1,4,7),true,(290543/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 34, 57, 65, 21, 64, 43],⟨areaIndex (4,7,8),true,(166373/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 22, 53, 78, 73, 33, 39],⟨areaIndex (0,5,8),true,(235649/1000000)⟩⟩, .regular ⟨.polynomial 9,[67, 59, 56, 16, 36, 61, 18],⟨areaIndex (2,3,7),true,(27089/200000)⟩⟩,
   .regular ⟨.polynomial 10,[87, 23, 80, 67, 85, 0, 45],⟨areaIndex (0,3,7),true,(31243/250000)⟩⟩, .regular ⟨.polynomial 24,[81, 75, 22],⟨areaIndex (0,2,5),true,(263663/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[77, 3, 57],⟨areaIndex (0,3,5),true,(421649/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 74, 13],⟨areaIndex (0,3,9),true,(340231/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 71, 4],⟨areaIndex (1,2,3),true,(18703/50000)⟩⟩, .regular ⟨.polynomial 15,[67, 65, 7],⟨areaIndex (2,4,8),true,(352373/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 60, 8],⟨areaIndex (3,4,7),true,(352373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[57, 67, 23, 85, 3, 70, 59],⟨areaIndex (3,7,9),true,(125349/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(125349/1000000)⟩, ⟨areaIndex (3,4,7),true,(352373/1000000)⟩, ⟨areaIndex (2,4,8),true,(352373/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(18703/50000)⟩, ⟨areaIndex (0,3,9),true,(340231/1000000)⟩, ⟨areaIndex (0,3,5),true,(421649/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(263663/1000000)⟩, ⟨areaIndex (0,3,7),true,(31243/250000)⟩, ⟨areaIndex (2,3,7),true,(27089/200000)⟩,
   ⟨areaIndex (0,5,8),true,(235649/1000000)⟩, ⟨areaIndex (4,7,8),true,(166373/1000000)⟩, ⟨areaIndex (1,4,7),true,(290543/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[57, 65, 21, 83, 23, 75, 11],⟨areaIndex (1,7,8),true,(14641/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[56, 1, 80, 8, 96, 4, 78],⟨areaIndex (1,2,7),true,(9317/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[56, 10, 77, 0, 24, 18, 85],⟨areaIndex (0,7,8),true,(146201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[55, 71, 2, 1, 17, 74, 63],⟨areaIndex (3,7,9),true,(62679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[53, 69, 6, 16, 99, 98, 97],⟨areaIndex (0,1,8),true,(135727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[54, 70, 7, 17, 11, 10, 87],⟨areaIndex (0,5,8),true,(249929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[54, 16, 68, 71, 78, 14],⟨areaIndex (2,3,8),true,(139727/1000000)⟩⟩, .regular ⟨.polynomial 0,[90, 1, 70],⟨areaIndex (0,3,5),true,(435929/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 87, 67],⟨areaIndex (0,8,9),true,(332201/1000000)⟩⟩, .regular ⟨.polynomial 26,[103, 10, 93, 84, 60],⟨areaIndex (0,3,7),true,(63437/500000)⟩⟩,
   .regular ⟨.polynomial 7,[80, 55, 78, 86, 12, 85, 64],⟨areaIndex (4,7,8),true,(3353/20000)⟩⟩, .regular ⟨.polynomial 8,[3, 13, 74, 99, 94, 54, 60],⟨areaIndex (0,5,8),true,(250769/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(250769/1000000)⟩, ⟨areaIndex (4,7,8),true,(3353/20000)⟩, ⟨areaIndex (0,3,7),true,(63437/500000)⟩,
   ⟨areaIndex (0,8,9),true,(332201/1000000)⟩, ⟨areaIndex (0,3,5),true,(435929/1000000)⟩, ⟨areaIndex (2,3,8),true,(139727/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(249929/1000000)⟩, ⟨areaIndex (0,1,8),true,(135727/1000000)⟩, ⟨areaIndex (3,7,9),true,(62679/500000)⟩,
   ⟨areaIndex (0,7,8),true,(146201/1000000)⟩, ⟨areaIndex (1,2,7),true,(9317/62500)⟩, ⟨areaIndex (1,7,8),true,(14641/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[88, 80, 77, 10, 57, 82, 39],⟨areaIndex (2,3,7),true,(67961/500000)⟩⟩, .regular ⟨.polynomial 12,[96, 1, 76],⟨areaIndex (0,3,5),true,(436769/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 93, 10],⟨areaIndex (0,3,9),true,(21577/62500)⟩⟩, .regular ⟨.polynomial 14,[13, 90, 2],⟨areaIndex (1,2,3),true,(188997/500000)⟩⟩,
   .regular ⟨.polynomial 15,[86, 84, 5],⟨areaIndex (2,4,8),true,(7073/20000)⟩⟩, .regular ⟨.polynomial 16,[82, 79, 6],⟨areaIndex (3,4,7),true,(7073/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[76, 86, 15, 104, 3, 89, 78],⟨areaIndex (3,7,9),true,(126003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[74, 0, 98, 9, 114, 3, 96],⟨areaIndex (1,2,7),true,(149869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[70, 1, 93, 95, 15, 103, 11],⟨areaIndex (0,7,8),true,(147683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[70, 86, 4, 14, 116, 115, 114],⟨areaIndex (0,1,8),true,(135887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[71, 87, 5, 15, 28, 8, 104],⟨areaIndex (0,5,8),true,(128401/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[71, 12, 85, 88, 95, 10],⟨areaIndex (2,3,8),true,(4369/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(4369/31250)⟩, ⟨areaIndex (0,5,8),true,(128401/500000)⟩, ⟨areaIndex (0,1,8),true,(135887/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(147683/1000000)⟩, ⟨areaIndex (1,2,7),true,(149869/1000000)⟩, ⟨areaIndex (3,7,9),true,(126003/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(7073/20000)⟩, ⟨areaIndex (2,4,8),true,(7073/20000)⟩, ⟨areaIndex (1,2,3),true,(188997/500000)⟩,
   ⟨areaIndex (0,3,9),true,(21577/62500)⟩, ⟨areaIndex (0,3,5),true,(436769/1000000)⟩, ⟨areaIndex (2,3,7),true,(67961/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 0,[107, 1, 87],⟨areaIndex (0,3,5),true,(221401/500000)⟩⟩, .regular ⟨.polynomial 25,[4, 104, 84],⟨areaIndex (0,8,9),true,(333683/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[120, 8, 110, 101, 77],⟨areaIndex (0,3,7),true,(15893/125000)⟩⟩, .regular ⟨.polynomial 7,[97, 72, 95, 103, 10, 102, 81],⟨areaIndex (4,7,8),true,(16783/100000)⟩⟩,
   .regular ⟨.polynomial 9,[104, 96, 93, 8, 73, 98, 55],⟨areaIndex (2,3,7),true,(136031/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 108, 10],⟨areaIndex (0,3,9),true,(346147/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 105, 1],⟨areaIndex (1,2,3),true,(3789/10000)⟩⟩, .regular ⟨.polynomial 15,[101, 99, 3],⟨areaIndex (2,4,8),true,(35383/100000)⟩⟩,
   .regular ⟨.polynomial 16,[97, 94, 4],⟨areaIndex (3,4,7),true,(35383/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[91, 101, 12, 119, 3, 104, 93],⟨areaIndex (3,7,9),true,(126123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[89, 0, 113, 7, 129, 3, 111],⟨areaIndex (1,2,7),true,(150039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[85, 1, 108, 110, 13, 118, 9],⟨areaIndex (0,7,8),true,(74003/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(74003/500000)⟩, ⟨areaIndex (1,2,7),true,(150039/1000000)⟩, ⟨areaIndex (3,7,9),true,(126123/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(35383/100000)⟩, ⟨areaIndex (2,4,8),true,(35383/100000)⟩, ⟨areaIndex (1,2,3),true,(3789/10000)⟩,
   ⟨areaIndex (0,3,9),true,(346147/1000000)⟩, ⟨areaIndex (2,3,7),true,(136031/1000000)⟩, ⟨areaIndex (4,7,8),true,(16783/100000)⟩,
   ⟨areaIndex (0,3,7),true,(15893/125000)⟩, ⟨areaIndex (0,8,9),true,(333683/1000000)⟩, ⟨areaIndex (0,3,5),true,(221401/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[85, 101, 4, 12, 131, 130, 129],⟨areaIndex (0,1,8),true,(135909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[86, 102, 5, 13, 43, 12, 119],⟨areaIndex (0,5,8),true,(12971/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[86, 10, 100, 103, 110, 9],⟨areaIndex (2,3,8),true,(69913/500000)⟩⟩, .regular ⟨.polynomial 0,[122, 1, 102],⟨areaIndex (0,3,5),true,(22271/50000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 119, 99],⟨areaIndex (0,8,9),true,(167003/500000)⟩⟩, .regular ⟨.polynomial 26,[135, 8, 125, 116, 92],⟨areaIndex (0,3,7),true,(63591/500000)⟩⟩,
   .regular ⟨.polynomial 7,[112, 87, 110, 118, 10, 117, 96],⟨areaIndex (4,7,8),true,(10491/62500)⟩⟩, .regular ⟨.polynomial 9,[119, 111, 108, 8, 88, 113, 70],⟨areaIndex (2,3,7),true,(27211/200000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 123, 10],⟨areaIndex (0,3,9),true,(69261/200000)⟩⟩, .regular ⟨.polynomial 15,[115, 113, 2],⟨areaIndex (2,4,8),true,(5529/15625)⟩⟩,
   .regular ⟨.polynomial 16,[111, 108, 3],⟨areaIndex (3,4,7),true,(5529/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[105, 115, 11, 133, 2, 118, 107],⟨areaIndex (3,7,9),true,(1971/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(1971/15625)⟩, ⟨areaIndex (3,4,7),true,(5529/15625)⟩, ⟨areaIndex (2,4,8),true,(5529/15625)⟩,
   ⟨areaIndex (0,3,9),true,(69261/200000)⟩, ⟨areaIndex (2,3,7),true,(27211/200000)⟩, ⟨areaIndex (4,7,8),true,(10491/62500)⟩,
   ⟨areaIndex (0,3,7),true,(63591/500000)⟩, ⟨areaIndex (0,8,9),true,(167003/500000)⟩, ⟨areaIndex (0,3,5),true,(22271/50000)⟩,
   ⟨areaIndex (2,3,8),true,(69913/500000)⟩, ⟨areaIndex (0,5,8),true,(12971/50000)⟩, ⟨areaIndex (0,1,8),true,(135909/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[98, 0, 121, 123, 11, 131, 7],⟨areaIndex (0,7,8),true,(18509/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[98, 2, 119, 5, 144, 143, 142],⟨areaIndex (0,1,7),true,(106089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[99, 115, 4, 11, 145, 144, 143],⟨areaIndex (0,1,8),true,(16989/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[100, 116, 5, 12, 57, 11, 133],⟨areaIndex (0,5,8),true,(130267/500000)⟩⟩,
   .regular ⟨.polynomial 19,[138, 3, 120],⟨areaIndex (0,2,8),true,(10471/25000)⟩⟩, .regular ⟨.polynomial 0,[136, 1, 116],⟨areaIndex (0,3,5),true,(223267/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 133, 113],⟨areaIndex (0,8,9),true,(41759/125000)⟩⟩, .regular ⟨.polynomial 26,[149, 8, 139, 130, 106],⟨areaIndex (0,3,7),true,(31797/250000)⟩⟩,
   .regular ⟨.polynomial 23,[132, 135, 9, 146, 131, 137, 111],⟨areaIndex (1,4,7),true,(29311/100000)⟩⟩, .regular ⟨.polynomial 7,[127, 102, 125, 133, 11, 132, 111],⟨areaIndex (4,7,8),true,(167859/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[146, 121, 12, 4, 5, 125, 88],⟨areaIndex (0,4,8),true,(266031/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 138, 11],⟨areaIndex (0,3,9),true,(86583/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(86583/250000)⟩, ⟨areaIndex (0,4,8),true,(266031/1000000)⟩, ⟨areaIndex (4,7,8),true,(167859/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(29311/100000)⟩, ⟨areaIndex (0,3,7),true,(31797/250000)⟩, ⟨areaIndex (0,8,9),true,(41759/125000)⟩,
   ⟨areaIndex (0,3,5),true,(223267/500000)⟩, ⟨areaIndex (0,2,8),true,(10471/25000)⟩, ⟨areaIndex (0,5,8),true,(130267/500000)⟩,
   ⟨areaIndex (0,1,8),true,(16989/125000)⟩, ⟨areaIndex (0,1,7),true,(106089/1000000)⟩, ⟨areaIndex (0,7,8),true,(18509/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 15,[130, 128, 2],⟨areaIndex (2,4,8),true,(353859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[119, 129, 12, 147, 1, 132, 121],⟨areaIndex (3,7,9),true,(126147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[119, 127, 3, 145, 12, 137, 5],⟨areaIndex (1,7,8),true,(117439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[113, 1, 136, 138, 12, 146, 8],⟨areaIndex (0,7,8),true,(74043/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 143, 2],⟨areaIndex (0,3,9),true,(69267/200000)⟩⟩, .regular ⟨.polynomial 7,[135, 110, 133, 141, 4, 140, 119],⟨areaIndex (4,7,8),true,(8393/50000)⟩⟩,
   .regular ⟨.polynomial 15,[136, 134, 0],⟨areaIndex (2,4,8),true,(17693/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[125, 135, 3, 153, 2, 138, 127],⟨areaIndex (3,7,9),true,(31537/250000)⟩⟩,
   .regular ⟨.polynomial 20,[143, 141, 0],⟨areaIndex (1,3,9),true,(78037/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(78037/250000)⟩, ⟨areaIndex (3,7,9),true,(31537/250000)⟩, ⟨areaIndex (2,4,8),true,(17693/50000)⟩,
   ⟨areaIndex (4,7,8),true,(8393/50000)⟩, ⟨areaIndex (0,3,9),true,(69267/200000)⟩, ⟨areaIndex (0,7,8),true,(74043/500000)⟩,
   ⟨areaIndex (1,7,8),true,(117439/1000000)⟩, ⟨areaIndex (3,7,9),true,(126147/1000000)⟩, ⟨areaIndex (2,4,8),true,(353859/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),false,(727571/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(78037/250000)⟩,
   ⟨areaIndex (1,7,8),true,(117439/1000000)⟩, ⟨areaIndex (2,4,8),true,(17693/50000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhStage1
