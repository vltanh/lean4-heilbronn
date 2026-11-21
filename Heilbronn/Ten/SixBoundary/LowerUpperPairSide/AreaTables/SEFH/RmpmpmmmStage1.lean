module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((232493/1000000),(237813/500000)), ((32969/200000),(144577/500000)), ((93/250),(859021/1000000)), ((222713/500000),(392657/500000)), ((32969/200000),(144577/500000)), ((22141/40000),(392657/500000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((550041/1000000),(907/1000)), ((145371/500000),(673803/1000000)), ((146781/500000),(24539/40000)), ((578811/1000000),(413791/500000)), ((71/100),(1)), ((417/3125),(220299/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(60667477047/100000000000)⟩, ⟨areaIndex (3,4,5),false,(238866129123/500000000000)⟩, ⟨areaIndex (2,4,9),false,(71927207869/100000000000)⟩,
   ⟨areaIndex (2,3,4),false,(79068172167/100000000000)⟩, ⟨areaIndex (1,4,5),false,(144577/500000)⟩, ⟨areaIndex (1,3,5),false,(392657/500000)⟩,
   ⟨areaIndex (1,3,4),false,(167031/200000)⟩, ⟨areaIndex (0,3,4),false,(146481211923/200000000000)⟩, ⟨areaIndex (0,1,4),false,(144577/500000)⟩,
   ⟨areaIndex (0,1,3),false,(35323345247/62500000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(20931827833/100000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(2083277209/12500000000)⟩,
   ⟨areaIndex (1,4,9),true,(210423/500000)⟩, ⟨areaIndex (1,4,5),true,(32969/200000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(261133870877/500000000000)⟩, ⟨areaIndex (1,3,4),true,(355423/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(18903986533/50000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(27176654753/62500000000)⟩,
   ⟨areaIndex (0,2,4),true,(27347169597/100000000000)⟩, ⟨areaIndex (0,1,7),true,(68741369309/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(32969/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (60667477047/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (238866129123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (71927207869/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (79068172167/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (144577/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (392657/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (167031/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (146481211923/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (144577/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (35323345247/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (20931827833/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (2083277209/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (210423/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (32969/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (261133870877/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (355423/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (18903986533/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (27176654753/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (27347169597/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (68741369309/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (32969/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 2 4 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 7 0 1 3 4

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 5 1 4 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 5 2 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 7 0 1 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 8 0 1 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 9 0 1 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 1 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,1,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (3,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,4,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,3,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (4,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 4 0 1 3 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 7 1 3 4 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 3 8 0 2 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 4 8 0 2 5 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 8 1 2 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,1,3,4)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,1,3,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,3,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,4,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[43, 40, 30],⟨areaIndex (0,1,3),true,(161741/500000)⟩⟩, .regular ⟨.polynomial 0,[10, 41, 31],⟨areaIndex (0,1,7),false,(189587/500000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 26, 21],⟨areaIndex (2,4,7),false,(302341/500000)⟩⟩, .regular ⟨.polynomial 2,[4, 20, 16],⟨areaIndex (3,4,8),false,(291733/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[50, 43, 48, 46, 12],⟨areaIndex (0,2,5),true,(117867/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 44, 49, 46, 13],⟨areaIndex (0,3,5),true,(243893/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[52, 38, 51, 41, 15],⟨areaIndex (1,2,4),true,(4503/31250)⟩⟩, .regular ⟨.polynomial 6,[0, 30, 40, 32, 9],⟨areaIndex (1,2,3),true,(108363/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[49, 38, 48, 40, 17],⟨areaIndex (3,4,7),true,(188521/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 39, 49, 40, 18],⟨areaIndex (3,5,7),true,(15759/125000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 30, 41, 35, 16],⟨areaIndex (2,3,5),true,(117549/250000)⟩⟩, .regular ⟨.polynomial 10,[3, 2, 41, 36, 17],⟨areaIndex (2,3,7),true,(50871/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(50871/500000)⟩, ⟨areaIndex (2,3,5),true,(117549/250000)⟩, ⟨areaIndex (3,5,7),true,(15759/125000)⟩,
   ⟨areaIndex (3,4,7),true,(188521/1000000)⟩, ⟨areaIndex (1,2,3),true,(108363/1000000)⟩, ⟨areaIndex (1,2,4),true,(4503/31250)⟩,
   ⟨areaIndex (0,3,5),true,(243893/1000000)⟩, ⟨areaIndex (0,2,5),true,(117867/1000000)⟩, ⟨areaIndex (3,4,8),false,(291733/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(302341/500000)⟩, ⟨areaIndex (0,1,7),false,(189587/500000)⟩, ⟨areaIndex (0,1,3),true,(161741/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[5, 30, 44, 33, 15],⟨areaIndex (1,4,8),true,(50279/500000)⟩⟩, .regular ⟨.polynomial 12,[45, 25, 0, 4, 9],⟨areaIndex (1,4,7),true,(72897/250000)⟩⟩,
   .regular ⟨.polynomial 13,[39, 26, 35, 5, 10],⟨areaIndex (2,4,7),true,(140667/500000)⟩⟩, .regular ⟨.polynomial 13,[40, 27, 36, 6, 12],⟨areaIndex (3,4,8),true,(135731/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 36, 55, 47, 20],⟨areaIndex (0,3,5),true,(25771/100000)⟩⟩, .regular ⟨.polynomial 15,[39, 47, 31, 9, 2, 48, 23],⟨areaIndex (2,5,7),true,(235443/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 3, 59, 52, 63, 6, 24],⟨areaIndex (0,2,7),true,(2773/15625)⟩⟩, .regular ⟨.polynomial 17,[5, 36, 31, 50, 6, 9, 20],⟨areaIndex (1,7,8),true,(184969/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 37, 32, 9, 41, 10, 21],⟨areaIndex (2,7,8),true,(85421/500000)⟩⟩, .regular ⟨.polynomial 19,[49, 61, 60, 51, 65, 12, 29],⟨areaIndex (3,5,7),true,(143563/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[67, 39, 61, 51, 66, 6, 26],⟨areaIndex (0,3,8),true,(186407/1000000)⟩⟩, .regular ⟨.polynomial 21,[22, 34, 53, 60, 63, 50, 23],⟨areaIndex (0,1,7),true,(172059/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(172059/1000000)⟩, ⟨areaIndex (0,3,8),true,(186407/1000000)⟩, ⟨areaIndex (3,5,7),true,(143563/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(85421/500000)⟩, ⟨areaIndex (1,7,8),true,(184969/1000000)⟩, ⟨areaIndex (0,2,7),true,(2773/15625)⟩,
   ⟨areaIndex (2,5,7),true,(235443/1000000)⟩, ⟨areaIndex (0,3,5),true,(25771/100000)⟩, ⟨areaIndex (3,4,8),true,(135731/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(140667/500000)⟩, ⟨areaIndex (1,4,7),true,(72897/250000)⟩, ⟨areaIndex (1,4,8),true,(50279/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[69, 34, 63, 4, 68, 36, 28],⟨areaIndex (0,7,8),true,(142421/1000000)⟩⟩, .regular ⟨.polynomial 23,[1, 65, 55],⟨areaIndex (0,1,3),true,(358059/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 66, 14],⟨areaIndex (0,2,3),true,(186107/500000)⟩⟩, .regular ⟨.polynomial 25,[65, 2, 39],⟨areaIndex (0,4,7),true,(328421/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 10, 6],⟨areaIndex (2,3,5),true,(120187/250000)⟩⟩, .regular ⟨.polynomial 27,[17, 8, 45],⟨areaIndex (2,3,8),true,(22849/62500)⟩⟩,
   .regular ⟨.polynomial 28,[51, 9, 42],⟨areaIndex (2,4,7),true,(178421/500000)⟩⟩, .regular ⟨.polynomial 29,[15, 48, 44],⟨areaIndex (3,4,5),true,(321731/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[24],⟨areaIndex (1,2,5),true,(108363/1000000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,3,5),false,(678269/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[59],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[44, 65, 75, 11, 80, 41],⟨areaIndex (1,4,7),false,(266589/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(266589/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(678269/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(108363/1000000)⟩, ⟨areaIndex (3,4,5),true,(321731/1000000)⟩, ⟨areaIndex (2,4,7),true,(178421/500000)⟩,
   ⟨areaIndex (2,3,8),true,(22849/62500)⟩, ⟨areaIndex (2,3,5),true,(120187/250000)⟩, ⟨areaIndex (0,4,7),true,(328421/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(186107/500000)⟩, ⟨areaIndex (0,1,3),true,(358059/1000000)⟩, ⟨areaIndex (0,7,8),true,(142421/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[45, 66, 76, 12, 78, 29, 39],⟨areaIndex (2,4,7),false,(115439/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[46, 67, 77, 13, 32, 4, 3],⟨areaIndex (2,5,7),false,(417823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[47, 68, 78, 14, 74, 64, 55],⟨areaIndex (5,7,8),true,(105121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[3, 51, 19, 26, 47, 37],⟨areaIndex (0,1,8),false,(281807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[4, 52, 20, 27, 72, 31],⟨areaIndex (3,4,8),true,(31909/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[44, 32, 10, 29, 87, 15, 86],⟨areaIndex (0,1,7),true,(55467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[45, 33, 11, 30, 37, 25, 81],⟨areaIndex (0,5,7),true,(10829/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,3, true⟩,[46, 34, 12, 31, 35, 49],⟨areaIndex (1,3,7),false,(233281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[47, 35, 13, 32, 11, 75, 72],⟨areaIndex (1,5,7),true,(302429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[48, 36, 14, 33, 16, 67],⟨areaIndex (2,5,7),true,(2439/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[49, 5, 67, 16, 39, 78],⟨areaIndex (1,4,8),true,(22537/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[13, 25, 1, 35, 72, 15],⟨areaIndex (3,4,7),true,(195153/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(195153/1000000)⟩, ⟨areaIndex (1,4,8),true,(22537/200000)⟩, ⟨areaIndex (2,5,7),true,(2439/10000)⟩,
   ⟨areaIndex (1,5,7),true,(302429/1000000)⟩, ⟨areaIndex (1,3,7),false,(233281/1000000)⟩, ⟨areaIndex (0,5,7),true,(10829/62500)⟩,
   ⟨areaIndex (0,1,7),true,(55467/250000)⟩, ⟨areaIndex (3,4,8),true,(31909/200000)⟩, ⟨areaIndex (0,1,8),false,(281807/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(105121/1000000)⟩, ⟨areaIndex (2,5,7),false,(417823/1000000)⟩, ⟨areaIndex (2,4,7),false,(115439/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,0,3, true⟩,[11, 60, 27, 69, 21, 55, 88],⟨areaIndex (0,3,8),false,(34369/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,4, true⟩,[12, 61, 28, 70, 91, 21],⟨areaIndex (0,4,8),true,(15153/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,1,3, true⟩,[13, 62, 29, 71, 42, 56, 6],⟨areaIndex (1,3,8),false,(261953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,3,4, false⟩,[14, 63, 30, 72, 76, 3],⟨areaIndex (3,4,8),true,(179079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,4,5, false⟩,[15, 64, 31, 73, 74, 66],⟨areaIndex (4,5,8),true,(98349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[54, 0, 70, 1, 93, 25, 10],⟨areaIndex (0,7,8),true,(42229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[54, 65, 69, 6, 46, 47, 87],⟨areaIndex (1,2,7),true,(103187/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 95, 85],⟨areaIndex (0,1,3),true,(101967/250000)⟩⟩,
   .regular ⟨.polynomial 33,[33, 6, 4],⟨areaIndex (0,3,4),true,(48671/100000)⟩⟩, .regular ⟨.polynomial 34,[7, 3, 69],⟨areaIndex (0,4,7),true,(19157/50000)⟩⟩,
   .regular ⟨.polynomial 35,[88, 13, 36],⟨areaIndex (1,3,5),true,(33687/62500)⟩⟩, .regular ⟨.polynomial 36,[12, 39, 71],⟨areaIndex (1,4,7),true,(195327/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(195327/500000)⟩, ⟨areaIndex (1,3,5),true,(33687/62500)⟩, ⟨areaIndex (0,4,7),true,(19157/50000)⟩,
   ⟨areaIndex (0,3,4),true,(48671/100000)⟩, ⟨areaIndex (0,1,3),true,(101967/250000)⟩, ⟨areaIndex (1,2,7),true,(103187/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(42229/250000)⟩, ⟨areaIndex (4,5,8),true,(98349/1000000)⟩, ⟨areaIndex (3,4,8),true,(179079/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(261953/500000)⟩, ⟨areaIndex (0,4,8),true,(15153/125000)⟩, ⟨areaIndex (0,3,8),false,(34369/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[8, 77, 7],⟨areaIndex (3,4,5),true,(92607/250000)⟩⟩, .regular ⟨.polynomial 37,[8, 73, 22],⟨areaIndex (4,5,7),true,(29647/100000)⟩⟩,
   .regular ⟨.polynomial 38,[106, 4, 20, 101, 70],⟨areaIndex (0,5,7),true,(194587/1000000)⟩⟩, .regular ⟨.polynomial 5,[109, 95, 108, 55, 72],⟨areaIndex (1,2,4),true,(4643/31250)⟩⟩,
   .regular ⟨.polynomial 39,[8, 92, 108, 96, 69],⟨areaIndex (0,1,4),true,(42449/250000)⟩⟩, .regular ⟨.polynomial 6,[1, 88, 98, 90, 67],⟨areaIndex (1,2,3),true,(54471/500000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 96, 106, 98, 75],⟨areaIndex (3,4,7),true,(197059/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 6, 8, 92, 73],⟨areaIndex (2,3,5),true,(248107/500000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 1, 98, 93, 74],⟨areaIndex (2,3,7),true,(51493/500000)⟩⟩, .regular ⟨.polynomial 40,[94, 47, 0, 8, 35],⟨areaIndex (3,4,7),true,(203137/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 9, 109, 102, 77],⟨areaIndex (1,4,5),true,(176139/1000000)⟩⟩, .regular ⟨.polynomial 42,[113, 10, 110, 96, 36],⟨areaIndex (0,3,4),true,(135493/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(135493/250000)⟩, ⟨areaIndex (1,4,5),true,(176139/1000000)⟩, ⟨areaIndex (3,4,7),true,(203137/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(51493/500000)⟩, ⟨areaIndex (2,3,5),true,(248107/500000)⟩, ⟨areaIndex (3,4,7),true,(197059/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(54471/500000)⟩, ⟨areaIndex (0,1,4),true,(42449/250000)⟩, ⟨areaIndex (1,2,4),true,(4643/31250)⟩,
   ⟨areaIndex (0,5,7),true,(194587/1000000)⟩, ⟨areaIndex (4,5,7),true,(29647/100000)⟩, ⟨areaIndex (3,4,5),true,(92607/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[114, 11, 111, 97, 79],⟨areaIndex (2,4,5),true,(56609/250000)⟩⟩, .regular ⟨.polynomial 11,[9, 21, 105, 94, 76],⟨areaIndex (1,4,8),true,(5863/50000)⟩⟩,
   .regular ⟨.polynomial 13,[99, 86, 95, 4, 37],⟨areaIndex (3,4,8),true,(180687/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 87, 96, 13, 38],⟨areaIndex (4,5,8),true,(21063/200000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 45, 106, 118, 116, 12, 79],⟨areaIndex (0,1,7),true,(46743/200000)⟩⟩, .regular ⟨.polynomial 16,[21, 46, 5, 22, 12, 8, 83],⟨areaIndex (0,2,7),true,(262173/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 23, 7, 9, 19, 47, 84],⟨areaIndex (2,5,7),true,(148893/500000)⟩⟩, .regular ⟨.polynomial 17,[19, 96, 91, 20, 5, 57, 80],⟨areaIndex (1,7,8),true,(216211/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 97, 92, 12, 101, 58, 81],⟨areaIndex (2,7,8),true,(194011/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 121, 120, 111, 125, 11, 89],⟨areaIndex (3,5,7),true,(151897/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[124, 99, 121, 52, 77, 7, 33],⟨areaIndex (2,4,5),true,(234889/1000000)⟩⟩, .regular ⟨.polynomial 46,[125, 100, 122, 53, 78, 8, 48],⟨areaIndex (0,3,8),true,(13191/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(13191/50000)⟩, ⟨areaIndex (2,4,5),true,(234889/1000000)⟩, ⟨areaIndex (3,5,7),true,(151897/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(194011/1000000)⟩, ⟨areaIndex (1,7,8),true,(216211/1000000)⟩, ⟨areaIndex (2,5,7),true,(148893/500000)⟩,
   ⟨areaIndex (0,2,7),true,(262173/1000000)⟩, ⟨areaIndex (0,1,7),true,(46743/200000)⟩, ⟨areaIndex (4,5,8),true,(21063/200000)⟩,
   ⟨areaIndex (3,4,8),true,(180687/1000000)⟩, ⟨areaIndex (1,4,8),true,(5863/50000)⟩, ⟨areaIndex (2,4,5),true,(56609/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 47,[79, 96, 21, 105, 6, 8, 46],⟨areaIndex (0,4,8),true,(135629/1000000)⟩⟩, .regular ⟨.polynomial 48,[19, 9, 26, 106, 52, 10, 51],⟨areaIndex (1,4,8),true,(23937/200000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 94, 92],⟨areaIndex (0,3,4),false,(716441/1000000)⟩⟩, .regular ⟨.polynomial 50,[47, 3, 36],⟨areaIndex (0,1,3),false,(541893/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 128, 19],⟨areaIndex (0,2,3),true,(458159/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 4, 14],⟨areaIndex (0,3,4),true,(72517/125000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 10, 102],⟨areaIndex (1,4,7),true,(13403/31250)⟩⟩, .regular ⟨.polynomial 26,[22, 12, 9],⟨areaIndex (2,3,5),true,(552669/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[113, 11, 104],⟨areaIndex (2,4,7),true,(380011/1000000)⟩⟩, .regular ⟨.polynomial 29,[18, 110, 17],⟨areaIndex (3,4,5),true,(189501/500000)⟩⟩,
   .regular ⟨.polynomial 31,[0],⟨areaIndex (2,3,5),false,(310499/500000)⟩⟩, .regular ⟨.polynomial 32,[12],⟨areaIndex (2,3,4),false,(765111/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(765111/1000000)⟩, ⟨areaIndex (2,3,5),false,(310499/500000)⟩, ⟨areaIndex (3,4,5),true,(189501/500000)⟩,
   ⟨areaIndex (2,4,7),true,(380011/1000000)⟩, ⟨areaIndex (2,3,5),true,(552669/1000000)⟩, ⟨areaIndex (1,4,7),true,(13403/31250)⟩,
   ⟨areaIndex (0,3,4),true,(72517/125000)⟩, ⟨areaIndex (0,2,3),true,(458159/1000000)⟩, ⟨areaIndex (0,1,3),false,(541893/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(716441/1000000)⟩, ⟨areaIndex (1,4,8),true,(23937/200000)⟩, ⟨areaIndex (0,4,8),true,(135629/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[8, 126, 136, 19, 6, 128],⟨areaIndex (3,4,7),true,(221559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[103, 0, 6, 127, 31, 122],⟨areaIndex (2,3,7),true,(53091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 1, 5, 0, 6, 15],⟨areaIndex (2,5,7),true,(153547/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[4, 17, 0, 1, 3, 16],⟨areaIndex (2,4,7),false,(203489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,3, true⟩,[0, 112, 19, 121, 11, 13, 140],⟨areaIndex (0,3,8),false,(263061/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(263061/1000000)⟩, ⟨areaIndex (2,4,7),false,(203489/500000)⟩, ⟨areaIndex (2,5,7),true,(153547/500000)⟩,
   ⟨areaIndex (2,3,7),true,(53091/500000)⟩, ⟨areaIndex (3,4,7),true,(221559/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 17) (u := 0)
    (index := areaIndex (0,3,8)) (low := (13191/50000))
    (high := (263061/1000000)) hb9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmmmStage1
