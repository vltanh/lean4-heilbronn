module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((100411/500000),(104701/200000)), ((145433/1000000),(18341/62500)), ((93/250),(869359/1000000)), ((108827/250000),(209981/250000)), ((145433/1000000),(18341/62500)), ((258803/500000),(209981/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((446847/1000000),(720909/1000000)), ((112979/500000),(543153/1000000)), ((320843/1000000),(69809/100000)), ((552709/1000000),(431229/500000)), ((741601/1000000),(1)), ((25683/200000),(672723/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (4,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(649395589927/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(780416831941/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(146147904017/250000000000)⟩,
   ⟨areaIndex (2,3,4),false,(204574765227/250000000000)⟩, ⟨areaIndex (1,4,5),false,(18341/62500)⟩, ⟨areaIndex (1,3,8),false,(330335384703/500000000000)⟩,
   ⟨areaIndex (1,3,4),false,(854567/1000000)⟩, ⟨areaIndex (0,1,9),false,(17727934919/31250000000)⟩, ⟨areaIndex (0,1,4),false,(18341/62500)⟩,
   ⟨areaIndex (0,1,3),false,(38522503379/62500000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(89629/200000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(44159/62500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(309580251087/1000000000000)⟩,
   ⟨areaIndex (0,4,7),true,(207154537777/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(23977496621/62500000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(50678208533/200000000000)⟩,
   ⟨areaIndex (0,1,7),true,(46696156061/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(145433/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (649395589927/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (780416831941/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (146147904017/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (204574765227/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (18341/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (330335384703/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (854567/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (17727934919/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (18341/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (38522503379/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (89629/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (44159/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (309580251087/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (207154537777/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (23977496621/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (50678208533/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (46696156061/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (145433/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 7 2 3 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 4 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 0 1 3 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 8 1 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 8 0 1 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 9 2 3 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 1 2 3 4

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,1,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(2,7,8)]), ((-1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (1,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,3,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (3,4,9) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 7 2 3 4 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 7 3 4 8 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 3 8 0 2 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,3,4,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,4,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,4,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,4,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[42, 38, 28],⟨areaIndex (0,1,3),true,(8731/31250)⟩⟩, .regular ⟨.polynomial 1,[4, 24, 16],⟨areaIndex (2,4,8),false,(4463/10000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 39, 45, 43, 10],⟨areaIndex (0,2,5),true,(4391/40000)⟩⟩, .regular ⟨.polynomial 3,[48, 32, 47, 36, 12],⟨areaIndex (1,2,4),true,(128551/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 26, 34, 28, 5],⟨areaIndex (1,2,3),true,(98021/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 21, 33, 29, 11],⟨areaIndex (2,3,7),true,(107527/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 20, 35, 28, 9],⟨areaIndex (1,3,9),true,(113719/1000000)⟩⟩, .regular ⟨.polynomial 7,[46, 17, 42, 22, 7],⟨areaIndex (0,4,8),true,(24819/250000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 18, 34, 23, 8],⟨areaIndex (1,4,8),true,(165363/1000000)⟩⟩, .regular ⟨.polynomial 9,[33, 19, 30, 24, 9],⟨areaIndex (2,4,8),true,(139343/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 20, 28, 25, 8],⟨areaIndex (3,8,9),true,(29069/250000)⟩⟩, .regular ⟨.polynomial 11,[35, 45, 25, 51, 33, 47, 12],⟨areaIndex (0,3,7),true,(28127/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(28127/200000)⟩, ⟨areaIndex (3,8,9),true,(29069/250000)⟩, ⟨areaIndex (2,4,8),true,(139343/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(165363/1000000)⟩, ⟨areaIndex (0,4,8),true,(24819/250000)⟩, ⟨areaIndex (1,3,9),true,(113719/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(107527/1000000)⟩, ⟨areaIndex (1,2,3),true,(98021/1000000)⟩, ⟨areaIndex (1,2,4),true,(128551/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4391/40000)⟩, ⟨areaIndex (2,4,8),false,(4463/10000)⟩, ⟨areaIndex (0,1,3),true,(8731/31250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 5, 46, 41, 47, 40, 21],⟨areaIndex (4,7,9),true,(95769/500000)⟩⟩, .regular ⟨.polynomial 13,[24, 8, 33, 42, 3, 41, 18],⟨areaIndex (2,4,7),true,(13287/100000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 0, 42, 55, 2, 10, 17],⟨areaIndex (0,1,7),true,(1504/15625)⟩⟩, .regular ⟨.polynomial 15,[44, 35, 31, 46, 43, 5, 17],⟨areaIndex (1,4,7),true,(178953/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[60, 29, 53, 43, 59, 31, 20],⟨areaIndex (0,3,8),true,(163981/1000000)⟩⟩, .regular ⟨.polynomial 17,[11, 27, 37, 31, 40, 4, 18],⟨areaIndex (3,7,8),true,(14317/125000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 29, 47, 38, 14, 0, 21],⟨areaIndex (1,7,8),true,(13679/125000)⟩⟩, .regular ⟨.polynomial 19,[4, 7, 47],⟨areaIndex (0,1,3),true,(329891/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[48, 1, 2],⟨areaIndex (1,3,8),true,(39621/125000)⟩⟩, .regular ⟨.polynomial 21,[15, 41, 3],⟨areaIndex (2,3,8),true,(315063/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 41, 9],⟨areaIndex (2,4,9),true,(6522/15625)⟩⟩, .regular ⟨.polynomial 23,[38, 12, 33],⟨areaIndex (3,4,9),true,(75569/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(75569/250000)⟩, ⟨areaIndex (2,4,9),true,(6522/15625)⟩, ⟨areaIndex (2,3,8),true,(315063/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(39621/125000)⟩, ⟨areaIndex (0,1,3),true,(329891/1000000)⟩, ⟨areaIndex (1,7,8),true,(13679/125000)⟩,
   ⟨areaIndex (3,7,8),true,(14317/125000)⟩, ⟨areaIndex (0,3,8),true,(163981/1000000)⟩, ⟨areaIndex (1,4,7),true,(178953/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(1504/15625)⟩, ⟨areaIndex (2,4,7),true,(13287/100000)⟩, ⟨areaIndex (4,7,9),true,(95769/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[48],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[32, 50, 59, 10, 64, 54, 1],⟨areaIndex (3,4,7),true,(5967/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[33, 51, 60, 11, 9, 5, 15],⟨areaIndex (3,7,8),true,(156997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[34, 52, 61, 12, 19, 18, 37],⟨areaIndex (4,7,8),true,(105891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[34, 2, 12, 56, 34],⟨areaIndex (1,4,7),false,(379679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[35, 3, 13, 57, 24, 53],⟨areaIndex (2,3,7),true,(119329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,4, false⟩,[36, 4, 14, 58, 26, 33],⟨areaIndex (2,4,7),false,(306119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[37, 5, 15, 59, 61, 53, 8],⟨areaIndex (2,7,9),true,(8019/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[35, 6, 18, 2, 35],⟨areaIndex (3,4,7),false,(566101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[36, 48, 23, 11, 78, 13, 77],⟨areaIndex (0,1,8),true,(76763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[37, 49, 24, 12, 56, 10],⟨areaIndex (3,8,9),true,(15869/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[37, 8, 55, 5, 80, 15, 1],⟨areaIndex (0,1,7),true,(447/3125)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(447/3125)⟩, ⟨areaIndex (3,8,9),true,(15869/125000)⟩, ⟨areaIndex (0,1,8),true,(76763/500000)⟩,
   ⟨areaIndex (3,4,7),false,(566101/1000000)⟩, ⟨areaIndex (2,7,9),true,(8019/62500)⟩, ⟨areaIndex (2,4,7),false,(306119/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(119329/1000000)⟩, ⟨areaIndex (1,4,7),false,(379679/1000000)⟩, ⟨areaIndex (4,7,8),true,(105891/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(156997/1000000)⟩, ⟨areaIndex (3,4,7),true,(5967/15625)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[38, 9, 56, 6, 32, 65, 27],⟨areaIndex (1,4,7),true,(45603/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[39, 10, 57, 7, 61, 27],⟨areaIndex (2,4,7),true,(4339/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 10, 11, 53, 67, 1],⟨areaIndex (1,4,8),true,(169619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,4, true⟩,[39, 49, 4, 54, 63, 16],⟨areaIndex (2,4,8),true,(39791/250000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 12],⟨areaIndex (1,3,4),true,(722173/1000000)⟩⟩, .regular ⟨.polynomial 26,[61, 13],⟨areaIndex (2,3,4),true,(705741/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[48, 70, 5],⟨areaIndex (3,4,7),false,(33347/62500)⟩⟩, .regular ⟨.polynomial 28,[49, 4, 58],⟨areaIndex (1,3,8),false,(147987/250000)⟩⟩,
   .regular ⟨.polynomial 1,[47, 4, 59],⟨areaIndex (2,3,8),false,(70767/125000)⟩⟩, .regular ⟨.polynomial 29,[15, 65, 18],⟨areaIndex (2,3,8),true,(184663/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 14, 33],⟨areaIndex (2,4,9),true,(45869/100000)⟩⟩, .regular ⟨.polynomial 31,[62, 12, 57],⟨areaIndex (3,4,9),true,(39119/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(39119/125000)⟩, ⟨areaIndex (2,4,9),true,(45869/100000)⟩, ⟨areaIndex (2,3,8),true,(184663/500000)⟩,
   ⟨areaIndex (2,3,8),false,(70767/125000)⟩, ⟨areaIndex (1,3,8),false,(147987/250000)⟩, ⟨areaIndex (3,4,7),false,(33347/62500)⟩,
   ⟨areaIndex (2,3,4),true,(705741/1000000)⟩, ⟨areaIndex (1,3,4),true,(722173/1000000)⟩, ⟨areaIndex (2,4,8),true,(39791/250000)⟩,
   ⟨areaIndex (1,4,8),true,(169619/1000000)⟩, ⟨areaIndex (2,4,7),true,(4339/31250)⟩, ⟨areaIndex (1,4,7),true,(45603/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[93, 7, 92, 43, 57],⟨areaIndex (1,2,4),true,(66047/500000)⟩⟩, .regular ⟨.polynomial 4,[0, 71, 79, 7, 50],⟨areaIndex (1,2,3),true,(49921/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 70, 20, 10, 5],⟨areaIndex (2,4,7),true,(149481/1000000)⟩⟩, .regular ⟨.polynomial 33,[92, 68, 88, 9, 26],⟨areaIndex (0,3,4),true,(222761/500000)⟩⟩,
   .regular ⟨.polynomial 34,[93, 64, 89, 12, 27],⟨areaIndex (0,4,8),true,(15673/125000)⟩⟩, .regular ⟨.polynomial 35,[12, 25, 16, 68, 10],⟨areaIndex (1,4,8),true,(183069/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 64, 7, 69, 54],⟨areaIndex (2,4,8),true,(83379/500000)⟩⟩, .regular ⟨.polynomial 36,[87, 29, 83, 4, 26],⟨areaIndex (2,3,7),true,(26031/200000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 28, 76, 30, 25],⟨areaIndex (3,7,8),true,(161041/1000000)⟩⟩, .regular ⟨.polynomial 13,[29, 7, 77, 16, 2, 85, 13],⟨areaIndex (2,4,7),true,(78759/500000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 90, 11, 86, 80, 21, 61],⟨areaIndex (1,7,9),true,(113611/1000000)⟩⟩, .regular ⟨.polynomial 39,[74, 27, 69, 3, 11, 79, 28],⟨areaIndex (3,8,9),true,(43399/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(43399/250000)⟩, ⟨areaIndex (1,7,9),true,(113611/1000000)⟩, ⟨areaIndex (2,4,7),true,(78759/500000)⟩,
   ⟨areaIndex (3,7,8),true,(161041/1000000)⟩, ⟨areaIndex (2,3,7),true,(26031/200000)⟩, ⟨areaIndex (2,4,8),true,(83379/500000)⟩,
   ⟨areaIndex (1,4,8),true,(183069/1000000)⟩, ⟨areaIndex (0,4,8),true,(15673/125000)⟩, ⟨areaIndex (0,3,4),true,(222761/500000)⟩,
   ⟨areaIndex (2,4,7),true,(149481/1000000)⟩, ⟨areaIndex (1,2,3),true,(49921/500000)⟩, ⟨areaIndex (1,2,4),true,(66047/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[101, 73, 97, 14, 57, 75, 35],⟨areaIndex (0,3,8),true,(11131/50000)⟩⟩, .regular ⟨.polynomial 18,[11, 33, 20, 81, 12, 4, 64],⟨areaIndex (1,7,8),true,(120991/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[90, 0, 5],⟨areaIndex (1,3,8),true,(46879/125000)⟩⟩, .regular ⟨.polynomial 41,[66, 7, 5],⟨areaIndex (3,4,7),false,(530627/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[67, 9, 79],⟨areaIndex (2,3,8),false,(279271/500000)⟩⟩, .regular ⟨.polynomial 23,[80, 5, 75],⟨areaIndex (3,4,9),true,(89899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[73, 7, 100, 30, 14, 25, 0],⟨areaIndex (3,4,7),true,(436243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[74, 8, 101, 31, 6, 4, 7],⟨areaIndex (3,7,8),true,(54109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[75, 9, 102, 32, 15, 14, 78],⟨areaIndex (4,7,8),true,(114251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[75, 2, 32, 97, 75],⟨areaIndex (1,4,7),false,(81331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,4, false⟩,[76, 3, 33, 98, 21, 73],⟨areaIndex (2,4,7),false,(122043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[74, 4, 13, 15, 74],⟨areaIndex (2,3,7),false,(224539/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(224539/1000000)⟩, ⟨areaIndex (2,4,7),false,(122043/500000)⟩, ⟨areaIndex (1,4,7),false,(81331/250000)⟩,
   ⟨areaIndex (4,7,8),true,(114251/1000000)⟩, ⟨areaIndex (3,7,8),true,(54109/250000)⟩, ⟨areaIndex (3,4,7),true,(436243/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(89899/250000)⟩, ⟨areaIndex (2,3,8),false,(279271/500000)⟩, ⟨areaIndex (3,4,7),false,(530627/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(46879/125000)⟩, ⟨areaIndex (1,7,8),true,(120991/1000000)⟩, ⟨areaIndex (0,3,8),true,(11131/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[7, 4, 92, 16, 23, 31, 18],⟨areaIndex (1,4,7),true,(242223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, true⟩,[9, 4, 5, 88, 76, 1],⟨areaIndex (2,3,8),false,(134511/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[10, 5, 6, 89, 32, 16],⟨areaIndex (2,4,8),true,(89781/500000)⟩⟩, .regular ⟨.polynomial 27,[81, 103, 2],⟨areaIndex (3,4,7),false,(32459/62500)⟩⟩,
   .regular ⟨.polynomial 43,[20, 18, 9],⟨areaIndex (2,3,4),true,(180979/250000)⟩⟩, .regular ⟨.polynomial 44,[1, 92, 8],⟨areaIndex (3,7,8),false,(312093/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 98, 22, 3, 4],⟨areaIndex (2,4,7),true,(42141/250000)⟩⟩, .regular ⟨.polynomial 36,[111, 12, 107, 0, 9],⟨areaIndex (2,3,7),true,(34579/200000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 11, 100, 13, 2],⟨areaIndex (2,4,7),true,(24161/125000)⟩⟩, .regular ⟨.polynomial 37,[1, 12, 101, 14, 10],⟨areaIndex (3,7,8),true,(123571/500000)⟩⟩,
   .regular ⟨.polynomial 41,[85, 2, 1],⟨areaIndex (3,4,7),false,(452117/1000000)⟩⟩, .regular ⟨.polynomial 45,[98, 1, 14],⟨areaIndex (3,4,7),true,(454393/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(454393/1000000)⟩, ⟨areaIndex (3,4,7),false,(452117/1000000)⟩, ⟨areaIndex (3,7,8),true,(123571/500000)⟩,
   ⟨areaIndex (2,4,7),true,(24161/125000)⟩, ⟨areaIndex (2,3,7),true,(34579/200000)⟩, ⟨areaIndex (2,4,7),true,(42141/250000)⟩,
   ⟨areaIndex (3,7,8),false,(312093/1000000)⟩, ⟨areaIndex (2,3,4),true,(180979/250000)⟩, ⟨areaIndex (3,4,7),false,(32459/62500)⟩,
   ⟨areaIndex (2,4,8),true,(89781/500000)⟩, ⟨areaIndex (2,3,8),false,(134511/250000)⟩, ⟨areaIndex (1,4,7),true,(242223/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (3,4,7)) (low := (454393/1000000))
    (high := (452117/1000000)) hb7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmpmStage0
