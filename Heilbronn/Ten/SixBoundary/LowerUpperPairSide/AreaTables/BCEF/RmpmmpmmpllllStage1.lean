module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllllStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((26153/200000),(165041/500000)), ((138043/1000000),(226651/1000000)), ((125333/200000),(422577/500000)), ((642499/1000000),(160893/200000)), ((138043/1000000),(226651/1000000)), ((660511/1000000),(160893/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((52829/100000),(673299/1000000)), ((223879/1000000),(391661/1000000)), ((160311/250000),(352143/500000)), ((291223/500000),(142293/200000)), ((808959/1000000),(1)), ((65491/500000),(680741/2000000))]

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
  [⟨areaIndex (2,5,8),false,(50829359199/100000000000)⟩, ⟨areaIndex (2,4,8),false,(42525845123/100000000000)⟩, ⟨areaIndex (2,3,8),false,(13710298377/50000000000)⟩,
   ⟨areaIndex (2,3,5),false,(160893/200000)⟩, ⟨areaIndex (2,3,4),false,(76641429723/100000000000)⟩, ⟨areaIndex (1,4,8),false,(566243/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(160893/200000)⟩, ⟨areaIndex (1,3,4),false,(861957/1000000)⟩, ⟨areaIndex (1,2,8),false,(100616945523/200000000000)⟩,
   ⟨areaIndex (1,2,4),false,(707111/1000000)⟩, ⟨areaIndex (1,2,3),false,(113769210123/200000000000)⟩, ⟨areaIndex (0,5,8),false,(2372387391/5000000000)⟩,
   ⟨areaIndex (0,3,5),false,(6737/10000)⟩, ⟨areaIndex (0,3,4),false,(399296851719/500000000000)⟩, ⟨areaIndex (0,2,8),false,(58287688659/100000000000)⟩,
   ⟨areaIndex (0,2,5),false,(2846901249/5000000000)⟩, ⟨areaIndex (0,1,4),false,(226651/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(39107/200000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(164109054267/500000000000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(23358570277/100000000000)⟩, ⟨areaIndex (2,3,8),true,(31000819929/200000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(301639/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(138043/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(164107140547/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(773349/1000000)⟩, ⟨areaIndex (0,4,8),true,(343140059659/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(562398618667/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(14676197821/40000000000)⟩,
   ⟨areaIndex (0,2,4),true,(116344918249/250000000000)⟩, ⟨areaIndex (0,2,3),true,(45145078711/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(138043/1000000)⟩, ⟨areaIndex (0,1,3),true,(100703148281/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (50829359199/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (42525845123/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (13710298377/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (160893/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (76641429723/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (566243/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (160893/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (861957/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (100616945523/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (707111/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (113769210123/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (2372387391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (6737/10000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (399296851719/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (58287688659/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (2846901249/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (226651/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (39107/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (164109054267/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (23358570277/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (31000819929/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,7) false true
      [((1),[4, 9]), ((-1),[1, 9]), ((-1),[8]), ((1),[1])] (301639/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (138043/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (164107140547/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (773349/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (343140059659/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (562398618667/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (14676197821/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (116344918249/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (45145078711/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (138043/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (100703148281/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,8) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 1 2 3 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 4 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 4 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 8 0 1 3 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,4,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,3,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (3,4,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 4 1 2 3 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 4 0 3 5 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 4 1 3 7 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 3 8 0 1 5 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,2,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,3,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,3,4,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (3,5,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨3,4,5,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,3,5,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 23, 20],⟨areaIndex (4,7,8),false,(239259/1000000)⟩⟩, .regular ⟨.polynomial 1,[45, 36, 42, 40, 17],⟨areaIndex (0,2,5),true,(45823/200000)⟩⟩,
   .regular ⟨.polynomial 2,[41, 22, 40, 25, 3],⟨areaIndex (0,2,7),true,(45503/250000)⟩⟩, .regular ⟨.polynomial 3,[30, 23, 28, 26, 4],⟨areaIndex (2,3,7),true,(185669/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[28, 24, 27, 25, 5],⟨areaIndex (2,5,7),true,(122861/1000000)⟩⟩, .regular ⟨.polynomial 5,[48, 23, 41, 37, 17],⟨areaIndex (1,3,8),true,(59209/500000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 24, 42, 32, 18],⟨areaIndex (2,3,8),true,(79061/500000)⟩⟩, .regular ⟨.polynomial 7,[40, 3, 38, 34, 17],⟨areaIndex (3,4,7),true,(365879/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 26, 1, 27, 11],⟨areaIndex (3,4,8),true,(118663/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 29, 37, 32, 8],⟨areaIndex (1,2,7),true,(38349/250000)⟩⟩,
   .regular ⟨.polynomial 10,[48, 28, 46, 31, 12],⟨areaIndex (0,5,8),true,(117879/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 55, 34, 54, 7, 53, 15],⟨areaIndex (0,1,7),true,(51139/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(51139/500000)⟩, ⟨areaIndex (0,5,8),true,(117879/500000)⟩, ⟨areaIndex (1,2,7),true,(38349/250000)⟩,
   ⟨areaIndex (3,4,8),true,(118663/1000000)⟩, ⟨areaIndex (3,4,7),true,(365879/1000000)⟩, ⟨areaIndex (2,3,8),true,(79061/500000)⟩,
   ⟨areaIndex (1,3,8),true,(59209/500000)⟩, ⟨areaIndex (2,5,7),true,(122861/1000000)⟩, ⟨areaIndex (2,3,7),true,(185669/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(45503/250000)⟩, ⟨areaIndex (0,2,5),true,(45823/200000)⟩, ⟨areaIndex (4,7,8),false,(239259/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 6, 32, 45, 34, 43, 22],⟨areaIndex (4,7,8),true,(191407/1000000)⟩⟩, .regular ⟨.polynomial 12,[36, 7, 33, 46, 35, 44, 12],⟨areaIndex (1,2,3),true,(455077/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 8, 34, 46, 35, 45, 24],⟨areaIndex (5,7,8),true,(37311/200000)⟩⟩, .regular ⟨.polynomial 14,[34, 5, 45, 11, 47, 38, 22],⟨areaIndex (2,5,7),true,(135357/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[59, 3, 47, 50, 4, 7, 21],⟨areaIndex (0,3,7),true,(9117/62500)⟩⟩, .regular ⟨.polynomial 16,[14, 0, 13],⟨areaIndex (0,2,3),true,(513553/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[54, 7, 36],⟨areaIndex (0,3,5),true,(210879/500000)⟩⟩, .regular ⟨.polynomial 18,[23, 15, 42],⟨areaIndex (3,4,7),false,(243873/500000)⟩⟩,
   .regular ⟨.polynomial 19,[43, 40, 7],⟨areaIndex (2,4,8),true,(377407/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 41, 6],⟨areaIndex (2,5,8),true,(6483/15625)⟩⟩,
   .regular ⟨.polynomial 21,[13, 39, 9],⟨areaIndex (3,4,7),true,(40307/100000)⟩⟩, .regular ⟨.polynomial 21,[3, 40, 10],⟨areaIndex (3,4,8),false,(203339/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(203339/1000000)⟩, ⟨areaIndex (3,4,7),true,(40307/100000)⟩, ⟨areaIndex (2,5,8),true,(6483/15625)⟩,
   ⟨areaIndex (2,4,8),true,(377407/1000000)⟩, ⟨areaIndex (3,4,7),false,(243873/500000)⟩, ⟨areaIndex (0,3,5),true,(210879/500000)⟩,
   ⟨areaIndex (0,2,3),true,(513553/1000000)⟩, ⟨areaIndex (0,3,7),true,(9117/62500)⟩, ⟨areaIndex (2,5,7),true,(135357/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(37311/200000)⟩, ⟨areaIndex (1,2,3),true,(455077/1000000)⟩, ⟨areaIndex (4,7,8),true,(191407/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[42, 41, 9],⟨areaIndex (3,5,7),true,(74511/200000)⟩⟩, .regular ⟨.polynomial 23,[11],⟨areaIndex (1,2,5),true,(455077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[39, 17, 60, 62, 14, 57, 55],⟨areaIndex (1,7,8),true,(4747/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[39, 45, 16, 63, 9, 53],⟨areaIndex (2,3,8),true,(33339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[32, 5, 51, 24, 72, 71, 70],⟨areaIndex (0,1,7),true,(58533/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[33, 6, 52, 25, 3, 61, 59],⟨areaIndex (1,5,7),true,(367679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[34, 7, 53, 26, 56, 54],⟨areaIndex (2,5,7),true,(88/625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[35, 22, 10, 3, 70, 68],⟨areaIndex (0,4,8),true,(348997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[36, 23, 11, 4, 30, 13, 67],⟨areaIndex (0,5,8),true,(55193/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[37, 24, 12, 5, 7, 65, 63],⟨areaIndex (1,5,8),true,(221199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[38, 25, 13, 6, 37, 53],⟨areaIndex (3,5,8),false,(190821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[38, 10, 4, 31, 21, 9],⟨areaIndex (1,2,7),true,(184679/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(184679/1000000)⟩, ⟨areaIndex (3,5,8),false,(190821/1000000)⟩, ⟨areaIndex (1,5,8),true,(221199/500000)⟩,
   ⟨areaIndex (0,5,8),true,(55193/200000)⟩, ⟨areaIndex (0,4,8),true,(348997/1000000)⟩, ⟨areaIndex (2,5,7),true,(88/625)⟩,
   ⟨areaIndex (1,5,7),true,(367679/1000000)⟩, ⟨areaIndex (0,1,7),true,(58533/500000)⟩, ⟨areaIndex (2,3,8),true,(33339/200000)⟩,
   ⟨areaIndex (1,7,8),true,(4747/40000)⟩, ⟨areaIndex (1,2,5),true,(455077/1000000)⟩, ⟨areaIndex (3,5,7),true,(74511/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[39, 54, 14, 8, 63, 55],⟨areaIndex (3,4,8),true,(60373/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[38, 24, 57, 60, 64, 9],⟨areaIndex (2,3,7),true,(7529/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,5, true⟩,[39, 25, 58, 61, 62, 16],⟨areaIndex (2,5,7),true,(7091/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[40, 26, 59, 62, 43, 15],⟨areaIndex (3,4,7),false,(118917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[41, 27, 60, 63, 43, 59, 5],⟨areaIndex (3,5,7),false,(451577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[41, 26, 61, 2, 56, 52],⟨areaIndex (0,5,7),false,(17549/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[42, 27, 62, 3, 51, 72, 47],⟨areaIndex (1,4,7),false,(256587/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[3, 30, 60, 6, 70, 5],⟨areaIndex (2,3,8),true,(183467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, false⟩,[3, 29, 61, 62, 63, 21],⟨areaIndex (3,4,8),true,(123279/1000000)⟩⟩, .regular ⟨.polynomial 24,[81, 13, 0],⟨areaIndex (0,3,4),true,(141319/250000)⟩⟩,
   .regular ⟨.polynomial 25,[82, 13, 64],⟨areaIndex (0,3,5),true,(92393/200000)⟩⟩, .regular ⟨.polynomial 26,[11, 78, 9],⟨areaIndex (1,2,3),true,(29119/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(29119/62500)⟩, ⟨areaIndex (0,3,5),true,(92393/200000)⟩, ⟨areaIndex (0,3,4),true,(141319/250000)⟩,
   ⟨areaIndex (3,4,8),true,(123279/1000000)⟩, ⟨areaIndex (2,3,8),true,(183467/1000000)⟩, ⟨areaIndex (1,4,7),false,(256587/500000)⟩,
   ⟨areaIndex (0,5,7),false,(17549/40000)⟩, ⟨areaIndex (3,5,7),false,(451577/1000000)⟩, ⟨areaIndex (3,4,7),false,(118917/250000)⟩,
   ⟨areaIndex (2,5,7),true,(7091/50000)⟩, ⟨areaIndex (2,3,7),true,(7529/40000)⟩, ⟨areaIndex (3,4,8),true,(60373/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[12, 21, 68],⟨areaIndex (1,2,8),true,(198177/500000)⟩⟩, .regular ⟨.polynomial 28,[11, 10, 24],⟨areaIndex (2,3,5),true,(3513/5000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 70, 35],⟨areaIndex (2,5,8),true,(3371/8000)⟩⟩, .regular ⟨.polynomial 30,[6, 68, 38],⟨areaIndex (3,4,7),true,(203843/500000)⟩⟩,
   .regular ⟨.polynomial 31,[94, 83, 23, 85, 9],⟨areaIndex (0,1,3),true,(100717/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 77, 27, 80, 56],⟨areaIndex (1,2,4),true,(131967/250000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 74, 5, 77, 55],⟨areaIndex (1,2,7),true,(101059/500000)⟩⟩, .regular ⟨.polynomial 4,[79, 75, 78, 4, 56],⟨areaIndex (2,5,7),true,(143233/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 11, 92, 89, 69],⟨areaIndex (1,3,8),true,(24231/200000)⟩⟩, .regular ⟨.polynomial 8,[84, 75, 13, 76, 60],⟨areaIndex (3,4,8),true,(124823/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[81, 75, 78, 6, 57],⟨areaIndex (2,3,7),true,(24327/125000)⟩⟩, .regular ⟨.polynomial 36,[38, 76, 79, 1, 58],⟨areaIndex (2,3,8),true,(12201/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(12201/62500)⟩, ⟨areaIndex (2,3,7),true,(24327/125000)⟩, ⟨areaIndex (3,4,8),true,(124823/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(24231/200000)⟩, ⟨areaIndex (2,5,7),true,(143233/1000000)⟩, ⟨areaIndex (1,2,7),true,(101059/500000)⟩,
   ⟨areaIndex (1,2,4),true,(131967/250000)⟩, ⟨areaIndex (0,1,3),true,(100717/500000)⟩, ⟨areaIndex (3,4,7),true,(203843/500000)⟩,
   ⟨areaIndex (2,5,8),true,(3371/8000)⟩, ⟨areaIndex (2,3,5),true,(3513/5000)⟩, ⟨areaIndex (1,2,8),true,(198177/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[12, 95, 10, 102, 34, 14, 66],⟨areaIndex (0,2,4),true,(247097/500000)⟩⟩, .regular ⟨.polynomial 12,[84, 4, 81, 94, 40, 92, 71],⟨areaIndex (4,7,8),true,(207943/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[85, 5, 82, 95, 41, 93, 61],⟨areaIndex (1,2,3),true,(494391/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 6, 83, 95, 12, 94, 73],⟨areaIndex (5,7,8),true,(41343/200000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 43, 82, 3, 100, 88, 68],⟨areaIndex (0,5,8),true,(157899/500000)⟩⟩, .regular ⟨.polynomial 39,[96, 44, 82, 11, 8, 88, 69],⟨areaIndex (1,7,8),true,(124551/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[85, 11, 96, 7, 98, 89, 73],⟨areaIndex (2,5,7),true,(147843/1000000)⟩⟩, .regular ⟨.polynomial 40,[108, 84, 37, 103, 38, 85, 25],⟨areaIndex (1,3,8),true,(122469/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 2, 88],⟨areaIndex (1,2,8),true,(419669/1000000)⟩⟩, .regular ⟨.polynomial 42,[1, 35, 87],⟨areaIndex (1,3,5),true,(657867/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 49, 12],⟨areaIndex (2,3,4),true,(348723/500000)⟩⟩, .regular ⟨.polynomial 19,[72, 91, 9],⟨areaIndex (2,4,7),false,(31079/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(31079/250000)⟩, ⟨areaIndex (2,3,4),true,(348723/500000)⟩, ⟨areaIndex (1,3,5),true,(657867/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(419669/1000000)⟩, ⟨areaIndex (1,3,8),true,(122469/1000000)⟩, ⟨areaIndex (2,5,7),true,(147843/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(124551/1000000)⟩, ⟨areaIndex (0,5,8),true,(157899/500000)⟩, ⟨areaIndex (5,7,8),true,(41343/200000)⟩,
   ⟨areaIndex (1,2,3),true,(494391/1000000)⟩, ⟨areaIndex (4,7,8),true,(207943/1000000)⟩, ⟨areaIndex (0,2,4),true,(247097/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[95, 92, 10],⟨areaIndex (2,4,8),true,(393943/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 93, 9],⟨areaIndex (2,5,8),true,(223779/500000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 91, 12],⟨areaIndex (3,4,7),true,(212883/500000)⟩⟩, .regular ⟨.polynomial 21,[35, 92, 13],⟨areaIndex (3,4,8),false,(6989/40000)⟩⟩,
   .regular ⟨.polynomial 22,[94, 93, 12],⟨areaIndex (3,5,7),true,(78543/200000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (1,2,5),true,(494391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[90, 96, 13, 114, 49, 109, 48],⟨areaIndex (1,7,8),true,(134239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[89, 20, 110, 24, 109, 103, 98],⟨areaIndex (4,5,7),true,(17409/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[88, 100, 1, 25, 2, 80],⟨areaIndex (2,5,7),false,(187309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[85, 23, 8, 21, 125, 28, 123],⟨areaIndex (0,1,8),true,(10013/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[86, 24, 9, 22, 4, 12, 112],⟨areaIndex (1,5,8),true,(463273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[87, 25, 10, 23, 86, 102],⟨areaIndex (3,5,8),false,(136251/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(136251/1000000)⟩, ⟨areaIndex (1,5,8),true,(463273/1000000)⟩, ⟨areaIndex (0,1,8),true,(10013/62500)⟩,
   ⟨areaIndex (2,5,7),false,(187309/1000000)⟩, ⟨areaIndex (4,5,7),true,(17409/100000)⟩, ⟨areaIndex (1,7,8),true,(134239/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(494391/1000000)⟩, ⟨areaIndex (3,5,7),true,(78543/200000)⟩, ⟨areaIndex (3,4,8),false,(6989/40000)⟩,
   ⟨areaIndex (3,4,7),true,(212883/500000)⟩, ⟨areaIndex (2,5,8),true,(223779/500000)⟩, ⟨areaIndex (2,4,8),true,(393943/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[87, 102, 10, 24, 13, 103],⟨areaIndex (3,4,8),true,(128077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,5, true⟩,[86, 23, 105, 108, 109, 11],⟨areaIndex (2,5,7),true,(148959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[87, 24, 106, 109, 90, 10],⟨areaIndex (3,4,7),false,(46941/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[88, 25, 107, 110, 90, 106, 3],⟨areaIndex (3,5,7),false,(439643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[88, 24, 108, 2, 10, 19],⟨areaIndex (1,2,7),true,(213443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,5,7, false⟩,[2, 27, 106, 4, 12, 9],⟨areaIndex (5,7,8),true,(104229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[2, 0, 107, 108, 94, 114, 18],⟨areaIndex (2,4,8),false,(419053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[3, 1, 108, 109, 94, 10],⟨areaIndex (2,5,8),false,(503743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, false⟩,[4, 2, 109, 110, 111, 17],⟨areaIndex (3,4,8),true,(131427/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 14, 113],⟨areaIndex (1,2,8),true,(220341/500000)⟩⟩,
   .regular ⟨.polynomial 44,[26, 11, 112],⟨areaIndex (1,3,5),true,(339371/500000)⟩⟩, .regular ⟨.polynomial 45,[35, 22, 2],⟨areaIndex (2,3,4),true,(360293/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(360293/500000)⟩, ⟨areaIndex (1,3,5),true,(339371/500000)⟩, ⟨areaIndex (1,2,8),true,(220341/500000)⟩,
   ⟨areaIndex (3,4,8),true,(131427/1000000)⟩, ⟨areaIndex (2,5,8),false,(503743/1000000)⟩, ⟨areaIndex (2,4,8),false,(419053/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(104229/500000)⟩, ⟨areaIndex (1,2,7),true,(213443/1000000)⟩, ⟨areaIndex (3,5,7),false,(439643/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(46941/100000)⟩, ⟨areaIndex (2,5,7),true,(148959/1000000)⟩, ⟨areaIndex (3,4,8),true,(128077/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 0,[5, 119, 116],⟨areaIndex (4,7,8),false,(233053/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 114, 35],⟨areaIndex (3,4,7),true,(43237/100000)⟩⟩,
   .regular ⟨.polynomial 46,[116, 115, 8],⟨areaIndex (3,5,7),true,(197229/500000)⟩⟩, .regular ⟨.polynomial 47,[21, 26, 5, 123, 7],⟨areaIndex (1,2,4),true,(590973/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 120, 6, 123, 9],⟨areaIndex (1,2,7),true,(114477/500000)⟩⟩, .regular ⟨.polynomial 3,[5, 121, 41, 124, 10],⟨areaIndex (2,3,7),true,(101621/500000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 119, 0, 9, 15],⟨areaIndex (2,3,8),true,(199667/1000000)⟩⟩, .regular ⟨.polynomial 49,[122, 120, 5, 121, 15],⟨areaIndex (3,4,8),true,(16603/125000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 123, 134, 8, 111],⟨areaIndex (2,4,5),true,(31183/125000)⟩⟩, .regular ⟨.polynomial 35,[128, 122, 125, 7, 8],⟨areaIndex (2,3,7),true,(209649/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[24, 3, 142, 12, 120],⟨areaIndex (1,3,8),true,(15649/125000)⟩⟩, .regular ⟨.polynomial 36,[34, 124, 127, 3, 10],⟨areaIndex (2,3,8),true,(105103/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(105103/500000)⟩, ⟨areaIndex (1,3,8),true,(15649/125000)⟩, ⟨areaIndex (2,3,7),true,(209649/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(31183/125000)⟩, ⟨areaIndex (3,4,8),true,(16603/125000)⟩, ⟨areaIndex (2,3,8),true,(199667/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(101621/500000)⟩, ⟨areaIndex (1,2,7),true,(114477/500000)⟩, ⟨areaIndex (1,2,4),true,(590973/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(197229/500000)⟩, ⟨areaIndex (3,4,7),true,(43237/100000)⟩, ⟨areaIndex (4,7,8),false,(233053/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 12,[131, 1, 128, 141, 35, 139, 118],⟨areaIndex (4,7,8),true,(105653/500000)⟩⟩, .regular ⟨.polynomial 14,[128, 8, 139, 3, 14, 132, 116],⟨areaIndex (2,5,7),true,(31749/200000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 0, 11],⟨areaIndex (2,3,5),true,(190713/250000)⟩⟩, .regular ⟨.polynomial 19,[134, 131, 2],⟨areaIndex (2,4,8),true,(198653/500000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 129, 3],⟨areaIndex (3,4,7),true,(43713/100000)⟩⟩, .regular ⟨.polynomial 53,[8],⟨areaIndex (2,3,4),false,(93817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[0, 1, 137, 8, 0],⟨areaIndex (2,4,7),false,(103757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[1, 11, 3, 7, 4, 10],⟨areaIndex (2,5,8),true,(236847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[2, 12, 4, 8, 2],⟨areaIndex (3,4,8),false,(8939/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,7, false⟩,[3, 13, 5, 9, 2, 4],⟨areaIndex (4,7,8),true,(52907/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[121, 136, 2, 10, 4, 13],⟨areaIndex (2,4,8),false,(50309/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[0, 1, 139, 142, 5, 2],⟨areaIndex (3,4,7),false,(43673/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(43673/100000)⟩, ⟨areaIndex (2,4,8),false,(50309/125000)⟩, ⟨areaIndex (4,7,8),true,(52907/250000)⟩,
   ⟨areaIndex (3,4,8),false,(8939/62500)⟩, ⟨areaIndex (2,5,8),true,(236847/500000)⟩, ⟨areaIndex (2,4,7),false,(103757/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(93817/125000)⟩, ⟨areaIndex (3,4,7),true,(43713/100000)⟩, ⟨areaIndex (2,4,8),true,(198653/500000)⟩,
   ⟨areaIndex (2,3,5),true,(190713/250000)⟩, ⟨areaIndex (2,5,7),true,(31749/200000)⟩, ⟨areaIndex (4,7,8),true,(105653/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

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
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  exact false_of_endpoints (l := 7) (u := 0)
    (index := areaIndex (3,4,7)) (low := (43713/100000))
    (high := (43673/100000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllllStage1
