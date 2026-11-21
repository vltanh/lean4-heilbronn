module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rpmpmmpLHLHLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhllStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31657/250000),(140267/400000)), ((1331/12500),(568129/2000000)), ((130161/200000),(840919/1000000)), ((41633/100000),(1127541/2000000)), ((130161/200000),(840919/1000000)), ((1545591/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((378751/1000000),(657503/1000000)), ((329347/1000000),(307967/500000)), ((845329/2000000),(39247/62500)), ((676197/1000000),(889407/1000000)), ((42187/50000),(1)), ((31657/250000),(840139/2000000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(563964850107/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(1053926223589/2000000000000)⟩, ⟨areaIndex (2,5,8),false,(1166678611569/2000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(286439864101/400000000000)⟩, ⟨areaIndex (2,3,4),false,(69839/200000)⟩, ⟨areaIndex (1,3,4),false,(2667604691/4000000000)⟩,
   ⟨areaIndex (1,2,4),false,(734439/1000000)⟩, ⟨areaIndex (0,5,9),false,(218343/250000)⟩, ⟨areaIndex (0,4,5),false,(183608777217/250000000000)⟩,
   ⟨areaIndex (0,3,9),false,(174857/400000)⟩, ⟨areaIndex (0,3,8),false,(640332249021/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(218343/250000)⟩,
   ⟨areaIndex (0,3,4),false,(68483248989/100000000000)⟩, ⟨areaIndex (0,2,8),false,(720951659757/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(113560135899/400000000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(946073776411/2000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(42170552843/80000000000)⟩,
   ⟨areaIndex (1,3,5),true,(2686145223901/4000000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(733481/2000000)⟩,
   ⟨areaIndex (1,2,3),true,(30537014473/200000000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(22302315007/125000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(470130138343/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(1335513859/12500000000)⟩, ⟨areaIndex (0,2,4),true,(130161/200000)⟩,
   ⟨areaIndex (0,2,3),true,(31516751011/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(1754067861/10000000000)⟩,
   ⟨areaIndex (0,1,3),true,(984221681/6250000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (563964850107/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (1053926223589/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (1166678611569/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (286439864101/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (69839/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (2667604691/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (734439/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (218343/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (183608777217/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (174857/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (640332249021/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (218343/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (68483248989/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (720951659757/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (113560135899/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (946073776411/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (42170552843/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (2686145223901/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (733481/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (30537014473/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (22302315007/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (470130138343/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (1335513859/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (130161/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (31516751011/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1754067861/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (984221681/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 2 4 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 0 1 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,5,7,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (4,5,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (2,5,9) 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 0 3 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 7 2 3 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,3,5) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 3 1 4 5 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[36, 35, 16],⟨areaIndex (0,4,5),true,(182209/500000)⟩⟩, .regular ⟨.polynomial 1,[43, 38, 42, 39, 13],⟨areaIndex (0,2,7),true,(65589/500000)⟩⟩,
   .regular ⟨.polynomial 2,[26, 21, 25, 24, 4],⟨areaIndex (2,4,7),true,(125469/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 20, 42, 28, 7],⟨areaIndex (0,3,9),true,(41829/200000)⟩⟩,
   .regular ⟨.polynomial 3,[46, 21, 43, 29, 13],⟨areaIndex (2,3,4),true,(41767/250000)⟩⟩, .regular ⟨.polynomial 4,[31, 22, 30, 23, 9],⟨areaIndex (3,5,9),true,(25199/125000)⟩⟩,
   .regular ⟨.polynomial 5,[50, 3, 47, 34, 12],⟨areaIndex (0,4,7),true,(899/8000)⟩⟩, .regular ⟨.polynomial 6,[48, 23, 43, 31, 15],⟨areaIndex (2,4,8),true,(170289/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[47, 24, 44, 26, 16],⟨areaIndex (3,4,8),true,(95481/1000000)⟩⟩, .regular ⟨.polynomial 8,[24, 51, 28, 48, 1, 47, 19],⟨areaIndex (2,4,7),true,(69393/500000)⟩⟩,
   .regular ⟨.polynomial 9,[32, 37, 29, 39, 31, 38, 16],⟨areaIndex (5,7,8),true,(56927/500000)⟩⟩, .regular ⟨.polynomial 10,[56, 27, 41, 47, 54, 2, 22],⟨areaIndex (1,4,8),true,(98443/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(98443/1000000)⟩, ⟨areaIndex (5,7,8),true,(56927/500000)⟩, ⟨areaIndex (2,4,7),true,(69393/500000)⟩,
   ⟨areaIndex (3,4,8),true,(95481/1000000)⟩, ⟨areaIndex (2,4,8),true,(170289/1000000)⟩, ⟨areaIndex (0,4,7),true,(899/8000)⟩,
   ⟨areaIndex (3,5,9),true,(25199/125000)⟩, ⟨areaIndex (2,3,4),true,(41767/250000)⟩, ⟨areaIndex (0,3,9),true,(41829/200000)⟩,
   ⟨areaIndex (2,4,7),true,(125469/1000000)⟩, ⟨areaIndex (0,2,7),true,(65589/500000)⟩, ⟨areaIndex (0,4,5),true,(182209/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[34, 31, 1],⟨areaIndex (2,5,8),true,(149927/500000)⟩⟩, .regular ⟨.polynomial 12,[29, 28, 2],⟨areaIndex (4,5,7),true,(149927/500000)⟩⟩,
   .regular ⟨.polynomial 13,[38],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .support 14 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [14, 15] ⟨areaIndex (0,5,7),true,(163519/1000000)⟩,
   .support 15 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [2, 17] ⟨areaIndex (3,5,7),true,(72697/500000)⟩, .regular ⟨.polynomial 16,[16],⟨areaIndex (0,2,5),true,(182209/500000)⟩⟩,
   .regular ⟨.polynomial 17,[13],⟨areaIndex (2,4,5),false,(208233/250000)⟩⟩, .regular ⟨.polynomial 17,[43],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[33, 39, 54, 18, 59, 15, 11],⟨areaIndex (3,4,7),true,(153043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[33, 0, 14, 59, 67, 54, 53],⟨areaIndex (1,2,7),true,(139967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[33, 5, 6, 60, 62, 47, 42],⟨areaIndex (2,7,9),true,(11511/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[31, 39, 58, 59, 19, 40, 17],⟨areaIndex (3,8,9),true,(121457/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(121457/1000000)⟩, ⟨areaIndex (2,7,9),true,(11511/100000)⟩, ⟨areaIndex (1,2,7),true,(139967/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(153043/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(208233/250000)⟩,
   ⟨areaIndex (0,2,5),true,(182209/500000)⟩, ⟨areaIndex (3,5,7),true,(72697/500000)⟩, ⟨areaIndex (0,5,7),true,(163519/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(149927/500000)⟩, ⟨areaIndex (2,5,8),true,(149927/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[30, 14, 52, 2, 67, 6, 23],⟨areaIndex (0,5,7),true,(89547/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[6, 11, 47, 15, 71, 69, 68],⟨areaIndex (0,1,7),true,(102201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[7, 42, 13, 18, 7],⟨areaIndex (2,5,8),false,(569643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[0, 16, 46, 49, 52, 21, 3],⟨areaIndex (3,7,9),true,(57687/500000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 5, 42],⟨areaIndex (2,5,9),true,(30111/100000)⟩⟩, .regular ⟨.polynomial 3,[71, 46, 68, 54, 9],⟨areaIndex (0,3,9),true,(59667/250000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 47, 55, 48, 10],⟨areaIndex (3,5,9),true,(230049/1000000)⟩⟩, .regular ⟨.polynomial 9,[53, 19, 50, 60, 18, 59, 37],⟨areaIndex (5,7,8),true,(1831/15625)⟩⟩,
   .regular ⟨.polynomial 19,[70, 3, 4, 14, 2, 54, 35],⟨areaIndex (0,7,9),true,(64407/500000)⟩⟩, .regular ⟨.polynomial 20,[28, 47, 50, 55, 58, 19, 18],⟨areaIndex (3,5,7),true,(42543/250000)⟩⟩,
   .regular ⟨.polynomial 21,[72, 9, 0],⟨areaIndex (0,3,5),true,(221133/500000)⟩⟩, .regular ⟨.polynomial 11,[57, 54, 3],⟨areaIndex (2,5,8),true,(18949/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(18949/62500)⟩, ⟨areaIndex (0,3,5),true,(221133/500000)⟩, ⟨areaIndex (3,5,7),true,(42543/250000)⟩,
   ⟨areaIndex (0,7,9),true,(64407/500000)⟩, ⟨areaIndex (5,7,8),true,(1831/15625)⟩, ⟨areaIndex (3,5,9),true,(230049/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(59667/250000)⟩, ⟨areaIndex (2,5,9),true,(30111/100000)⟩, ⟨areaIndex (3,7,9),true,(57687/500000)⟩,
   ⟨areaIndex (2,5,8),false,(569643/1000000)⟩, ⟨areaIndex (0,1,7),true,(102201/1000000)⟩, ⟨areaIndex (0,5,7),true,(89547/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 12,[52, 51, 4],⟨areaIndex (4,5,7),true,(18949/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[48, 3, 12, 75, 82, 67],⟨areaIndex (1,3,7),true,(102191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[49, 4, 13, 76, 78, 63, 9],⟨areaIndex (2,7,9),true,(117857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[47, 55, 74, 75, 9, 56, 8],⟨areaIndex (3,8,9),true,(128799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[47, 54, 7, 15, 79, 58, 57],⟨areaIndex (3,4,7),true,(80657/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[46, 0, 69, 3, 84, 6, 40],⟨areaIndex (0,5,7),true,(36659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[15, 10, 61, 64, 67, 11, 2],⟨areaIndex (3,7,9),true,(121219/1000000)⟩⟩, .regular ⟨.polynomial 18,[65, 4, 57],⟨areaIndex (2,5,9),true,(303857/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[66, 32, 63, 73, 8, 72, 50],⟨areaIndex (5,7,8),true,(58803/500000)⟩⟩, .regular ⟨.polynomial 19,[83, 1, 2, 27, 15, 67, 48],⟨areaIndex (0,7,9),true,(26429/200000)⟩⟩,
   .regular ⟨.polynomial 20,[41, 60, 63, 68, 71, 9, 31],⟨areaIndex (3,5,7),true,(10699/62500)⟩⟩, .regular ⟨.polynomial 21,[85, 5, 0],⟨areaIndex (0,3,5),true,(447479/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(447479/1000000)⟩, ⟨areaIndex (3,5,7),true,(10699/62500)⟩, ⟨areaIndex (0,7,9),true,(26429/200000)⟩,
   ⟨areaIndex (5,7,8),true,(58803/500000)⟩, ⟨areaIndex (2,5,9),true,(303857/1000000)⟩, ⟨areaIndex (3,7,9),true,(121219/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(36659/200000)⟩, ⟨areaIndex (3,4,7),true,(80657/500000)⟩, ⟨areaIndex (3,8,9),true,(128799/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(117857/1000000)⟩, ⟨areaIndex (1,3,7),true,(102191/1000000)⟩, ⟨areaIndex (4,5,7),true,(18949/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[70, 67, 3],⟨areaIndex (2,5,8),true,(151803/500000)⟩⟩, .regular ⟨.polynomial 12,[65, 64, 4],⟨areaIndex (4,5,7),true,(151803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[61, 3, 8, 88, 95, 80],⟨areaIndex (1,3,7),true,(102373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[62, 4, 9, 89, 91, 76, 7],⟨areaIndex (2,7,9),true,(23633/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[59, 66, 6, 10, 91, 70, 69],⟨areaIndex (3,4,7),true,(81021/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[58, 0, 81, 2, 96, 5, 52],⟨areaIndex (0,5,7),true,(5753/31250)⟩⟩,
   .regular ⟨.polynomial 18,[76, 2, 68],⟨areaIndex (2,5,9),true,(60833/200000)⟩⟩, .regular ⟨.polynomial 9,[77, 43, 74, 84, 6, 83, 61],⟨areaIndex (5,7,8),true,(117659/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[94, 1, 13, 38, 26, 78, 59],⟨areaIndex (0,7,9),true,(26437/200000)⟩⟩, .regular ⟨.polynomial 20,[52, 71, 74, 79, 82, 7, 42],⟨areaIndex (3,5,7),true,(10707/62500)⟩⟩,
   .regular ⟨.polynomial 21,[96, 4, 0],⟨areaIndex (0,3,5),true,(56051/125000)⟩⟩, .regular ⟨.polynomial 11,[81, 78, 3],⟨areaIndex (2,5,8),true,(303659/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(303659/1000000)⟩, ⟨areaIndex (0,3,5),true,(56051/125000)⟩, ⟨areaIndex (3,5,7),true,(10707/62500)⟩,
   ⟨areaIndex (0,7,9),true,(26437/200000)⟩, ⟨areaIndex (5,7,8),true,(117659/1000000)⟩, ⟨areaIndex (2,5,9),true,(60833/200000)⟩,
   ⟨areaIndex (0,5,7),true,(5753/31250)⟩, ⟨areaIndex (3,4,7),true,(81021/500000)⟩, ⟨areaIndex (2,7,9),true,(23633/200000)⟩,
   ⟨areaIndex (1,3,7),true,(102373/1000000)⟩, ⟨areaIndex (4,5,7),true,(151803/500000)⟩, ⟨areaIndex (2,5,8),true,(151803/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[76, 75, 4],⟨areaIndex (4,5,7),true,(303659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[72, 3, 7, 99, 106, 91],⟨areaIndex (1,3,7),true,(25599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[69, 76, 5, 8, 101, 80, 79],⟨areaIndex (3,4,7),true,(162051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[68, 0, 91, 1, 106, 4, 62],⟨areaIndex (0,5,7),true,(36847/200000)⟩⟩,
   .regular ⟨.polynomial 9,[86, 52, 83, 93, 4, 92, 70],⟨areaIndex (5,7,8),true,(58833/500000)⟩⟩, .regular ⟨.polynomial 20,[60, 79, 82, 87, 90, 4, 50],⟨areaIndex (3,5,7),true,(2677/15625)⟩⟩,
   .regular ⟨.polynomial 21,[104, 2, 0],⟨areaIndex (0,3,5),true,(448563/1000000)⟩⟩, .regular ⟨.polynomial 11,[89, 86, 2],⟨areaIndex (2,5,8),true,(151833/500000)⟩⟩,
   .regular ⟨.polynomial 12,[84, 83, 3],⟨areaIndex (4,5,7),true,(151833/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[80, 3, 5, 107, 114, 99],⟨areaIndex (1,3,7),true,(102399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[75, 7, 98, 0, 113, 3, 69],⟨areaIndex (0,5,7),true,(92129/500000)⟩⟩, .regular ⟨.polynomial 22,[109, 0, 5],⟨areaIndex (0,3,5),true,(224293/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(224293/500000)⟩, ⟨areaIndex (0,5,7),true,(92129/500000)⟩, ⟨areaIndex (1,3,7),true,(102399/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(151833/500000)⟩, ⟨areaIndex (2,5,8),true,(151833/500000)⟩, ⟨areaIndex (0,3,5),true,(448563/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(2677/15625)⟩, ⟨areaIndex (5,7,8),true,(58833/500000)⟩, ⟨areaIndex (0,5,7),true,(36847/200000)⟩,
   ⟨areaIndex (3,4,7),true,(162051/1000000)⟩, ⟨areaIndex (1,3,7),true,(25599/250000)⟩, ⟨areaIndex (4,5,7),true,(303659/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[101, 110, 3, 117, 100, 0, 84],⟨areaIndex (1,5,7),true,(202329/1000000)⟩⟩, .regular ⟨.polynomial 9,[95, 61, 92, 102, 5, 101, 79],⟨areaIndex (5,7,8),true,(117667/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[90, 89, 0],⟨areaIndex (4,5,7),true,(303667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[83, 91, 110, 111, 49, 103, 2],⟨areaIndex (1,7,8),true,(108009/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(108009/1000000)⟩, ⟨areaIndex (4,5,7),true,(303667/1000000)⟩, ⟨areaIndex (5,7,8),true,(117667/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(202329/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(59667/250000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(734439/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(108009/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(170289/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(113560135899/400000000000)⟩, ⟨areaIndex (4,5,7),true,(303667/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hsub : exported.all (state6.contains) = true := by decide +kernel
  intro e he
  exact hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhllStage0
