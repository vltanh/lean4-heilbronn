module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmppmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmppmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((569121/1000000),(199853/250000)), ((215837/1000000),(18327/40000)), ((319369/500000),(878703/1000000)), ((163767/250000),(907/1000)), ((319369/500000),(878703/1000000)), ((769709/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((398789/1000000),(69161/100000)), ((212703/1000000),(255737/500000)), ((12407/31250),(315183/500000)), ((254281/500000),(774799/1000000)), ((398331/500000),(1)), ((35073/250000),(109077/200000))]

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
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) true, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(783361606151/1000000000000)⟩, ⟨areaIndex (2,5,8),false,(122417745441/250000000000)⟩, ⟨areaIndex (2,4,5),false,(878703/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(470298683/500000000)⟩, ⟨areaIndex (1,3,5),false,(979927159/1000000000)⟩, ⟨areaIndex (1,3,4),false,(126783521933/250000000000)⟩,
   ⟨areaIndex (1,2,8),false,(256793956967/500000000000)⟩, ⟨areaIndex (1,2,4),false,(331433/500000)⟩, ⟨areaIndex (1,2,3),false,(300609731/500000000)⟩,
   ⟨areaIndex (0,2,3),false,(223487474591/250000000000)⟩, ⟨areaIndex (0,1,4),false,(6205860387/7812500000)⟩, ⟨areaIndex (0,1,3),false,(8487061319/10000000000)⟩,
   ⟨areaIndex (0,1,2),false,(66237879349/125000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(121297/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(541347705809/1000000000000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(28687334393/40000000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(138980966167/1000000000000)⟩, ⟨areaIndex (1,2,3),true,(29570260821/250000000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(26512525409/250000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(456518840021/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(102762195123/1000000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (783361606151/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (122417745441/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (878703/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (470298683/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (979927159/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (126783521933/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (256793956967/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (331433/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (300609731/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (223487474591/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (6205860387/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (8487061319/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (66237879349/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (121297/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (541347705809/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (28687334393/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (138980966167/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (29570260821/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (26512525409/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (456518840021/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (102762195123/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 1 4 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 0 2 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 4 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 0 1 3 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 5 0 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 0 1 3 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 8 1 3 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 5 0 2 3 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,2,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,4,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,1,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,4,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 3 1 2 5 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 3 2 4 7 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 1 3 0 2 5 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 4 2 3 7 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 7 0 1 3 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,1,2,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,3,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,2,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,5,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨0,1,2,5,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 7 0 1 5 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,2,5,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,2,5,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,3,4,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (0,2,3) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 1 7 0 2 3 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,2,3,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,2,3,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (2,3,5) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (2,4,5) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (4,5,7) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 1 4 2 3 5 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def terms75 : SignedPoly := [((1),[(1,3,4),(1,3,8)]), ((-2697/5000),[(1,3,4)]), ((2697/5000),[(3,4,8)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 3) (b := 1) (c := 8) (d := 4) (sg := false) (ps := [7]) (i := 0) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation76 : Relation := .fan (1,2,4) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 1 4 0 2 3 8

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 1 7 2 3 4 5

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 4 7 0 2 3 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (0,2,3,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (0,3,4,7)

def clause86 : Clause := [(relation86.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   clause75_holds S hs,
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 25],⟨areaIndex (0,7,8),false,(248857/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 41, 31],⟨areaIndex (0,1,8),false,(476707/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 40, 48, 46, 12],⟨areaIndex (0,2,5),true,(46641/500000)⟩⟩, .regular ⟨.polynomial 3,[51, 41, 49, 44, 13],⟨areaIndex (0,3,5),true,(93667/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 44, 46, 45, 13],⟨areaIndex (0,4,8),true,(6581/62500)⟩⟩, .regular ⟨.polynomial 5,[53, 33, 52, 36, 10],⟨areaIndex (0,1,7),true,(105493/500000)⟩⟩,
   .regular ⟨.polynomial 6,[27, 23, 26, 25, 7],⟨areaIndex (2,4,7),true,(149469/1000000)⟩⟩, .regular ⟨.polynomial 7,[52, 37, 47, 42, 18],⟨areaIndex (2,3,8),true,(241103/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 25, 51, 33, 7],⟨areaIndex (1,2,7),true,(56801/500000)⟩⟩, .regular ⟨.polynomial 9,[51, 23, 4, 26, 8],⟨areaIndex (2,4,8),true,(71807/500000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 49, 34, 51, 36, 50, 21],⟨areaIndex (4,8,9),true,(96007/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 38, 28, 58, 53, 39, 18],⟨areaIndex (0,7,8),true,(116241/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(116241/1000000)⟩, ⟨areaIndex (4,8,9),true,(96007/1000000)⟩, ⟨areaIndex (2,4,8),true,(71807/500000)⟩,
   ⟨areaIndex (1,2,7),true,(56801/500000)⟩, ⟨areaIndex (2,3,8),true,(241103/1000000)⟩, ⟨areaIndex (2,4,7),true,(149469/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(105493/500000)⟩, ⟨areaIndex (0,4,8),true,(6581/62500)⟩, ⟨areaIndex (0,3,5),true,(93667/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(46641/500000)⟩, ⟨areaIndex (0,1,8),false,(476707/1000000)⟩, ⟨areaIndex (0,7,8),false,(248857/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[31, 39, 29, 41, 30, 40, 19],⟨areaIndex (5,7,8),true,(64071/500000)⟩⟩, .regular ⟨.polynomial 13,[61, 31, 43, 10, 53, 47, 16],⟨areaIndex (0,1,8),true,(49453/200000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 32, 29, 11, 54, 35, 17],⟨areaIndex (0,4,8),true,(109297/1000000)⟩⟩, .regular ⟨.polynomial 15,[63, 32, 45, 58, 55, 6, 13],⟨areaIndex (2,3,7),true,(211983/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 33, 44, 8, 47, 6, 22],⟨areaIndex (3,4,7),true,(24037/200000)⟩⟩, .regular ⟨.polynomial 17,[9, 55, 57, 38, 59, 33, 26],⟨areaIndex (4,5,8),true,(63153/500000)⟩⟩,
   .regular ⟨.polynomial 18,[41, 5, 34, 35, 40, 32, 20],⟨areaIndex (3,7,8),true,(100983/1000000)⟩⟩, .regular ⟨.polynomial 19,[62, 7, 36],⟨areaIndex (0,2,8),true,(302241/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 8, 34],⟨areaIndex (0,4,7),true,(159269/500000)⟩⟩, .regular ⟨.polynomial 21,[12, 49, 14],⟨areaIndex (1,2,4),true,(356071/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 47, 39],⟨areaIndex (1,2,8),true,(149801/500000)⟩⟩, .regular ⟨.polynomial 23,[54, 51, 6],⟨areaIndex (1,3,4),true,(61237/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(61237/200000)⟩, ⟨areaIndex (1,2,8),true,(149801/500000)⟩, ⟨areaIndex (1,2,4),true,(356071/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(159269/500000)⟩, ⟨areaIndex (0,2,8),true,(302241/1000000)⟩, ⟨areaIndex (3,7,8),true,(100983/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(63153/500000)⟩, ⟨areaIndex (3,4,7),true,(24037/200000)⟩, ⟨areaIndex (2,3,7),true,(211983/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(109297/1000000)⟩, ⟨areaIndex (0,1,8),true,(49453/200000)⟩, ⟨areaIndex (5,7,8),true,(64071/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[55, 49, 5],⟨areaIndex (1,3,8),true,(286983/1000000)⟩⟩, .regular ⟨.polynomial 25,[27, 18, 44],⟨areaIndex (4,5,7),false,(318117/500000)⟩⟩,
   .regular ⟨.polynomial 26,[45, 43, 13],⟨areaIndex (2,5,8),true,(157071/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 41, 14],⟨areaIndex (4,5,7),true,(43431/125000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 42, 15],⟨areaIndex (4,5,8),false,(103773/250000)⟩⟩, .support 28 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [7, 34] ⟨areaIndex (1,2,3),true,(35911/200000)⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (1,2,5),true,(35911/200000)⟩⟩, .regular ⟨.polynomial 30,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 30,[54],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 31,[54],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[45, 9, 74, 20, 45],⟨areaIndex (0,1,8),false,(117181/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[46, 10, 75, 21, 84, 44],⟨areaIndex (0,2,8),false,(9649/20000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(9649/20000)⟩, ⟨areaIndex (0,1,8),false,(117181/250000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(35911/200000)⟩,
   ⟨areaIndex (1,2,3),true,(35911/200000)⟩, ⟨areaIndex (4,5,8),false,(103773/250000)⟩, ⟨areaIndex (4,5,7),true,(43431/125000)⟩,
   ⟨areaIndex (2,5,8),true,(157071/500000)⟩, ⟨areaIndex (4,5,7),false,(318117/500000)⟩, ⟨areaIndex (1,3,8),true,(286983/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[47, 11, 76, 22, 48, 44],⟨areaIndex (1,2,8),false,(63903/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[48, 12, 77, 23, 82, 7],⟨areaIndex (2,3,8),true,(50869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[49, 13, 78, 24, 35, 7, 6],⟨areaIndex (2,5,8),false,(4497/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[50, 14, 79, 25, 35, 71],⟨areaIndex (3,5,8),true,(5513/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[49, 2, 80, 20, 51, 10],⟨areaIndex (1,3,8),false,(45479/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[50, 3, 81, 21, 79, 62, 57],⟨areaIndex (4,5,8),true,(155523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,1, true⟩,[6, 59, 30, 85, 54, 7],⟨areaIndex (0,1,7),false,(415963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[7, 60, 31, 86, 87, 33],⟨areaIndex (2,4,7),true,(161463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[7, 61, 69, 35, 20, 67, 59],⟨areaIndex (3,4,7),true,(136929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[50, 0, 73, 76, 56, 86],⟨areaIndex (0,3,7),false,(517981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[5, 27, 71, 77, 92, 42, 83],⟨areaIndex (0,5,7),true,(5821/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 7, 20, 9, 96, 95, 93],⟨areaIndex (0,1,8),true,(37793/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(37793/125000)⟩, ⟨areaIndex (0,5,7),true,(5821/62500)⟩, ⟨areaIndex (0,3,7),false,(517981/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(136929/1000000)⟩, ⟨areaIndex (2,4,7),true,(161463/1000000)⟩, ⟨areaIndex (0,1,7),false,(415963/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(155523/1000000)⟩, ⟨areaIndex (1,3,8),false,(45479/100000)⟩, ⟨areaIndex (3,5,8),true,(5513/50000)⟩,
   ⟨areaIndex (2,5,8),false,(4497/10000)⟩, ⟨areaIndex (2,3,8),true,(50869/200000)⟩, ⟨areaIndex (1,2,8),false,(63903/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[50, 20, 67, 4, 14, 15],⟨areaIndex (3,4,7),false,(136807/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 36, 66, 68, 70, 39],⟨areaIndex (2,4,7),true,(86611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[11, 37, 67, 69, 52, 21],⟨areaIndex (4,5,7),false,(601107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[0, 38, 65, 9, 72, 1],⟨areaIndex (2,4,8),true,(152189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[52, 65, 41, 10, 31, 5, 88],⟨areaIndex (0,7,8),true,(7487/62500)⟩⟩, .regular ⟨.polynomial 0,[0, 78],⟨areaIndex (0,1,3),true,(359821/500000)⟩⟩,
   .regular ⟨.polynomial 32,[71, 35],⟨areaIndex (0,2,3),true,(700833/1000000)⟩⟩, .regular ⟨.polynomial 33,[80, 42],⟨areaIndex (1,3,5),true,(90999/125000)⟩⟩,
   .regular ⟨.polynomial 34,[73, 37],⟨areaIndex (2,3,5),true,(700833/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 42, 84],⟨areaIndex (0,1,4),true,(504641/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[101, 5, 75],⟨areaIndex (0,2,8),true,(4778/15625)⟩⟩, .regular ⟨.polynomial 37,[99, 6, 40],⟨areaIndex (0,3,7),true,(12551/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(12551/40000)⟩, ⟨areaIndex (0,2,8),true,(4778/15625)⟩, ⟨areaIndex (0,1,4),true,(504641/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(700833/1000000)⟩, ⟨areaIndex (1,3,5),true,(90999/125000)⟩, ⟨areaIndex (0,2,3),true,(700833/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(359821/500000)⟩, ⟨areaIndex (0,7,8),true,(7487/62500)⟩, ⟨areaIndex (2,4,8),true,(152189/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(601107/1000000)⟩, ⟨areaIndex (2,4,7),true,(86611/500000)⟩, ⟨areaIndex (3,4,7),false,(136807/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[45, 7, 74],⟨areaIndex (0,4,7),true,(322089/1000000)⟩⟩, .regular ⟨.polynomial 39,[92, 89, 16],⟨areaIndex (1,3,4),true,(322929/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 100, 108, 103, 72],⟨areaIndex (0,3,5),true,(96669/1000000)⟩⟩, .regular ⟨.polynomial 6,[84, 80, 11, 82, 24],⟨areaIndex (2,4,7),true,(34999/200000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 39, 104, 34, 75],⟨areaIndex (2,3,8),true,(16041/62500)⟩⟩, .regular ⟨.polynomial 40,[5, 93, 4, 96, 22],⟨areaIndex (3,4,7),true,(35541/250000)⟩⟩,
   .regular ⟨.polynomial 41,[97, 2, 94, 50, 17],⟨areaIndex (1,2,7),true,(131531/1000000)⟩⟩, .regular ⟨.polynomial 42,[36, 107, 40, 13, 44, 4, 76],⟨areaIndex (1,5,8),true,(151983/500000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 108, 82, 13, 85, 109, 22],⟨areaIndex (2,4,8),true,(176289/1000000)⟩⟩, .regular ⟨.polynomial 44,[66, 100, 88, 15, 22, 39, 73],⟨areaIndex (0,2,7),true,(11777/125000)⟩⟩,
   .regular ⟨.polynomial 11,[0, 97, 87, 12, 11, 98, 77],⟨areaIndex (0,7,8),true,(63461/500000)⟩⟩, .regular ⟨.polynomial 45,[55, 98, 88, 9, 6, 99, 78],⟨areaIndex (3,7,8),true,(6941/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(6941/62500)⟩, ⟨areaIndex (0,7,8),true,(63461/500000)⟩, ⟨areaIndex (0,2,7),true,(11777/125000)⟩,
   ⟨areaIndex (2,4,8),true,(176289/1000000)⟩, ⟨areaIndex (1,5,8),true,(151983/500000)⟩, ⟨areaIndex (1,2,7),true,(131531/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(35541/250000)⟩, ⟨areaIndex (2,3,8),true,(16041/62500)⟩, ⟨areaIndex (2,4,7),true,(34999/200000)⟩,
   ⟨areaIndex (0,3,5),true,(96669/1000000)⟩, ⟨areaIndex (1,3,4),true,(322929/1000000)⟩, ⟨areaIndex (0,4,7),true,(322089/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[91, 99, 89, 101, 45, 100, 79],⟨areaIndex (5,7,8),true,(8317/62500)⟩⟩, .regular ⟨.polynomial 14,[114, 46, 88, 70, 113, 94, 41],⟨areaIndex (0,4,8),true,(23491/200000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 93, 11, 7, 120, 58, 78],⟨areaIndex (0,2,7),true,(101391/1000000)⟩⟩, .regular ⟨.polynomial 15,[21, 92, 50, 0, 115, 8, 40],⟨areaIndex (2,3,7),true,(2887/12500)⟩⟩,
   .regular ⟨.polynomial 47,[28, 40, 53],⟨areaIndex (0,1,2),true,(14937/125000)⟩⟩, .regular ⟨.polynomial 19,[2, 6, 94],⟨areaIndex (0,2,8),true,(321313/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[118, 7, 6],⟨areaIndex (0,3,7),true,(165489/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 8, 93],⟨areaIndex (0,4,7),true,(337377/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 108, 16],⟨areaIndex (1,2,4),true,(199763/500000)⟩⟩, .regular ⟨.polynomial 22,[14, 106, 98],⟨areaIndex (1,2,8),true,(317531/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[113, 110, 16],⟨areaIndex (1,3,4),true,(82041/250000)⟩⟩, .regular ⟨.polynomial 24,[114, 108, 11],⟨areaIndex (1,3,8),true,(9283/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(9283/31250)⟩, ⟨areaIndex (1,3,4),true,(82041/250000)⟩, ⟨areaIndex (1,2,8),true,(317531/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(199763/500000)⟩, ⟨areaIndex (0,4,7),true,(337377/1000000)⟩, ⟨areaIndex (0,3,7),true,(165489/500000)⟩,
   ⟨areaIndex (0,2,8),true,(321313/1000000)⟩, ⟨areaIndex (0,1,2),true,(14937/125000)⟩, ⟨areaIndex (2,3,7),true,(2887/12500)⟩,
   ⟨areaIndex (0,2,7),true,(101391/1000000)⟩, ⟨areaIndex (0,4,8),true,(23491/200000)⟩, ⟨areaIndex (5,7,8),true,(8317/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[111, 16, 42],⟨areaIndex (1,4,5),true,(552489/1000000)⟩⟩, .regular ⟨.polynomial 26,[104, 102, 12],⟨areaIndex (2,5,8),true,(9971/31250)⟩⟩,
   .regular ⟨.polynomial 27,[44, 100, 13],⟨areaIndex (4,5,7),true,(76319/200000)⟩⟩, .support 28 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 92] ⟨areaIndex (1,2,3),true,(50367/250000)⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (1,2,5),true,(50367/250000)⟩⟩, .regular ⟨.polynomial 30,[32],⟨areaIndex (3,4,5),false,(299167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[101, 6, 130, 42, 101],⟨areaIndex (0,1,8),false,(458651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[102, 7, 131, 43, 14, 100],⟨areaIndex (0,2,8),false,(470007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[103, 8, 132, 44, 138, 96],⟨areaIndex (1,5,8),false,(497013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[104, 9, 133, 45, 38, 5],⟨areaIndex (2,3,8),true,(2139/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[105, 10, 134, 46, 91, 5, 62],⟨areaIndex (2,5,8),false,(435427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[106, 11, 135, 47, 32, 39],⟨areaIndex (3,5,8),true,(113607/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(113607/1000000)⟩, ⟨areaIndex (2,5,8),false,(435427/1000000)⟩, ⟨areaIndex (2,3,8),true,(2139/8000)⟩,
   ⟨areaIndex (1,5,8),false,(497013/1000000)⟩, ⟨areaIndex (0,2,8),false,(470007/1000000)⟩, ⟨areaIndex (0,1,8),false,(458651/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(299167/1000000)⟩, ⟨areaIndex (1,2,5),true,(50367/250000)⟩, ⟨areaIndex (1,2,3),true,(50367/250000)⟩,
   ⟨areaIndex (4,5,7),true,(76319/200000)⟩, ⟨areaIndex (2,5,8),true,(9971/31250)⟩, ⟨areaIndex (1,4,5),true,(552489/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,0,1, true⟩,[4, 113, 25, 21, 108, 5],⟨areaIndex (0,1,7),false,(409681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[5, 114, 26, 22, 141, 28],⟨areaIndex (2,4,7),true,(3507/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[66, 2, 12, 4, 21, 44, 144],⟨areaIndex (0,1,8),true,(79191/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[101, 12, 118, 1, 65, 9],⟨areaIndex (3,4,7),false,(272251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 27, 117, 119, 121, 31],⟨areaIndex (2,4,7),true,(185879/1000000)⟩⟩, .regular ⟨.polynomial 0,[30, 126],⟨areaIndex (0,1,3),true,(181693/250000)⟩⟩,
   .regular ⟨.polynomial 32,[119, 30],⟨areaIndex (0,2,3),true,(355453/500000)⟩⟩, .regular ⟨.polynomial 35,[4, 29, 130],⟨areaIndex (0,1,4),true,(527219/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 142, 150, 145, 114],⟨areaIndex (0,3,5),true,(3047/31250)⟩⟩, .regular ⟨.polynomial 50,[151, 19, 142, 16, 12],⟨areaIndex (0,2,5),true,(48701/500000)⟩⟩,
   .regular ⟨.polynomial 40,[27, 134, 26, 137, 9],⟨areaIndex (3,4,7),true,(3793/25000)⟩⟩, .regular ⟨.polynomial 41,[138, 6, 135, 31, 7],⟨areaIndex (1,2,7),true,(14239/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(14239/100000)⟩, ⟨areaIndex (3,4,7),true,(3793/25000)⟩, ⟨areaIndex (0,2,5),true,(48701/500000)⟩,
   ⟨areaIndex (0,3,5),true,(3047/31250)⟩, ⟨areaIndex (0,1,4),true,(527219/1000000)⟩, ⟨areaIndex (0,2,3),true,(355453/500000)⟩,
   ⟨areaIndex (0,1,3),true,(181693/250000)⟩, ⟨areaIndex (2,4,7),true,(185879/1000000)⟩, ⟨areaIndex (3,4,7),false,(272251/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(79191/250000)⟩, ⟨areaIndex (2,4,7),true,(3507/20000)⟩, ⟨areaIndex (0,1,7),false,(409681/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 51,[30, 24, 148, 26, 17],⟨areaIndex (2,3,8),true,(272491/1000000)⟩⟩, .regular ⟨.polynomial 52,[149, 41, 146, 25, 18],⟨areaIndex (3,5,8),true,(30467/250000)⟩⟩,
   .regular ⟨.polynomial 42,[21, 150, 24, 8, 28, 5, 119],⟨areaIndex (1,5,8),true,(157497/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 151, 125, 8, 128, 152, 65],⟨areaIndex (2,4,8),true,(45013/250000)⟩⟩,
   .regular ⟨.polynomial 11,[37, 139, 129, 8, 34, 140, 119],⟨areaIndex (0,7,8),true,(66637/500000)⟩⟩, .regular ⟨.polynomial 45,[37, 140, 130, 30, 4, 141, 120],⟨areaIndex (3,7,8),true,(4667/40000)⟩⟩,
   .regular ⟨.polynomial 12,[133, 141, 131, 29, 28, 142, 121],⟨areaIndex (5,7,8),true,(135327/1000000)⟩⟩, .regular ⟨.polynomial 14,[156, 29, 130, 9, 155, 136, 83],⟨areaIndex (0,4,8),true,(59227/500000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 135, 11, 8, 162, 40, 120],⟨areaIndex (0,2,7),true,(105061/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 134, 33, 0, 157, 9, 26],⟨areaIndex (2,3,7),true,(244283/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 26, 36],⟨areaIndex (0,1,2),true,(2567/15625)⟩⟩, .regular ⟨.polynomial 19,[2, 6, 136],⟨areaIndex (0,2,8),true,(66267/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(66267/200000)⟩, ⟨areaIndex (0,1,2),true,(2567/15625)⟩, ⟨areaIndex (2,3,7),true,(244283/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(105061/1000000)⟩, ⟨areaIndex (0,4,8),true,(59227/500000)⟩, ⟨areaIndex (5,7,8),true,(135327/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4667/40000)⟩, ⟨areaIndex (0,7,8),true,(66637/500000)⟩, ⟨areaIndex (2,4,8),true,(45013/250000)⟩,
   ⟨areaIndex (1,5,8),true,(157497/500000)⟩, ⟨areaIndex (3,5,8),true,(30467/250000)⟩, ⟨areaIndex (2,3,8),true,(272491/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 48,[160, 7, 6],⟨areaIndex (0,3,7),true,(342949/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 8, 135],⟨areaIndex (0,4,7),true,(43091/125000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 150, 21],⟨areaIndex (1,2,4),true,(421269/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 148, 140],⟨areaIndex (1,2,8),true,(32839/100000)⟩⟩,
   .regular ⟨.polynomial 23,[155, 152, 17],⟨areaIndex (1,3,4),true,(8443/25000)⟩⟩, .regular ⟨.polynomial 24,[156, 150, 11],⟨areaIndex (1,3,8),true,(12107/40000)⟩⟩,
   .regular ⟨.polynomial 49,[153, 15, 84],⟨areaIndex (1,4,5),true,(563517/1000000)⟩⟩, .regular ⟨.polynomial 53,[18, 41, 17],⟨areaIndex (2,3,5),true,(713431/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[147, 145, 13],⟨areaIndex (2,5,8),true,(321327/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 15, 14],⟨areaIndex (3,5,7),true,(37387/100000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [7, 135] ⟨areaIndex (1,2,3),true,(13277/62500)⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (1,2,5),true,(13277/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(13277/62500)⟩, ⟨areaIndex (1,2,3),true,(13277/62500)⟩, ⟨areaIndex (3,5,7),true,(37387/100000)⟩,
   ⟨areaIndex (2,5,8),true,(321327/1000000)⟩, ⟨areaIndex (2,3,5),true,(713431/1000000)⟩, ⟨areaIndex (1,4,5),true,(563517/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(12107/40000)⟩, ⟨areaIndex (1,3,4),true,(8443/25000)⟩, ⟨areaIndex (1,2,8),true,(32839/100000)⟩,
   ⟨areaIndex (1,2,4),true,(421269/1000000)⟩, ⟨areaIndex (0,4,7),true,(43091/125000)⟩, ⟨areaIndex (0,3,7),true,(342949/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[4],⟨areaIndex (3,4,5),false,(286569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[144, 7, 173, 34, 144],⟨areaIndex (0,1,8),false,(56629/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[145, 8, 174, 35, 15, 143],⟨areaIndex (0,2,8),false,(22959/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[146, 9, 175, 36, 181, 139],⟨areaIndex (1,5,8),false,(489909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[147, 10, 176, 37, 33, 5],⟨areaIndex (2,3,8),true,(276809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[148, 11, 177, 38, 31, 5, 105],⟨areaIndex (2,5,8),false,(213067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,1, true⟩,[3, 155, 25, 21, 150, 4],⟨areaIndex (0,1,7),false,(404991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[107, 9, 158, 21, 105, 6],⟨areaIndex (3,4,7),false,(269391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[108, 30, 11, 3, 21, 38, 186],⟨areaIndex (0,1,8),true,(327107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 26, 158, 160, 162, 29],⟨areaIndex (2,4,7),true,(95377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[4, 27, 159, 161, 4],⟨areaIndex (5,7,8),false,(120067/500000)⟩⟩, .regular ⟨.polynomial 0,[30, 168],⟨areaIndex (0,1,3),true,(183281/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(183281/250000)⟩, ⟨areaIndex (5,7,8),false,(120067/500000)⟩, ⟨areaIndex (2,4,7),true,(95377/500000)⟩,
   ⟨areaIndex (0,1,8),true,(327107/1000000)⟩, ⟨areaIndex (3,4,7),false,(269391/1000000)⟩, ⟨areaIndex (0,1,7),false,(404991/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(213067/500000)⟩, ⟨areaIndex (2,3,8),true,(276809/1000000)⟩, ⟨areaIndex (1,5,8),false,(489909/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(22959/50000)⟩, ⟨areaIndex (0,1,8),false,(56629/125000)⟩, ⟨areaIndex (3,4,5),false,(286569/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[3, 28, 171],⟨areaIndex (0,1,4),true,(538561/1000000)⟩⟩, .regular ⟨.polynomial 55,[26, 182, 191, 25, 11],⟨areaIndex (0,2,5),true,(101743/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 184, 192, 187, 156],⟨areaIndex (0,3,5),true,(98247/1000000)⟩⟩, .regular ⟨.polynomial 40,[26, 175, 25, 178, 8],⟨areaIndex (3,4,7),true,(78957/500000)⟩⟩,
   .regular ⟨.polynomial 41,[179, 6, 176, 30, 8],⟨areaIndex (1,2,7),true,(18773/125000)⟩⟩, .regular ⟨.polynomial 51,[29, 23, 189, 25, 15],⟨areaIndex (2,3,8),true,(288781/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[190, 39, 187, 24, 16],⟨areaIndex (3,5,8),true,(126797/1000000)⟩⟩, .regular ⟨.polynomial 56,[22, 165, 168, 109, 8],⟨areaIndex (2,4,8),true,(46169/250000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 192, 23, 8, 28, 5, 161],⟨areaIndex (1,5,8),true,(321709/1000000)⟩⟩, .regular ⟨.polynomial 11,[36, 180, 170, 8, 33, 181, 160],⟨areaIndex (0,7,8),true,(68393/500000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 181, 171, 29, 4, 182, 161],⟨areaIndex (3,7,8),true,(12217/100000)⟩⟩, .regular ⟨.polynomial 12,[174, 182, 172, 28, 26, 183, 162],⟨areaIndex (5,7,8),true,(137191/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(137191/1000000)⟩, ⟨areaIndex (3,7,8),true,(12217/100000)⟩, ⟨areaIndex (0,7,8),true,(68393/500000)⟩,
   ⟨areaIndex (1,5,8),true,(321709/1000000)⟩, ⟨areaIndex (2,4,8),true,(46169/250000)⟩, ⟨areaIndex (3,5,8),true,(126797/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(288781/1000000)⟩, ⟨areaIndex (1,2,7),true,(18773/125000)⟩, ⟨areaIndex (3,4,7),true,(78957/500000)⟩,
   ⟨areaIndex (0,3,5),true,(98247/1000000)⟩, ⟨areaIndex (0,2,5),true,(101743/1000000)⟩, ⟨areaIndex (0,1,4),true,(538561/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 14,[197, 27, 171, 10, 196, 177, 124],⟨areaIndex (0,4,8),true,(119163/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 176, 10, 8, 203, 39, 161],⟨areaIndex (0,2,7),true,(53909/500000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 175, 32, 0, 198, 9, 24],⟨areaIndex (2,3,7),true,(126681/500000)⟩⟩, .regular ⟨.polynomial 57,[205, 176, 196, 10, 18, 178, 23],⟨areaIndex (0,2,7),true,(108259/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 25, 36],⟨areaIndex (0,1,2),true,(196317/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 7, 178],⟨areaIndex (0,2,8),true,(67609/200000)⟩⟩,
   .regular ⟨.polynomial 48,[202, 8, 7],⟨areaIndex (0,3,7),true,(87989/250000)⟩⟩, .regular ⟨.polynomial 20,[6, 9, 177],⟨areaIndex (0,4,7),true,(348949/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 192, 22],⟨areaIndex (1,2,4),true,(216969/500000)⟩⟩, .regular ⟨.polynomial 58,[41, 12, 27],⟨areaIndex (1,2,5),true,(44793/200000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 191, 183],⟨areaIndex (1,2,8),true,(42023/125000)⟩⟩, .regular ⟨.polynomial 23,[198, 195, 19],⟨areaIndex (1,3,4),true,(171957/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(171957/500000)⟩, ⟨areaIndex (1,2,8),true,(42023/125000)⟩, ⟨areaIndex (1,2,5),true,(44793/200000)⟩,
   ⟨areaIndex (1,2,4),true,(216969/500000)⟩, ⟨areaIndex (0,4,7),true,(348949/1000000)⟩, ⟨areaIndex (0,3,7),true,(87989/250000)⟩,
   ⟨areaIndex (0,2,8),true,(67609/200000)⟩, ⟨areaIndex (0,1,2),true,(196317/1000000)⟩, ⟨areaIndex (0,2,7),true,(108259/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(126681/500000)⟩, ⟨areaIndex (0,2,7),true,(53909/500000)⟩, ⟨areaIndex (0,4,8),true,(119163/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[199, 193, 13],⟨areaIndex (1,3,8),true,(30817/100000)⟩⟩, .regular ⟨.polynomial 49,[196, 16, 127],⟨areaIndex (1,4,5),true,(71279/125000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 41, 19],⟨areaIndex (2,3,5),true,(147381/200000)⟩⟩, .regular ⟨.polynomial 26,[190, 188, 15],⟨areaIndex (2,5,8),true,(323191/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 17, 16],⟨areaIndex (3,5,7),true,(193079/500000)⟩⟩, .regular ⟨.polynomial 27,[131, 187, 17],⟨areaIndex (4,5,7),true,(192857/500000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [9, 179] ⟨areaIndex (1,2,3),true,(10941/50000)⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (3,4,5),false,(52619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[187, 7, 216, 35, 187],⟨areaIndex (0,1,8),false,(447537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[188, 8, 217, 36, 16, 186],⟨areaIndex (0,2,8),false,(224941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[189, 9, 218, 37, 224, 182],⟨areaIndex (1,5,8),false,(482963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[190, 10, 219, 38, 33, 13, 147],⟨areaIndex (2,5,8),false,(416791/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(416791/1000000)⟩, ⟨areaIndex (1,5,8),false,(482963/1000000)⟩, ⟨areaIndex (0,2,8),false,(224941/500000)⟩,
   ⟨areaIndex (0,1,8),false,(447537/1000000)⟩, ⟨areaIndex (3,4,5),false,(52619/200000)⟩, ⟨areaIndex (1,2,3),true,(10941/50000)⟩,
   ⟨areaIndex (4,5,7),true,(192857/500000)⟩, ⟨areaIndex (3,5,7),true,(193079/500000)⟩, ⟨areaIndex (2,5,8),true,(323191/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(147381/200000)⟩, ⟨areaIndex (1,4,5),true,(71279/125000)⟩, ⟨areaIndex (1,3,8),true,(30817/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[189, 30, 220, 18, 191, 5],⟨areaIndex (1,3,8),false,(416713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,1, true⟩,[3, 198, 27, 21, 193, 4],⟨areaIndex (0,1,7),false,(400541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[4, 199, 28, 22, 36, 2],⟨areaIndex (2,5,7),false,(1463/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[151, 10, 202, 24, 149, 7],⟨areaIndex (3,4,7),false,(262639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[152, 33, 12, 34, 23, 40, 230],⟨areaIndex (0,1,8),true,(167769/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[153, 34, 13, 35, 151, 9],⟨areaIndex (3,4,8),false,(183303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 30, 203, 205, 207, 34],⟨areaIndex (2,4,7),true,(196061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[7, 31, 204, 206, 7],⟨areaIndex (5,7,8),false,(230791/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 228, 19],⟨areaIndex (0,1,3),true,(184177/250000)⟩⟩, .regular ⟨.polynomial 35,[4, 32, 216],⟨areaIndex (0,1,4),true,(547701/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[29, 227, 236, 28, 13],⟨areaIndex (0,2,5),true,(55521/500000)⟩⟩, .regular ⟨.polynomial 3,[2, 229, 237, 232, 201],⟨areaIndex (0,3,5),true,(98667/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(98667/1000000)⟩, ⟨areaIndex (0,2,5),true,(55521/500000)⟩, ⟨areaIndex (0,1,4),true,(547701/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(184177/250000)⟩, ⟨areaIndex (5,7,8),false,(230791/1000000)⟩, ⟨areaIndex (2,4,7),true,(196061/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(183303/1000000)⟩, ⟨areaIndex (0,1,8),true,(167769/500000)⟩, ⟨areaIndex (3,4,7),false,(262639/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(1463/8000)⟩, ⟨areaIndex (0,1,7),false,(400541/1000000)⟩, ⟨areaIndex (1,3,8),false,(416713/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 59,[31, 20, 1, 25, 14],⟨areaIndex (1,2,5),true,(22401/100000)⟩⟩, .regular ⟨.polynomial 40,[30, 221, 29, 224, 11],⟨areaIndex (3,4,7),true,(8137/50000)⟩⟩,
   .regular ⟨.polynomial 41,[225, 7, 222, 35, 10],⟨areaIndex (1,2,7),true,(159139/1000000)⟩⟩, .regular ⟨.polynomial 60,[226, 21, 223, 22, 11],⟨areaIndex (1,5,7),true,(136659/500000)⟩⟩,
   .regular ⟨.polynomial 51,[34, 27, 236, 29, 19],⟨areaIndex (2,3,8),true,(60527/200000)⟩⟩, .regular ⟨.polynomial 52,[237, 44, 234, 28, 20],⟨areaIndex (3,5,8),true,(130891/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[26, 212, 215, 156, 10],⟨areaIndex (2,4,8),true,(192903/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 239, 27, 10, 32, 7, 208],⟨areaIndex (1,5,8),true,(10211/31250)⟩⟩,
   .regular ⟨.polynomial 11,[40, 227, 217, 10, 38, 228, 207],⟨areaIndex (0,7,8),true,(69729/500000)⟩⟩, .regular ⟨.polynomial 45,[42, 228, 218, 33, 4, 229, 208],⟨areaIndex (3,7,8),true,(126257/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[221, 229, 219, 32, 30, 230, 209],⟨areaIndex (5,7,8),true,(69197/500000)⟩⟩, .regular ⟨.polynomial 14,[244, 31, 218, 12, 243, 224, 171],⟨areaIndex (0,4,8),true,(60167/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(60167/500000)⟩, ⟨areaIndex (5,7,8),true,(69197/500000)⟩, ⟨areaIndex (3,7,8),true,(126257/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(69729/500000)⟩, ⟨areaIndex (1,5,8),true,(10211/31250)⟩, ⟨areaIndex (2,4,8),true,(192903/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(130891/1000000)⟩, ⟨areaIndex (2,3,8),true,(60527/200000)⟩, ⟨areaIndex (1,5,7),true,(136659/500000)⟩,
   ⟨areaIndex (1,2,7),true,(159139/1000000)⟩, ⟨areaIndex (3,4,7),true,(8137/50000)⟩, ⟨areaIndex (1,2,5),true,(22401/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[15, 223, 12, 9, 250, 45, 208],⟨areaIndex (0,2,7),true,(54993/500000)⟩⟩, .regular ⟨.polynomial 15,[16, 222, 36, 0, 245, 10, 28],⟨areaIndex (2,3,7),true,(32737/125000)⟩⟩,
   .regular ⟨.polynomial 57,[252, 223, 243, 11, 21, 225, 27],⟨areaIndex (0,2,7),true,(113163/1000000)⟩⟩, .regular ⟨.polynomial 47,[22, 29, 40],⟨areaIndex (0,1,2),true,(2773/12500)⟩⟩,
   .regular ⟨.polynomial 19,[1, 7, 225],⟨areaIndex (0,2,8),true,(345621/1000000)⟩⟩, .regular ⟨.polynomial 48,[249, 8, 7],⟨areaIndex (0,3,7),true,(71743/200000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 9, 224],⟨areaIndex (0,4,7),true,(44099/125000)⟩⟩, .regular ⟨.polynomial 21,[16, 239, 24],⟨areaIndex (1,2,4),true,(2241/5000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 16, 29],⟨areaIndex (1,2,5),true,(124791/500000)⟩⟩, .regular ⟨.polynomial 22,[18, 238, 230],⟨areaIndex (1,2,8),true,(345139/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[245, 242, 20],⟨areaIndex (1,3,4),true,(17437/50000)⟩⟩, .regular ⟨.polynomial 62,[34, 242, 29],⟨areaIndex (1,3,4),false,(63377/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(63377/125000)⟩, ⟨areaIndex (1,3,4),true,(17437/50000)⟩, ⟨areaIndex (1,2,8),true,(345139/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(124791/500000)⟩, ⟨areaIndex (1,2,4),true,(2241/5000)⟩, ⟨areaIndex (0,4,7),true,(44099/125000)⟩,
   ⟨areaIndex (0,3,7),true,(71743/200000)⟩, ⟨areaIndex (0,2,8),true,(345621/1000000)⟩, ⟨areaIndex (0,1,2),true,(2773/12500)⟩,
   ⟨areaIndex (0,2,7),true,(113163/1000000)⟩, ⟨areaIndex (2,3,7),true,(32737/125000)⟩, ⟨areaIndex (0,2,7),true,(54993/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 24,[247, 241, 14],⟨areaIndex (1,3,8),true,(312257/1000000)⟩⟩, .regular ⟨.polynomial 49,[244, 17, 175],⟨areaIndex (1,4,5),true,(23011/40000)⟩⟩,
   .regular ⟨.polynomial 53,[21, 46, 20],⟨areaIndex (2,3,5),true,(756717/1000000)⟩⟩, .regular ⟨.polynomial 26,[238, 236, 16],⟨areaIndex (2,5,8),true,(162197/500000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 18, 17],⟨areaIndex (3,5,7),true,(197771/500000)⟩⟩, .regular ⟨.polynomial 27,[179, 235, 18],⟨areaIndex (4,5,7),true,(386917/1000000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 6] ⟨areaIndex (1,2,3),true,(14129/62500)⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (3,4,5),false,(243283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[235, 7, 264, 39, 235],⟨areaIndex (0,1,8),false,(8869/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[236, 8, 265, 40, 17, 234],⟨areaIndex (0,2,8),false,(442781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[237, 9, 266, 41, 272, 230],⟨areaIndex (1,5,8),false,(119449/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[238, 10, 267, 42, 36, 14, 195],⟨areaIndex (2,5,8),false,(81141/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(81141/200000)⟩, ⟨areaIndex (1,5,8),false,(119449/250000)⟩, ⟨areaIndex (0,2,8),false,(442781/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(8869/20000)⟩, ⟨areaIndex (3,4,5),false,(243283/1000000)⟩, ⟨areaIndex (1,2,3),true,(14129/62500)⟩,
   ⟨areaIndex (4,5,7),true,(386917/1000000)⟩, ⟨areaIndex (3,5,7),true,(197771/500000)⟩, ⟨areaIndex (2,5,8),true,(162197/500000)⟩,
   ⟨areaIndex (2,3,5),true,(756717/1000000)⟩, ⟨areaIndex (1,4,5),true,(23011/40000)⟩, ⟨areaIndex (1,3,8),true,(312257/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[237, 31, 268, 19, 239, 5],⟨areaIndex (1,3,8),false,(408767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,1, true⟩,[3, 246, 28, 22, 241, 4],⟨areaIndex (0,1,7),false,(39651/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[4, 247, 29, 23, 39, 2],⟨areaIndex (2,5,7),false,(169389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[199, 10, 250, 25, 197, 7],⟨areaIndex (3,4,7),false,(51303/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[200, 34, 12, 35, 24, 43, 278],⟨areaIndex (0,1,8),true,(341819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[201, 35, 13, 36, 201],⟨areaIndex (2,3,8),false,(90343/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 31, 251, 253, 255, 35],⟨areaIndex (2,4,7),true,(40661/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[7, 32, 252, 254, 7],⟨areaIndex (5,7,8),false,(43941/200000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 276, 19],⟨areaIndex (0,1,3),true,(186769/250000)⟩⟩, .regular ⟨.polynomial 35,[4, 33, 264],⟨areaIndex (0,1,4),true,(555153/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[29, 278, 41],⟨areaIndex (0,2,3),true,(92657/125000)⟩⟩, .regular ⟨.polynomial 55,[31, 276, 285, 30, 14],⟨areaIndex (0,2,5),true,(119007/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(119007/1000000)⟩, ⟨areaIndex (0,2,3),true,(92657/125000)⟩, ⟨areaIndex (0,1,4),true,(555153/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(186769/250000)⟩, ⟨areaIndex (5,7,8),false,(43941/200000)⟩, ⟨areaIndex (2,4,7),true,(40661/200000)⟩,
   ⟨areaIndex (2,3,8),false,(90343/200000)⟩, ⟨areaIndex (0,1,8),true,(341819/1000000)⟩, ⟨areaIndex (3,4,7),false,(51303/200000)⟩,
   ⟨areaIndex (2,5,7),false,(169389/1000000)⟩, ⟨areaIndex (0,1,7),false,(39651/100000)⟩, ⟨areaIndex (1,3,8),false,(408767/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 3,[3, 278, 286, 281, 250],⟨areaIndex (0,3,5),true,(99881/1000000)⟩⟩, .regular ⟨.polynomial 59,[33, 21, 1, 27, 15],⟨areaIndex (1,2,5),true,(255289/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[5, 258, 1, 27, 246],⟨areaIndex (0,3,4),true,(106447/1000000)⟩⟩, .regular ⟨.polynomial 40,[33, 271, 32, 274, 13],⟨areaIndex (3,4,7),true,(166881/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[275, 9, 272, 38, 12],⟨areaIndex (1,2,7),true,(168659/1000000)⟩⟩, .regular ⟨.polynomial 60,[276, 23, 273, 24, 13],⟨areaIndex (1,5,7),true,(283681/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[37, 29, 286, 32, 21],⟨areaIndex (2,3,8),true,(39469/125000)⟩⟩, .regular ⟨.polynomial 65,[287, 27, 284, 0, 21],⟨areaIndex (3,5,8),true,(134453/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[28, 262, 265, 206, 12],⟨areaIndex (2,4,8),true,(101573/500000)⟩⟩, .regular ⟨.polynomial 42,[7, 289, 29, 12, 35, 8, 258],⟨areaIndex (1,5,8),true,(336217/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[43, 277, 267, 12, 41, 278, 257],⟨areaIndex (0,7,8),true,(28451/200000)⟩⟩, .regular ⟨.polynomial 45,[45, 278, 268, 36, 4, 279, 258],⟨areaIndex (3,7,8),true,(32493/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(32493/250000)⟩, ⟨areaIndex (0,7,8),true,(28451/200000)⟩, ⟨areaIndex (1,5,8),true,(336217/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(101573/500000)⟩, ⟨areaIndex (3,5,8),true,(134453/1000000)⟩, ⟨areaIndex (2,3,8),true,(39469/125000)⟩,
   ⟨areaIndex (1,5,7),true,(283681/1000000)⟩, ⟨areaIndex (1,2,7),true,(168659/1000000)⟩, ⟨areaIndex (3,4,7),true,(166881/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(106447/1000000)⟩, ⟨areaIndex (1,2,5),true,(255289/1000000)⟩, ⟨areaIndex (0,3,5),true,(99881/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 12,[271, 279, 269, 34, 32, 280, 259],⟨areaIndex (5,7,8),true,(139271/1000000)⟩⟩, .regular ⟨.polynomial 66,[14, 278, 293, 8, 44, 284, 19],⟨areaIndex (0,1,7),true,(64623/250000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 34, 269, 14, 294, 275, 222],⟨areaIndex (0,4,8),true,(121433/1000000)⟩⟩, .regular ⟨.polynomial 15,[18, 272, 38, 48, 295, 10, 30],⟨areaIndex (2,3,7),true,(271731/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[302, 273, 293, 11, 23, 275, 29],⟨areaIndex (0,2,7),true,(117463/1000000)⟩⟩, .regular ⟨.polynomial 47,[24, 31, 43],⟨areaIndex (0,1,2),true,(244177/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 7, 275],⟨areaIndex (0,2,8),true,(176359/500000)⟩⟩, .regular ⟨.polynomial 48,[299, 8, 7],⟨areaIndex (0,3,7),true,(365227/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 9, 274],⟨areaIndex (0,4,7),true,(22293/62500)⟩⟩, .regular ⟨.polynomial 67,[47, 32, 14],⟨areaIndex (1,2,3),true,(63031/250000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 16, 31],⟨areaIndex (1,2,5),true,(282951/1000000)⟩⟩, .regular ⟨.polynomial 22,[18, 288, 280],⟨areaIndex (1,2,8),true,(354659/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(354659/1000000)⟩, ⟨areaIndex (1,2,5),true,(282951/1000000)⟩, ⟨areaIndex (1,2,3),true,(63031/250000)⟩,
   ⟨areaIndex (0,4,7),true,(22293/62500)⟩, ⟨areaIndex (0,3,7),true,(365227/1000000)⟩, ⟨areaIndex (0,2,8),true,(176359/500000)⟩,
   ⟨areaIndex (0,1,2),true,(244177/1000000)⟩, ⟨areaIndex (0,2,7),true,(117463/1000000)⟩, ⟨areaIndex (2,3,7),true,(271731/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(121433/1000000)⟩, ⟨areaIndex (0,1,7),true,(64623/250000)⟩, ⟨areaIndex (5,7,8),true,(139271/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 23,[295, 292, 20],⟨areaIndex (1,3,4),true,(352881/1000000)⟩⟩, .regular ⟨.polynomial 24,[296, 290, 13],⟨areaIndex (1,3,8),true,(78993/250000)⟩⟩,
   .regular ⟨.polynomial 49,[293, 16, 224],⟨areaIndex (1,4,5),true,(29237/50000)⟩⟩, .regular ⟨.polynomial 53,[20, 47, 19],⟨areaIndex (2,3,5),true,(774599/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[287, 285, 15],⟨areaIndex (2,5,8),true,(325271/1000000)⟩⟩, .regular ⟨.polynomial 54,[21, 17, 16],⟨areaIndex (3,5,7),true,(25231/62500)⟩⟩,
   .regular ⟨.polynomial 27,[228, 284, 17],⟨areaIndex (4,5,7),true,(193897/500000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,5),false,(225401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[283, 303, 12, 18, 283],⟨areaIndex (0,1,7),false,(4881/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[284, 7, 313, 40, 284],⟨areaIndex (0,1,8),false,(87947/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[285, 8, 314, 41, 16, 283],⟨areaIndex (0,2,8),false,(21821/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[286, 9, 315, 42, 321, 279],⟨areaIndex (1,5,8),false,(4731/10000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(4731/10000)⟩, ⟨areaIndex (0,2,8),false,(21821/50000)⟩, ⟨areaIndex (0,1,8),false,(87947/200000)⟩,
   ⟨areaIndex (0,1,7),false,(4881/12500)⟩, ⟨areaIndex (3,4,5),false,(225401/1000000)⟩, ⟨areaIndex (4,5,7),true,(193897/500000)⟩,
   ⟨areaIndex (3,5,7),true,(25231/62500)⟩, ⟨areaIndex (2,5,8),true,(325271/1000000)⟩, ⟨areaIndex (2,3,5),true,(774599/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(29237/50000)⟩, ⟨areaIndex (1,3,8),true,(78993/250000)⟩, ⟨areaIndex (1,3,4),true,(352881/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[287, 10, 316, 43, 36, 13, 244],⟨areaIndex (2,5,8),false,(394627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[286, 30, 317, 18, 288, 15],⟨areaIndex (1,3,8),false,(199659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[3, 295, 27, 21, 38, 1],⟨areaIndex (2,5,7),false,(156541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,3, true⟩,[1, 27, 304, 310, 1],⟨areaIndex (1,3,7),false,(88173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[248, 10, 299, 24, 246, 8],⟨areaIndex (3,4,7),false,(125239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[249, 33, 12, 34, 23, 44, 327],⟨areaIndex (0,1,8),true,(349977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[250, 34, 13, 35, 250],⟨areaIndex (2,3,8),false,(111819/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 30, 300, 302, 304, 34],⟨areaIndex (2,4,7),true,(105713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[7, 31, 301, 303, 7],⟨areaIndex (5,7,8),false,(208627/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 325, 19],⟨areaIndex (0,1,3),true,(758949/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 31, 313],⟨areaIndex (0,1,4),true,(56441/100000)⟩⟩, .regular ⟨.polynomial 63,[28, 327, 40],⟨areaIndex (0,2,3),true,(76147/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(76147/100000)⟩, ⟨areaIndex (0,1,4),true,(56441/100000)⟩, ⟨areaIndex (0,1,3),true,(758949/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(208627/1000000)⟩, ⟨areaIndex (2,4,7),true,(105713/500000)⟩, ⟨areaIndex (2,3,8),false,(111819/250000)⟩,
   ⟨areaIndex (0,1,8),true,(349977/1000000)⟩, ⟨areaIndex (3,4,7),false,(125239/500000)⟩, ⟨areaIndex (1,3,7),false,(88173/500000)⟩,
   ⟨areaIndex (2,5,7),false,(156541/1000000)⟩, ⟨areaIndex (1,3,8),false,(199659/500000)⟩, ⟨areaIndex (2,5,8),false,(394627/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 55,[30, 325, 334, 29, 14],⟨areaIndex (0,2,5),true,(126237/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 327, 335, 46, 299],⟨areaIndex (0,3,5),true,(101317/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[4, 306, 0, 25, 294],⟨areaIndex (0,3,4),true,(108513/1000000)⟩⟩, .regular ⟨.polynomial 40,[31, 319, 30, 322, 18],⟨areaIndex (3,4,7),true,(171937/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[323, 8, 320, 36, 11],⟨areaIndex (1,2,7),true,(179391/1000000)⟩⟩, .regular ⟨.polynomial 60,[324, 22, 321, 23, 12],⟨areaIndex (1,5,7),true,(18367/62500)⟩⟩,
   .regular ⟨.polynomial 68,[313, 308, 311, 23, 9],⟨areaIndex (2,4,7),true,(53581/250000)⟩⟩, .regular ⟨.polynomial 51,[36, 29, 335, 31, 21],⟨areaIndex (2,3,8),true,(328453/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[336, 27, 333, 0, 21],⟨areaIndex (3,5,8),true,(69653/500000)⟩⟩, .regular ⟨.polynomial 56,[28, 311, 314, 255, 12],⟨areaIndex (2,4,8),true,(53581/250000)⟩⟩,
   .regular ⟨.polynomial 11,[41, 325, 315, 11, 39, 326, 305],⟨areaIndex (0,7,8),true,(2268/15625)⟩⟩, .regular ⟨.polynomial 45,[43, 326, 316, 34, 3, 327, 306],⟨areaIndex (3,7,8),true,(66857/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(66857/500000)⟩, ⟨areaIndex (0,7,8),true,(2268/15625)⟩, ⟨areaIndex (2,4,8),true,(53581/250000)⟩,
   ⟨areaIndex (3,5,8),true,(69653/500000)⟩, ⟨areaIndex (2,3,8),true,(328453/1000000)⟩, ⟨areaIndex (2,4,7),true,(53581/250000)⟩,
   ⟨areaIndex (1,5,7),true,(18367/62500)⟩, ⟨areaIndex (1,2,7),true,(179391/1000000)⟩, ⟨areaIndex (3,4,7),true,(171937/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(108513/1000000)⟩, ⟨areaIndex (0,3,5),true,(101317/1000000)⟩, ⟨areaIndex (0,2,5),true,(126237/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 12,[319, 327, 317, 33, 31, 328, 307],⟨areaIndex (5,7,8),true,(70361/500000)⟩⟩, .regular ⟨.polynomial 66,[13, 326, 341, 8, 42, 332, 18],⟨areaIndex (0,1,7),true,(268967/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 33, 317, 13, 342, 323, 270],⟨areaIndex (0,4,8),true,(61509/500000)⟩⟩, .regular ⟨.polynomial 15,[17, 320, 37, 46, 343, 10, 29],⟨areaIndex (2,3,7),true,(282853/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[350, 321, 341, 11, 22, 323, 28],⟨areaIndex (0,2,7),true,(61171/500000)⟩⟩, .regular ⟨.polynomial 47,[23, 30, 41],⟨areaIndex (0,1,2),true,(33527/125000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 7, 323],⟨areaIndex (0,2,8),true,(180247/500000)⟩⟩, .regular ⟨.polynomial 48,[347, 8, 7],⟨areaIndex (0,3,7),true,(185933/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 9, 322],⟨areaIndex (0,4,7),true,(36117/100000)⟩⟩, .regular ⟨.polynomial 69,[16, 29, 5],⟨areaIndex (1,2,3),true,(142949/500000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 16, 31],⟨areaIndex (1,2,5),true,(158361/500000)⟩⟩, .regular ⟨.polynomial 22,[18, 336, 328],⟨areaIndex (1,2,8),true,(365391/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(365391/1000000)⟩, ⟨areaIndex (1,2,5),true,(158361/500000)⟩, ⟨areaIndex (1,2,3),true,(142949/500000)⟩,
   ⟨areaIndex (0,4,7),true,(36117/100000)⟩, ⟨areaIndex (0,3,7),true,(185933/500000)⟩, ⟨areaIndex (0,2,8),true,(180247/500000)⟩,
   ⟨areaIndex (0,1,2),true,(33527/125000)⟩, ⟨areaIndex (0,2,7),true,(61171/500000)⟩, ⟨areaIndex (2,3,7),true,(282853/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(61509/500000)⟩, ⟨areaIndex (0,1,7),true,(268967/1000000)⟩, ⟨areaIndex (5,7,8),true,(70361/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 23,[343, 340, 20],⟨areaIndex (1,3,4),true,(357937/1000000)⟩⟩, .regular ⟨.polynomial 24,[344, 338, 13],⟨areaIndex (1,3,8),true,(159857/500000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 45, 17],⟨areaIndex (2,3,5),true,(79303/100000)⟩⟩, .regular ⟨.polynomial 25,[20, 334, 44],⟨areaIndex (2,4,5),true,(347559/500000)⟩⟩,
   .regular ⟨.polynomial 26,[335, 333, 15],⟨areaIndex (2,5,8),true,(163361/500000)⟩⟩, .regular ⟨.polynomial 54,[20, 17, 16],⟨areaIndex (3,5,7),true,(206871/500000)⟩⟩,
   .regular ⟨.polynomial 27,[276, 332, 17],⟨areaIndex (4,5,7),true,(77849/200000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (3,4,5),false,(20697/100000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(152441/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[332, 352, 13, 19, 332],⟨areaIndex (0,1,7),false,(383841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[333, 8, 362, 40, 333],⟨areaIndex (0,1,8),false,(435993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[334, 9, 363, 41, 17, 332],⟨areaIndex (0,2,8),false,(107461/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(107461/250000)⟩, ⟨areaIndex (0,1,8),false,(435993/1000000)⟩, ⟨areaIndex (0,1,7),false,(383841/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(152441/500000)⟩, ⟨areaIndex (3,4,5),false,(20697/100000)⟩, ⟨areaIndex (4,5,7),true,(77849/200000)⟩,
   ⟨areaIndex (3,5,7),true,(206871/500000)⟩, ⟨areaIndex (2,5,8),true,(163361/500000)⟩, ⟨areaIndex (2,4,5),true,(347559/500000)⟩,
   ⟨areaIndex (2,3,5),true,(79303/100000)⟩, ⟨areaIndex (1,3,8),true,(159857/500000)⟩, ⟨areaIndex (1,3,4),true,(357937/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[335, 10, 364, 42, 370, 328],⟨areaIndex (1,5,8),false,(468369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[336, 11, 365, 43, 36, 14, 293],⟨areaIndex (2,5,8),false,(383679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[335, 30, 366, 19, 337, 16],⟨areaIndex (1,3,8),false,(194211/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,3, true⟩,[336, 31, 367, 20, 336],⟨areaIndex (2,3,8),false,(55057/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[337, 32, 368, 21, 366, 12, 344],⟨areaIndex (4,5,8),true,(155639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[5, 346, 30, 24, 40, 3],⟨areaIndex (2,5,7),false,(143793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[298, 12, 349, 26, 9, 10],⟨areaIndex (3,4,7),false,(243087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[299, 34, 14, 35, 25, 45, 377],⟨areaIndex (0,1,8),true,(359801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,8, false⟩,[6, 31, 349, 351, 8, 369],⟨areaIndex (0,7,8),false,(99461/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 32, 350, 352, 17, 35],⟨areaIndex (2,4,7),true,(220439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[8, 33, 351, 353, 8],⟨areaIndex (5,7,8),false,(197679/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 375, 21],⟨areaIndex (0,1,3),true,(154503/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(154503/200000)⟩, ⟨areaIndex (5,7,8),false,(197679/1000000)⟩, ⟨areaIndex (2,4,7),true,(220439/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(99461/500000)⟩, ⟨areaIndex (0,1,8),true,(359801/1000000)⟩, ⟨areaIndex (3,4,7),false,(243087/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(143793/1000000)⟩, ⟨areaIndex (4,5,8),true,(155639/1000000)⟩, ⟨areaIndex (2,3,8),false,(55057/125000)⟩,
   ⟨areaIndex (1,3,8),false,(194211/500000)⟩, ⟨areaIndex (2,5,8),false,(383679/1000000)⟩, ⟨areaIndex (1,5,8),false,(468369/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 35,[4, 33, 363],⟨areaIndex (0,1,4),true,(575819/1000000)⟩⟩, .regular ⟨.polynomial 63,[30, 377, 41],⟨areaIndex (0,2,3),true,(781947/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[42, 21, 41],⟨areaIndex (2,3,5),true,(794481/1000000)⟩⟩, .regular ⟨.polynomial 71,[5, 358, 20],⟨areaIndex (2,4,5),true,(175671/250000)⟩⟩,
   .regular ⟨.polynomial 72,[11, 354, 39],⟨areaIndex (4,5,7),true,(389361/1000000)⟩⟩, .regular ⟨.polynomial 55,[35, 378, 387, 34, 18],⟨areaIndex (0,2,5),true,(134107/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 380, 388, 51, 352],⟨areaIndex (0,3,5),true,(103147/1000000)⟩⟩, .regular ⟨.polynomial 64,[7, 359, 0, 30, 347],⟨areaIndex (0,3,4),true,(110991/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[36, 372, 35, 375, 22],⟨areaIndex (3,4,7),true,(35521/200000)⟩⟩, .regular ⟨.polynomial 73,[40, 359, 36, 362, 12],⟨areaIndex (2,4,7),true,(226051/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[377, 0, 374, 42, 15],⟨areaIndex (1,2,7),true,(24337/125000)⟩⟩, .regular ⟨.polynomial 60,[378, 6, 375, 29, 16],⟨areaIndex (1,5,7),true,(1229/4000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(1229/4000)⟩, ⟨areaIndex (1,2,7),true,(24337/125000)⟩, ⟨areaIndex (2,4,7),true,(226051/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(35521/200000)⟩, ⟨areaIndex (0,3,4),true,(110991/1000000)⟩, ⟨areaIndex (0,3,5),true,(103147/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(134107/1000000)⟩, ⟨areaIndex (4,5,7),true,(389361/1000000)⟩, ⟨areaIndex (2,4,5),true,(175671/250000)⟩,
   ⟨areaIndex (2,3,5),true,(794481/1000000)⟩, ⟨areaIndex (0,2,3),true,(781947/1000000)⟩, ⟨areaIndex (0,1,4),true,(575819/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 68,[367, 362, 365, 7, 13],⟨areaIndex (2,4,7),true,(226931/1000000)⟩⟩, .regular ⟨.polynomial 51,[42, 35, 389, 37, 26],⟨areaIndex (2,3,8),true,(34229/100000)⟩⟩,
   .regular ⟨.polynomial 65,[390, 33, 387, 0, 26],⟨areaIndex (3,5,8),true,(28949/200000)⟩⟩, .regular ⟨.polynomial 56,[34, 365, 368, 22, 16],⟨areaIndex (2,4,8),true,(226931/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[47, 379, 369, 15, 45, 380, 359],⟨areaIndex (0,7,8),true,(148529/1000000)⟩⟩, .regular ⟨.polynomial 11,[48, 380, 370, 16, 46, 381, 20],⟨areaIndex (1,2,4),true,(247471/500000)⟩⟩,
   .regular ⟨.polynomial 74,[15, 381, 3, 0, 37, 41, 26],⟨areaIndex (1,4,5),true,(595911/1000000)⟩⟩, .regular ⟨.polynomial 45,[51, 382, 372, 42, 5, 383, 362],⟨areaIndex (3,7,8),true,(5517/40000)⟩⟩,
   .regular ⟨.polynomial 12,[375, 383, 373, 1, 39, 384, 363],⟨areaIndex (5,7,8),true,(142493/1000000)⟩⟩, .regular ⟨.polynomial 66,[19, 382, 397, 10, 50, 388, 29],⟨areaIndex (0,1,7),true,(282329/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 41, 373, 16, 398, 18, 326],⟨areaIndex (0,4,8),true,(62891/500000)⟩⟩, .regular ⟨.polynomial 15,[23, 376, 45, 54, 399, 12, 36],⟨areaIndex (2,3,7),true,(11841/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(11841/40000)⟩, ⟨areaIndex (0,4,8),true,(62891/500000)⟩, ⟨areaIndex (0,1,7),true,(282329/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(142493/1000000)⟩, ⟨areaIndex (3,7,8),true,(5517/40000)⟩, ⟨areaIndex (1,4,5),true,(595911/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(247471/500000)⟩, ⟨areaIndex (0,7,8),true,(148529/1000000)⟩, ⟨areaIndex (2,4,8),true,(226931/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(28949/200000)⟩, ⟨areaIndex (2,3,8),true,(34229/100000)⟩, ⟨areaIndex (2,4,7),true,(226931/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 57,[406, 377, 397, 13, 28, 379, 35],⟨areaIndex (0,2,7),true,(128567/1000000)⟩⟩, .regular ⟨.polynomial 47,[29, 37, 49],⟨areaIndex (0,1,2),true,(73837/250000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 9, 379],⟨areaIndex (0,2,8),true,(23131/62500)⟩⟩, .regular ⟨.polynomial 48,[403, 10, 7],⟨areaIndex (0,3,7),true,(189727/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 11, 378],⟨areaIndex (0,4,7),true,(367311/1000000)⟩⟩, .regular ⟨.polynomial 61,[18, 17, 35],⟨areaIndex (1,2,5),true,(358153/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 391, 383],⟨areaIndex (1,2,8),true,(47587/125000)⟩⟩, .regular ⟨.polynomial 23,[398, 395, 22],⟨areaIndex (1,3,4),true,(72721/200000)⟩⟩,
   .regular ⟨.polynomial 24,[399, 393, 12],⟨areaIndex (1,3,8),true,(12957/40000)⟩⟩, .regular ⟨.polynomial 53,[19, 52, 18],⟨areaIndex (2,3,5),true,(813757/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 389, 29],⟨areaIndex (2,4,5),true,(177323/250000)⟩⟩, .regular ⟨.polynomial 26,[390, 388, 14],⟨areaIndex (2,5,8),true,(328493/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(328493/1000000)⟩, ⟨areaIndex (2,4,5),true,(177323/250000)⟩, ⟨areaIndex (2,3,5),true,(813757/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(12957/40000)⟩, ⟨areaIndex (1,3,4),true,(72721/200000)⟩, ⟨areaIndex (1,2,8),true,(47587/125000)⟩,
   ⟨areaIndex (1,2,5),true,(358153/1000000)⟩, ⟨areaIndex (0,4,7),true,(367311/1000000)⟩, ⟨areaIndex (0,3,7),true,(189727/500000)⟩,
   ⟨areaIndex (0,2,8),true,(23131/62500)⟩, ⟨areaIndex (0,1,2),true,(73837/250000)⟩, ⟨areaIndex (0,2,7),true,(128567/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 54,[21, 16, 15],⟨areaIndex (3,5,7),true,(425163/1000000)⟩⟩, .regular ⟨.polynomial 27,[44, 387, 16],⟨areaIndex (4,5,7),true,(97783/250000)⟩⟩,
   .support 75 ⟨areaIndex (1,3,4), areaIndex (1,3,8), areaIndex (3,4,8), (2697/5000)⟩ [6, 47] ⟨areaIndex (3,4,8),true,(25443/250000)⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (3,4,5),false,(186243/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (2,3,4),false,(72677/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[388, 408, 13, 19, 388],⟨areaIndex (0,1,7),false,(376253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[389, 409, 14, 20, 424, 382],⟨areaIndex (1,5,7),false,(84847/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[390, 10, 419, 47, 390],⟨areaIndex (0,1,8),false,(215891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[391, 11, 420, 48, 18, 389],⟨areaIndex (0,2,8),false,(105609/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[392, 12, 421, 49, 393, 389],⟨areaIndex (1,2,8),false,(12703/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[393, 13, 422, 50, 428, 386],⟨areaIndex (1,5,8),false,(92609/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[394, 14, 423, 51, 41, 17, 351],⟨areaIndex (2,5,8),false,(5797/15625)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(5797/15625)⟩, ⟨areaIndex (1,5,8),false,(92609/200000)⟩, ⟨areaIndex (1,2,8),false,(12703/25000)⟩,
   ⟨areaIndex (0,2,8),false,(105609/250000)⟩, ⟨areaIndex (0,1,8),false,(215891/500000)⟩, ⟨areaIndex (1,5,7),false,(84847/200000)⟩,
   ⟨areaIndex (0,1,7),false,(376253/1000000)⟩, ⟨areaIndex (2,3,4),false,(72677/250000)⟩, ⟨areaIndex (3,4,5),false,(186243/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25443/250000)⟩, ⟨areaIndex (4,5,7),true,(97783/250000)⟩, ⟨areaIndex (3,5,7),true,(425163/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,3, true⟩,[393, 34, 424, 21, 393],⟨areaIndex (2,3,8),false,(215427/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[394, 35, 425, 22, 423, 14, 401],⟨areaIndex (4,5,8),true,(78557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[5, 403, 33, 25, 44, 2],⟨areaIndex (2,5,7),false,(1617/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,2, true⟩,[5, 404, 412, 40, 5],⟨areaIndex (1,2,7),false,(8053/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[356, 15, 407, 28, 11, 12],⟨areaIndex (3,4,7),false,(45361/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[357, 38, 17, 39, 27, 53, 435],⟨areaIndex (0,1,8),true,(74279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,8, false⟩,[6, 33, 407, 409, 9, 427],⟨areaIndex (0,7,8),false,(93671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 34, 408, 410, 20, 39],⟨areaIndex (2,4,7),true,(234681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[8, 35, 409, 411, 7, 41],⟨areaIndex (3,7,8),false,(22321/125000)⟩⟩, .regular ⟨.polynomial 1,[3, 433, 24],⟨areaIndex (0,1,3),true,(4927/6250)⟩⟩,
   .regular ⟨.polynomial 63,[31, 434, 44],⟨areaIndex (0,2,3),true,(402693/500000)⟩⟩, .regular ⟨.polynomial 76,[48, 423, 3],⟨areaIndex (1,2,4),true,(522377/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(522377/1000000)⟩, ⟨areaIndex (0,2,3),true,(402693/500000)⟩, ⟨areaIndex (0,1,3),true,(4927/6250)⟩,
   ⟨areaIndex (3,7,8),false,(22321/125000)⟩, ⟨areaIndex (2,4,7),true,(234681/1000000)⟩, ⟨areaIndex (0,7,8),false,(93671/500000)⟩,
   ⟨areaIndex (0,1,8),true,(74279/200000)⟩, ⟨areaIndex (3,4,7),false,(45361/200000)⟩, ⟨areaIndex (1,2,7),false,(8053/25000)⟩,
   ⟨areaIndex (2,5,7),false,(1617/12500)⟩, ⟨areaIndex (4,5,8),true,(78557/500000)⟩, ⟨areaIndex (2,3,8),false,(215427/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 70,[46, 24, 45],⟨areaIndex (2,3,5),true,(101941/125000)⟩⟩, .regular ⟨.polynomial 71,[5, 416, 23],⟨areaIndex (2,4,5),true,(718813/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[12, 412, 41],⟨areaIndex (4,5,7),true,(392607/1000000)⟩⟩, .regular ⟨.polynomial 55,[37, 436, 445, 36, 19],⟨areaIndex (0,2,5),true,(143327/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[38, 28, 0, 33, 19],⟨areaIndex (1,2,5),true,(22427/62500)⟩⟩, .regular ⟨.polynomial 77,[6, 420, 1, 41, 369],⟨areaIndex (0,2,7),true,(129359/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 430, 37, 433, 13],⟨areaIndex (0,1,7),true,(153103/500000)⟩⟩, .regular ⟨.polynomial 40,[39, 431, 38, 434, 25],⟨areaIndex (3,4,7),true,(9229/50000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 15, 40, 432, 39],⟨areaIndex (1,3,7),false,(34063/250000)⟩⟩, .regular ⟨.polynomial 73,[3, 419, 40, 422, 14],⟨areaIndex (2,4,7),true,(61639/250000)⟩⟩,
   .regular ⟨.polynomial 41,[437, 0, 434, 46, 17],⟨areaIndex (1,2,7),true,(111241/500000)⟩⟩, .regular ⟨.polynomial 60,[438, 8, 435, 34, 18],⟨areaIndex (1,5,7),true,(335321/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(335321/1000000)⟩, ⟨areaIndex (1,2,7),true,(111241/500000)⟩, ⟨areaIndex (2,4,7),true,(61639/250000)⟩,
   ⟨areaIndex (1,3,7),false,(34063/250000)⟩, ⟨areaIndex (3,4,7),true,(9229/50000)⟩, ⟨areaIndex (0,1,7),true,(153103/500000)⟩,
   ⟨areaIndex (0,2,7),true,(129359/1000000)⟩, ⟨areaIndex (1,2,5),true,(22427/62500)⟩, ⟨areaIndex (0,2,5),true,(143327/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(392607/1000000)⟩, ⟨areaIndex (2,4,5),true,(718813/1000000)⟩, ⟨areaIndex (2,3,5),true,(101941/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 78,[439, 422, 436, 52, 19],⟨areaIndex (1,7,8),true,(94689/1000000)⟩⟩, .regular ⟨.polynomial 79,[49, 423, 426, 5, 16],⟨areaIndex (2,4,7),true,(250303/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[47, 41, 450, 43, 30],⟨areaIndex (2,3,8),true,(89911/250000)⟩⟩, .regular ⟨.polynomial 80,[48, 36, 451, 59, 26],⟨areaIndex (0,4,8),true,(136403/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[452, 40, 449, 1, 31],⟨areaIndex (3,5,8),true,(75747/500000)⟩⟩, .regular ⟨.polynomial 9,[50, 427, 1, 430, 22],⟨areaIndex (2,4,8),true,(50287/200000)⟩⟩,
   .regular ⟨.polynomial 81,[0, 1, 42, 39, 29],⟨areaIndex (4,5,8),true,(166001/1000000)⟩⟩, .regular ⟨.polynomial 82,[20, 442, 455, 19, 52, 47, 30],⟨areaIndex (0,1,4),true,(37433/62500)⟩⟩,
   .regular ⟨.polynomial 11,[14, 443, 433, 0, 53, 444, 423],⟨areaIndex (0,7,8),true,(77051/500000)⟩⟩, .regular ⟨.polynomial 11,[15, 444, 434, 1, 54, 445, 26],⟨areaIndex (1,2,4),true,(545257/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[21, 445, 5, 0, 46, 50, 33],⟨areaIndex (1,4,5),true,(161243/250000)⟩⟩, .regular ⟨.polynomial 45,[59, 446, 436, 51, 8, 447, 426],⟨areaIndex (3,7,8),true,(143003/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(143003/1000000)⟩, ⟨areaIndex (1,4,5),true,(161243/250000)⟩, ⟨areaIndex (1,2,4),true,(545257/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(77051/500000)⟩, ⟨areaIndex (0,1,4),true,(37433/62500)⟩, ⟨areaIndex (4,5,8),true,(166001/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(50287/200000)⟩, ⟨areaIndex (3,5,8),true,(75747/500000)⟩, ⟨areaIndex (0,4,8),true,(136403/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(89911/250000)⟩, ⟨areaIndex (2,4,7),true,(250303/1000000)⟩, ⟨areaIndex (1,7,8),true,(94689/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 12,[439, 447, 437, 1, 48, 448, 427],⟨areaIndex (5,7,8),true,(18703/125000)⟩⟩, .regular ⟨.polynomial 83,[23, 452, 24, 449, 45, 33, 42],⟨areaIndex (2,3,4),true,(194941/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[28, 50, 53, 22, 462, 21, 390],⟨areaIndex (0,1,8),true,(37349/100000)⟩⟩, .regular ⟨.polynomial 15,[29, 440, 54, 21, 463, 16, 43],⟨areaIndex (2,3,7),true,(157379/500000)⟩⟩,
   .regular ⟨.polynomial 57,[470, 441, 461, 17, 1, 443, 41],⟨areaIndex (0,2,7),true,(17297/125000)⟩⟩, .regular ⟨.polynomial 84,[30, 439, 465, 15, 62, 21, 40],⟨areaIndex (0,4,7),true,(386421/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[1, 62, 2],⟨areaIndex (0,2,3),true,(208147/250000)⟩⟩, .regular ⟨.polynomial 85,[436, 2, 3],⟨areaIndex (0,3,7),false,(27551/62500)⟩⟩,
   .regular ⟨.polynomial 19,[3, 11, 445],⟨areaIndex (0,2,8),true,(192739/500000)⟩⟩, .regular ⟨.polynomial 86,[1, 3, 25],⟨areaIndex (0,3,4),true,(26037/200000)⟩⟩,
   .regular ⟨.polynomial 48,[470, 13, 10],⟨areaIndex (0,3,7),true,(78021/200000)⟩⟩, .regular ⟨.polynomial 69,[24, 26, 7],⟨areaIndex (1,2,3),true,(100247/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(100247/250000)⟩, ⟨areaIndex (0,3,7),true,(78021/200000)⟩, ⟨areaIndex (0,3,4),true,(26037/200000)⟩,
   ⟨areaIndex (0,2,8),true,(192739/500000)⟩, ⟨areaIndex (0,3,7),false,(27551/62500)⟩, ⟨areaIndex (0,2,3),true,(208147/250000)⟩,
   ⟨areaIndex (0,4,7),true,(386421/1000000)⟩, ⟨areaIndex (0,2,7),true,(17297/125000)⟩, ⟨areaIndex (2,3,7),true,(157379/500000)⟩,
   ⟨areaIndex (0,1,8),true,(37349/100000)⟩, ⟨areaIndex (2,3,4),true,(194941/1000000)⟩, ⟨areaIndex (5,7,8),true,(18703/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 61,[25, 24, 45],⟨areaIndex (1,2,5),true,(428443/1000000)⟩⟩, .regular ⟨.polynomial 23,[464, 461, 29],⟨areaIndex (1,3,4),true,(18529/50000)⟩⟩,
   .regular ⟨.polynomial 24,[465, 25, 14],⟨areaIndex (1,3,8),true,(82673/250000)⟩⟩, .regular ⟨.polynomial 26,[454, 452, 14],⟨areaIndex (2,5,8),true,(41953/125000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 16, 15],⟨areaIndex (3,5,7),true,(444121/1000000)⟩⟩, .regular ⟨.polynomial 31,[15],⟨areaIndex (2,4,5),false,(805059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[449, 469, 7, 35, 8, 4],⟨areaIndex (3,4,7),true,(184601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[450, 4, 479, 16, 12, 7],⟨areaIndex (2,3,8),true,(368351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[451, 5, 480, 17, 40, 7, 408],⟨areaIndex (2,5,8),false,(351413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,3, true⟩,[450, 1, 481, 12, 450],⟨areaIndex (2,3,8),false,(25967/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[4, 27, 6, 28, 4],⟨areaIndex (4,5,8),false,(109/500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[2, 22, 460, 462, 1, 30],⟨areaIndex (3,7,8),false,(77737/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(77737/500000)⟩, ⟨areaIndex (4,5,8),false,(109/500)⟩, ⟨areaIndex (2,3,8),false,(25967/62500)⟩,
   ⟨areaIndex (2,5,8),false,(351413/1000000)⟩, ⟨areaIndex (2,3,8),true,(368351/1000000)⟩, ⟨areaIndex (3,4,7),true,(184601/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(805059/1000000)⟩, ⟨areaIndex (3,5,7),true,(444121/1000000)⟩, ⟨areaIndex (2,5,8),true,(41953/125000)⟩,
   ⟨areaIndex (1,3,8),true,(82673/250000)⟩, ⟨areaIndex (1,3,4),true,(18529/50000)⟩, ⟨areaIndex (1,2,5),true,(428443/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[3, 23, 461, 463, 6, 1],⟨areaIndex (4,5,7),false,(436641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[0, 24, 459, 30, 6, 8],⟨areaIndex (3,7,8),true,(3157/20000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(3157/20000)⟩, ⟨areaIndex (4,5,7),false,(436641/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (3,7,8)) (low := (3157/20000))
    (high := (77737/500000)) hb38
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmppmmmStage1
