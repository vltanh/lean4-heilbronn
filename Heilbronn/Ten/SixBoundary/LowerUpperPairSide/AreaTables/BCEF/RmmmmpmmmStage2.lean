module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmmpmmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpmmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((225449/1000000),(334579/500000)), ((121341/1000000),(288139/1000000)), ((19211/40000),(881479/1000000)), ((34867/50000),(907/1000)), ((121341/1000000),(288139/1000000)), ((34867/50000),(123983/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((383027/1000000),(390327/500000)), ((3557/25000),(529943/1000000)), ((539161/1000000),(874969/1000000)), ((386869/1000000),(784263/1000000)), ((71/100),(1)), ((61173/500000),(548499/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,4),false,(422639069/500000000)⟩, ⟨areaIndex (1,4,5),false,(288139/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(344721649493/500000000000)⟩, ⟨areaIndex (1,3,5),false,(7668488417/7812500000)⟩, ⟨areaIndex (1,3,4),false,(878659/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(344722583/500000000)⟩, ⟨areaIndex (0,2,5),false,(135115745557/200000000000)⟩, ⟨areaIndex (0,2,4),false,(37385554517/50000000000)⟩,
   ⟨areaIndex (0,2,3),false,(439405364159/500000000000)⟩, ⟨areaIndex (0,1,9),false,(654517116281/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(288139/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(368844778019/500000000000)⟩, ⟨areaIndex (0,1,2),false,(127163105951/250000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(7766330439/62500000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(34867/50000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(121341/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(34867/50000)⟩, ⟨areaIndex (1,3,4),true,(711861/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(24017/125000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(249538703719/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(131155221981/500000000000)⟩, ⟨areaIndex (0,2,4),true,(60022860607/250000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(141140172509/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(121341/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (422639069/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (288139/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (344721649493/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (7668488417/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (878659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (344722583/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (135115745557/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (37385554517/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (439405364159/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (654517116281/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (288139/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (368844778019/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (127163105951/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (7766330439/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (34867/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (121341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (34867/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (711861/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (24017/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (249538703719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (131155221981/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (60022860607/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (141140172509/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (121341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 2 4 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 1 3 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 7 1 3 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 8 0 1 3 4

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 8 9 0 1 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,3,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,4,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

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

def relation23 : Relation := .fan (0,3,7) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,3,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,4,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 3 4 5 8 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 1 5 0 2 3 4

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 7 1 3 4 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 7 0 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,4,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 4 7 1 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 9 0 1 3 4

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,2,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,4,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,2,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (3,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 8 1 2 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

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
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[46, 42, 32],⟨areaIndex (0,1,3),true,(16357/50000)⟩⟩, .regular ⟨.polynomial 1,[6, 33, 19],⟨areaIndex (1,4,8),false,(692659/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 43, 49, 46, 13],⟨areaIndex (0,2,5),true,(26877/250000)⟩⟩, .regular ⟨.polynomial 3,[48, 25, 47, 28, 4],⟨areaIndex (0,2,7),true,(102771/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 36, 46, 39, 16],⟨areaIndex (3,4,8),true,(122813/1000000)⟩⟩, .regular ⟨.polynomial 5,[53, 24, 46, 40, 7],⟨areaIndex (0,3,4),true,(10757/40000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 25, 47, 40, 8],⟨areaIndex (0,3,5),true,(25509/100000)⟩⟩, .regular ⟨.polynomial 7,[29, 39, 27, 42, 28, 40, 13],⟨areaIndex (4,7,8),true,(146203/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 29, 40, 52, 50, 46, 9],⟨areaIndex (0,1,8),true,(155533/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 29, 4, 46, 41, 31, 7],⟨areaIndex (2,3,7),true,(62277/500000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 2, 4, 40, 58, 27, 15],⟨areaIndex (0,7,8),true,(4787/50000)⟩⟩, .regular ⟨.polynomial 11,[10, 25, 5, 39, 59, 27, 16],⟨areaIndex (0,8,9),true,(6643/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(6643/50000)⟩, ⟨areaIndex (0,7,8),true,(4787/50000)⟩, ⟨areaIndex (2,3,7),true,(62277/500000)⟩,
   ⟨areaIndex (0,1,8),true,(155533/1000000)⟩, ⟨areaIndex (4,7,8),true,(146203/1000000)⟩, ⟨areaIndex (0,3,5),true,(25509/100000)⟩,
   ⟨areaIndex (0,3,4),true,(10757/40000)⟩, ⟨areaIndex (3,4,8),true,(122813/1000000)⟩, ⟨areaIndex (0,2,7),true,(102771/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(26877/250000)⟩, ⟨areaIndex (1,4,8),false,(692659/1000000)⟩, ⟨areaIndex (0,1,3),true,(16357/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 54, 44],⟨areaIndex (0,1,3),true,(341533/1000000)⟩⟩, .regular ⟨.polynomial 13,[55, 2, 30],⟨areaIndex (0,3,7),true,(14087/50000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 2, 30],⟨areaIndex (0,3,9),true,(15943/50000)⟩⟩, .regular ⟨.polynomial 15,[52, 48, 5],⟨areaIndex (1,2,3),true,(155277/500000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 6, 38],⟨areaIndex (3,4,7),false,(25109/40000)⟩⟩, .regular ⟨.polynomial 17,[39, 37, 9],⟨areaIndex (2,4,8),true,(332203/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 35, 10],⟨areaIndex (3,4,7),true,(11313/31250)⟩⟩, .regular ⟨.polynomial 19,[14, 35, 33],⟨areaIndex (3,4,9),true,(308813/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(155277/500000)⟩⟩, .regular ⟨.polynomial 21,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 22,[49],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[35, 55, 65, 14, 72, 32],⟨areaIndex (0,2,8),false,(129101/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(129101/200000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(155277/500000)⟩, ⟨areaIndex (3,4,9),true,(308813/1000000)⟩, ⟨areaIndex (3,4,7),true,(11313/31250)⟩,
   ⟨areaIndex (2,4,8),true,(332203/1000000)⟩, ⟨areaIndex (3,4,7),false,(25109/40000)⟩, ⟨areaIndex (1,2,3),true,(155277/500000)⟩,
   ⟨areaIndex (0,3,9),true,(15943/50000)⟩, ⟨areaIndex (0,3,7),true,(14087/50000)⟩, ⟨areaIndex (0,1,3),true,(341533/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[36, 56, 66, 15, 37, 30],⟨areaIndex (1,2,8),false,(115947/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[37, 57, 67, 16, 73, 30],⟨areaIndex (1,4,8),false,(320909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[38, 58, 68, 17, 71, 10],⟨areaIndex (2,3,8),true,(126643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[39, 59, 69, 18, 71, 65, 28],⟨areaIndex (2,4,8),false,(577661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[40, 60, 70, 19, 22, 63],⟨areaIndex (3,4,8),true,(61823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[41, 61, 71, 20, 22, 63],⟨areaIndex (3,5,8),true,(15009/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[42, 62, 72, 21, 71, 61, 49],⟨areaIndex (4,5,8),true,(24143/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 51, 20, 27, 16, 55, 47],⟨areaIndex (3,7,9),true,(6277/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,2, true⟩,[7, 52, 62, 69, 7],⟨areaIndex (1,2,7),false,(78747/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[8, 53, 63, 70, 64, 56, 2],⟨areaIndex (4,5,7),true,(104987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[37, 2, 63, 67, 82, 28, 74],⟨areaIndex (0,4,7),true,(158541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[36, 16, 57, 25, 84, 22, 83],⟨areaIndex (0,1,7),true,(3113/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(3113/25000)⟩, ⟨areaIndex (0,4,7),true,(158541/1000000)⟩, ⟨areaIndex (4,5,7),true,(104987/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(78747/200000)⟩, ⟨areaIndex (3,7,9),true,(6277/50000)⟩, ⟨areaIndex (4,5,8),true,(24143/250000)⟩,
   ⟨areaIndex (3,5,8),true,(15009/125000)⟩, ⟨areaIndex (3,4,8),true,(61823/500000)⟩, ⟨areaIndex (2,4,8),false,(577661/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(126643/1000000)⟩, ⟨areaIndex (1,4,8),false,(320909/500000)⟩, ⟨areaIndex (1,2,8),false,(115947/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[37, 7, 18, 9, 85, 23, 84],⟨areaIndex (0,1,8),true,(97461/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[38, 8, 19, 10, 34, 30, 78],⟨areaIndex (0,5,8),true,(6353/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[39, 9, 20, 11, 17, 72, 69],⟨areaIndex (1,5,8),true,(11731/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[11, 31, 59, 61, 66, 12],⟨areaIndex (2,3,7),true,(66059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[12, 32, 60, 62, 64, 20, 56],⟨areaIndex (3,7,9),true,(1996/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[24, 33, 58, 12, 68, 1],⟨areaIndex (2,3,8),true,(64421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[42, 56, 58, 13, 28, 7, 81],⟨areaIndex (0,7,8),true,(5083/40000)⟩⟩, .regular ⟨.polynomial 0,[6, 85, 75],⟨areaIndex (0,1,3),true,(190461/500000)⟩⟩,
   .regular ⟨.polynomial 23,[86, 1, 61],⟨areaIndex (0,3,7),true,(12523/40000)⟩⟩, .regular ⟨.polynomial 24,[82, 78, 5],⟨areaIndex (1,2,3),true,(159059/500000)⟩⟩,
   .regular ⟨.polynomial 25,[79, 75, 5],⟨areaIndex (1,3,9),true,(19609/62500)⟩⟩, .regular ⟨.polynomial 26,[48, 7, 69],⟨areaIndex (3,4,7),false,(620161/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(620161/1000000)⟩, ⟨areaIndex (1,3,9),true,(19609/62500)⟩, ⟨areaIndex (1,2,3),true,(159059/500000)⟩,
   ⟨areaIndex (0,3,7),true,(12523/40000)⟩, ⟨areaIndex (0,1,3),true,(190461/500000)⟩, ⟨areaIndex (0,7,8),true,(5083/40000)⟩,
   ⟨areaIndex (2,3,8),true,(64421/500000)⟩, ⟨areaIndex (3,7,9),true,(1996/15625)⟩, ⟨areaIndex (2,3,7),true,(66059/500000)⟩,
   ⟨areaIndex (1,5,8),true,(11731/31250)⟩, ⟨areaIndex (0,5,8),true,(6353/40000)⟩, ⟨areaIndex (0,1,8),true,(97461/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[19, 65, 40],⟨areaIndex (3,4,7),true,(362849/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 72, 28, 76, 27],⟨areaIndex (1,2,4),true,(140603/500000)⟩⟩,
   .regular ⟨.polynomial 29,[77, 70, 8, 72, 22],⟨areaIndex (2,3,7),true,(16559/125000)⟩⟩, .regular ⟨.polynomial 30,[78, 68, 0, 22, 3],⟨areaIndex (2,3,8),true,(32621/250000)⟩⟩,
   .regular ⟨.polynomial 31,[96, 71, 93, 79, 29],⟨areaIndex (0,3,4),true,(28389/100000)⟩⟩, .regular ⟨.polynomial 32,[3, 72, 84, 80, 58],⟨areaIndex (2,4,5),true,(125603/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[101, 80, 47, 33, 58],⟨areaIndex (0,2,5),true,(146777/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 74, 96, 81, 32],⟨areaIndex (0,3,5),true,(51309/200000)⟩⟩,
   .regular ⟨.polynomial 7,[78, 88, 76, 91, 38, 89, 62],⟨areaIndex (4,7,8),true,(153379/1000000)⟩⟩, .regular ⟨.polynomial 35,[26, 10, 71, 91, 72, 89, 62],⟨areaIndex (5,8,9),true,(23627/200000)⟩⟩,
   .regular ⟨.polynomial 36,[103, 89, 85, 105, 5, 37, 62],⟨areaIndex (0,2,4),true,(48273/200000)⟩⟩, .regular ⟨.polynomial 8,[15, 41, 91, 0, 101, 9, 60],⟨areaIndex (0,1,8),true,(207201/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(207201/1000000)⟩, ⟨areaIndex (0,2,4),true,(48273/200000)⟩, ⟨areaIndex (5,8,9),true,(23627/200000)⟩,
   ⟨areaIndex (4,7,8),true,(153379/1000000)⟩, ⟨areaIndex (0,3,5),true,(51309/200000)⟩, ⟨areaIndex (0,2,5),true,(146777/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(125603/1000000)⟩, ⟨areaIndex (0,3,4),true,(28389/100000)⟩, ⟨areaIndex (2,3,8),true,(32621/250000)⟩,
   ⟨areaIndex (2,3,7),true,(16559/125000)⟩, ⟨areaIndex (1,2,4),true,(140603/500000)⟩, ⟨areaIndex (3,4,7),true,(362849/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[79, 97, 91, 9, 94, 82, 65],⟨areaIndex (2,5,7),true,(50973/500000)⟩⟩, .regular ⟨.polynomial 9,[96, 81, 32, 98, 93, 83, 35],⟨areaIndex (2,3,7),true,(134541/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[107, 28, 6, 84, 7, 13, 40],⟨areaIndex (0,4,7),true,(33071/200000)⟩⟩, .regular ⟨.polynomial 12,[3, 105, 95],⟨areaIndex (0,1,3),true,(393201/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[101, 97, 2],⟨areaIndex (1,2,3),true,(320541/1000000)⟩⟩, .regular ⟨.polynomial 16,[66, 3, 87],⟨areaIndex (3,4,7),false,(308869/500000)⟩⟩,
   .regular ⟨.polynomial 17,[88, 86, 9],⟨areaIndex (2,4,8),true,(339379/1000000)⟩⟩, .regular ⟨.polynomial 18,[38, 84, 10],⟨areaIndex (3,4,7),true,(14801/40000)⟩⟩,
   .regular ⟨.polynomial 39,[38, 84, 10],⟨areaIndex (3,5,9),true,(331207/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(320541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[82, 102, 112, 10, 11, 20, 71],⟨areaIndex (2,4,8),false,(566271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[83, 103, 113, 11, 16, 1, 49],⟨areaIndex (2,5,8),false,(154849/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(154849/250000)⟩, ⟨areaIndex (2,4,8),false,(566271/1000000)⟩, ⟨areaIndex (1,2,5),true,(320541/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(331207/1000000)⟩, ⟨areaIndex (3,4,7),true,(14801/40000)⟩, ⟨areaIndex (2,4,8),true,(339379/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(308869/500000)⟩, ⟨areaIndex (1,2,3),true,(320541/1000000)⟩, ⟨areaIndex (0,1,3),true,(393201/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(33071/200000)⟩, ⟨areaIndex (2,3,7),true,(134541/1000000)⟩, ⟨areaIndex (2,5,7),true,(50973/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[84, 104, 114, 12, 19, 107],⟨areaIndex (3,4,8),true,(125533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[83, 102, 112, 37, 35, 34, 15],⟨areaIndex (5,7,8),true,(16047/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[49, 94, 104, 111, 105, 20, 43],⟨areaIndex (4,5,7),true,(52601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[76, 7, 97, 13, 124, 11, 123],⟨areaIndex (0,1,7),true,(130539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[77, 8, 98, 14, 85, 23],⟨areaIndex (0,3,7),false,(597057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[78, 4, 10, 25, 126, 13, 125],⟨areaIndex (0,1,8),true,(43581/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[79, 5, 11, 26, 23, 22, 119],⟨areaIndex (0,5,8),true,(166649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[80, 6, 12, 27, 9, 113, 110],⟨areaIndex (1,5,8),true,(382187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 23, 100, 102, 107, 28],⟨areaIndex (2,3,7),true,(67703/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 7, 101, 20, 11, 117],⟨areaIndex (1,2,7),true,(2939/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 8, 102, 21, 106, 13, 98],⟨areaIndex (3,7,9),true,(25753/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[17, 26, 100, 10, 30, 6],⟨areaIndex (0,3,8),false,(316187/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(316187/1000000)⟩, ⟨areaIndex (3,7,9),true,(25753/200000)⟩, ⟨areaIndex (1,2,7),true,(2939/31250)⟩,
   ⟨areaIndex (2,3,7),true,(67703/500000)⟩, ⟨areaIndex (1,5,8),true,(382187/1000000)⟩, ⟨areaIndex (0,5,8),true,(166649/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(43581/200000)⟩, ⟨areaIndex (0,3,7),false,(597057/1000000)⟩, ⟨areaIndex (0,1,7),true,(130539/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(52601/500000)⟩, ⟨areaIndex (5,7,8),true,(16047/100000)⟩, ⟨areaIndex (3,4,8),true,(125533/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[18, 27, 101, 11, 111, 3],⟨areaIndex (2,3,8),true,(131997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[85, 99, 101, 12, 40, 22, 124],⟨areaIndex (0,7,8),true,(132187/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 128, 118],⟨areaIndex (0,1,3),true,(80781/200000)⟩⟩, .regular ⟨.polynomial 23,[129, 1, 104],⟨areaIndex (0,3,7),true,(318187/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 121, 7],⟨areaIndex (1,2,3),true,(161227/500000)⟩⟩, .regular ⟨.polynomial 40,[7, 119, 109],⟨areaIndex (1,2,8),true,(17503/62500)⟩⟩,
   .regular ⟨.polynomial 25,[123, 119, 7],⟨areaIndex (1,3,9),true,(62953/200000)⟩⟩, .regular ⟨.polynomial 26,[92, 10, 113],⟨areaIndex (3,4,7),false,(616873/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 109, 35],⟨areaIndex (3,4,7),true,(46489/125000)⟩⟩, .regular ⟨.polynomial 41,[20, 109, 107],⟨areaIndex (3,4,9),true,(311533/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 40, 24, 121, 72],⟨areaIndex (1,2,4),true,(289919/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 115, 5, 34, 23],⟨areaIndex (1,2,7),true,(4711/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(4711/50000)⟩, ⟨areaIndex (1,2,4),true,(289919/1000000)⟩, ⟨areaIndex (3,4,9),true,(311533/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(46489/125000)⟩, ⟨areaIndex (3,4,7),false,(616873/1000000)⟩, ⟨areaIndex (1,3,9),true,(62953/200000)⟩,
   ⟨areaIndex (1,2,8),true,(17503/62500)⟩, ⟨areaIndex (1,2,3),true,(161227/500000)⟩, ⟨areaIndex (0,3,7),true,(318187/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(80781/200000)⟩, ⟨areaIndex (0,7,8),true,(132187/1000000)⟩, ⟨areaIndex (2,3,8),true,(131997/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[123, 116, 11, 118, 25],⟨areaIndex (2,3,7),true,(27131/200000)⟩⟩, .regular ⟨.polynomial 30,[124, 114, 0, 24, 5],⟨areaIndex (2,3,8),true,(132233/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[39, 117, 139, 125, 75],⟨areaIndex (0,3,4),true,(284277/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 118, 130, 126, 104],⟨areaIndex (2,4,5),true,(5061/40000)⟩⟩,
   .regular ⟨.polynomial 33,[147, 126, 44, 30, 104],⟨areaIndex (0,2,5),true,(18731/125000)⟩⟩, .regular ⟨.polynomial 34,[0, 120, 142, 127, 78],⟨areaIndex (0,3,5),true,(128739/500000)⟩⟩,
   .regular ⟨.polynomial 7,[124, 134, 122, 137, 35, 135, 108],⟨areaIndex (4,7,8),true,(154347/1000000)⟩⟩, .regular ⟨.polynomial 35,[72, 12, 117, 137, 118, 135, 108],⟨areaIndex (5,8,9),true,(118247/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[149, 135, 131, 151, 5, 34, 108],⟨areaIndex (0,2,4),true,(244379/1000000)⟩⟩, .regular ⟨.polynomial 8,[18, 38, 137, 0, 147, 10, 106],⟨areaIndex (0,1,8),true,(27619/125000)⟩⟩,
   .regular ⟨.polynomial 37,[125, 10, 137, 9, 140, 128, 111],⟨areaIndex (2,5,7),true,(51257/500000)⟩⟩, .regular ⟨.polynomial 38,[152, 32, 5, 129, 6, 14, 85],⟨areaIndex (0,4,7),true,(168341/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(168341/1000000)⟩, ⟨areaIndex (2,5,7),true,(51257/500000)⟩, ⟨areaIndex (0,1,8),true,(27619/125000)⟩,
   ⟨areaIndex (0,2,4),true,(244379/1000000)⟩, ⟨areaIndex (5,8,9),true,(118247/1000000)⟩, ⟨areaIndex (4,7,8),true,(154347/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(128739/500000)⟩, ⟨areaIndex (0,2,5),true,(18731/125000)⟩, ⟨areaIndex (2,4,5),true,(5061/40000)⟩,
   ⟨areaIndex (0,3,4),true,(284277/1000000)⟩, ⟨areaIndex (2,3,8),true,(132233/1000000)⟩, ⟨areaIndex (2,3,7),true,(27131/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[19, 33, 142, 130, 38, 15, 86],⟨areaIndex (1,4,7),true,(12017/50000)⟩⟩, .regular ⟨.polynomial 44,[144, 148, 10, 138, 157, 26, 121],⟨areaIndex (4,7,9),true,(73381/500000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 152, 142],⟨areaIndex (0,1,3),true,(50869/125000)⟩⟩, .regular ⟨.polynomial 15,[15, 144, 14],⟨areaIndex (1,2,3),true,(2583/8000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 142, 132],⟨areaIndex (1,2,8),true,(14011/50000)⟩⟩, .regular ⟨.polynomial 46,[4, 142, 3],⟨areaIndex (1,4,9),true,(240051/500000)⟩⟩,
   .regular ⟨.polynomial 16,[115, 17, 136],⟨areaIndex (3,4,7),false,(38539/62500)⟩⟩, .regular ⟨.polynomial 17,[137, 135, 12],⟨areaIndex (2,4,8),true,(340347/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 133, 13],⟨areaIndex (3,4,7),true,(4661/12500)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(2583/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[130, 150, 160, 12, 13, 23, 119],⟨areaIndex (2,4,8),false,(564793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[131, 151, 161, 13, 18, 1, 97],⟨areaIndex (2,5,8),false,(123743/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(123743/200000)⟩, ⟨areaIndex (2,4,8),false,(564793/1000000)⟩, ⟨areaIndex (1,2,5),true,(2583/8000)⟩,
   ⟨areaIndex (3,4,7),true,(4661/12500)⟩, ⟨areaIndex (2,4,8),true,(340347/1000000)⟩, ⟨areaIndex (3,4,7),false,(38539/62500)⟩,
   ⟨areaIndex (1,4,9),true,(240051/500000)⟩, ⟨areaIndex (1,2,8),true,(14011/50000)⟩, ⟨areaIndex (1,2,3),true,(2583/8000)⟩,
   ⟨areaIndex (0,1,3),true,(50869/125000)⟩, ⟨areaIndex (4,7,9),true,(73381/500000)⟩, ⟨areaIndex (1,4,7),true,(12017/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[132, 152, 162, 14, 21, 155],⟨areaIndex (3,4,8),true,(62791/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[131, 150, 160, 45, 42, 41, 17],⟨areaIndex (5,7,8),true,(162627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[97, 142, 152, 26, 153, 22, 91],⟨areaIndex (4,5,7),true,(2107/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[124, 6, 145, 26, 172, 12, 171],⟨areaIndex (0,1,7),true,(13209/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[125, 3, 8, 26, 173, 13, 172],⟨areaIndex (0,1,8),true,(55961/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[126, 4, 9, 27, 24, 23, 166],⟨areaIndex (0,5,8),true,(20959/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[127, 5, 10, 28, 8, 160, 157],⟨areaIndex (1,5,8),true,(76641/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[8, 24, 147, 149, 136, 28, 43],⟨areaIndex (0,3,7),false,(148663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 25, 148, 150, 155, 30],⟨areaIndex (2,3,7),true,(136049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[10, 26, 149, 151, 153, 35, 145],⟨areaIndex (3,7,9),true,(16123/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 8, 150, 23, 12, 17],⟨areaIndex (1,2,7),true,(94961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[16, 28, 148, 10, 32, 3],⟨areaIndex (0,3,8),false,(78311/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(78311/250000)⟩, ⟨areaIndex (1,2,7),true,(94961/1000000)⟩, ⟨areaIndex (3,7,9),true,(16123/125000)⟩,
   ⟨areaIndex (2,3,7),true,(136049/1000000)⟩, ⟨areaIndex (0,3,7),false,(148663/250000)⟩, ⟨areaIndex (1,5,8),true,(76641/200000)⟩,
   ⟨areaIndex (0,5,8),true,(20959/125000)⟩, ⟨areaIndex (0,1,8),true,(55961/250000)⟩, ⟨areaIndex (0,1,7),true,(13209/100000)⟩,
   ⟨areaIndex (4,5,7),true,(2107/20000)⟩, ⟨areaIndex (5,7,8),true,(162627/1000000)⟩, ⟨areaIndex (3,4,8),true,(62791/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[17, 29, 149, 11, 159, 3],⟨areaIndex (2,3,8),true,(132377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[133, 147, 149, 12, 45, 25, 172],⟨areaIndex (0,7,8),true,(16659/125000)⟩⟩,
   .regular ⟨.polynomial 0,[9, 176, 166],⟨areaIndex (0,1,3),true,(102461/250000)⟩⟩, .regular ⟨.polynomial 23,[177, 1, 152],⟨areaIndex (0,3,7),true,(39909/125000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 169, 7],⟨areaIndex (1,2,3),true,(32401/100000)⟩⟩, .regular ⟨.polynomial 40,[6, 167, 157],⟨areaIndex (1,2,8),true,(280961/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[171, 167, 8],⟨areaIndex (1,3,9),true,(39373/125000)⟩⟩, .regular ⟨.polynomial 26,[140, 10, 161],⟨areaIndex (3,4,7),false,(61623/100000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 157, 37],⟨areaIndex (3,4,7),true,(372929/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 157, 155],⟨areaIndex (3,4,9),true,(155791/500000)⟩⟩,
   .regular ⟨.polynomial 3,[187, 164, 37, 13, 143],⟨areaIndex (0,2,7),true,(115689/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 43, 25, 170, 121],⟨areaIndex (1,2,4),true,(292249/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(292249/1000000)⟩, ⟨areaIndex (0,2,7),true,(115689/1000000)⟩, ⟨areaIndex (3,4,9),true,(155791/500000)⟩,
   ⟨areaIndex (3,4,7),true,(372929/1000000)⟩, ⟨areaIndex (3,4,7),false,(61623/100000)⟩, ⟨areaIndex (1,3,9),true,(39373/125000)⟩,
   ⟨areaIndex (1,2,8),true,(280961/1000000)⟩, ⟨areaIndex (1,2,3),true,(32401/100000)⟩, ⟨areaIndex (0,3,7),true,(39909/125000)⟩,
   ⟨areaIndex (0,1,3),true,(102461/250000)⟩, ⟨areaIndex (0,7,8),true,(16659/125000)⟩, ⟨areaIndex (2,3,8),true,(132377/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[26, 164, 6, 37, 24],⟨areaIndex (1,2,7),true,(95083/1000000)⟩⟩, .regular ⟨.polynomial 29,[172, 165, 12, 167, 26],⟨areaIndex (2,3,7),true,(17009/125000)⟩⟩,
   .regular ⟨.polynomial 30,[173, 163, 0, 25, 6],⟨areaIndex (2,3,8),true,(132467/1000000)⟩⟩, .regular ⟨.polynomial 31,[42, 166, 188, 174, 124],⟨areaIndex (0,3,4),true,(285193/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 167, 179, 175, 153],⟨areaIndex (2,4,5),true,(31693/250000)⟩⟩, .regular ⟨.polynomial 47,[180, 7, 35, 168, 154],⟨areaIndex (4,5,9),true,(23461/250000)⟩⟩,
   .regular ⟨.polynomial 33,[197, 176, 48, 32, 154],⟨areaIndex (0,2,5),true,(37691/250000)⟩⟩, .regular ⟨.polynomial 34,[0, 170, 192, 177, 128],⟨areaIndex (0,3,5),true,(257757/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[174, 184, 172, 187, 36, 185, 158],⟨areaIndex (4,7,8),true,(77239/500000)⟩⟩, .regular ⟨.polynomial 35,[122, 14, 167, 187, 3, 185, 158],⟨areaIndex (5,8,9),true,(2959/25000)⟩⟩,
   .regular ⟨.polynomial 36,[199, 185, 181, 201, 6, 36, 158],⟨areaIndex (0,2,4),true,(245357/1000000)⟩⟩, .regular ⟨.polynomial 8,[20, 39, 187, 0, 197, 11, 156],⟨areaIndex (0,1,8),true,(22417/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(22417/100000)⟩, ⟨areaIndex (0,2,4),true,(245357/1000000)⟩, ⟨areaIndex (5,8,9),true,(2959/25000)⟩,
   ⟨areaIndex (4,7,8),true,(77239/500000)⟩, ⟨areaIndex (0,3,5),true,(257757/1000000)⟩, ⟨areaIndex (0,2,5),true,(37691/250000)⟩,
   ⟨areaIndex (4,5,9),true,(23461/250000)⟩, ⟨areaIndex (2,4,5),true,(31693/250000)⟩, ⟨areaIndex (0,3,4),true,(285193/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(132467/1000000)⟩, ⟨areaIndex (2,3,7),true,(17009/125000)⟩, ⟨areaIndex (1,2,7),true,(95083/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[175, 11, 187, 10, 190, 178, 161],⟨areaIndex (2,5,7),true,(102663/1000000)⟩⟩, .regular ⟨.polynomial 38,[202, 34, 5, 179, 6, 16, 135],⟨areaIndex (0,4,7),true,(42257/250000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 35, 192, 180, 40, 17, 136],⟨areaIndex (1,4,7),true,(60473/250000)⟩⟩, .regular ⟨.polynomial 44,[194, 198, 11, 188, 207, 29, 171],⟨areaIndex (4,7,9),true,(73457/500000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 202, 192],⟨areaIndex (0,1,3),true,(41017/100000)⟩⟩, .regular ⟨.polynomial 48,[18, 27, 181],⟨areaIndex (0,2,8),true,(341961/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 195, 16],⟨areaIndex (1,2,3),true,(64831/200000)⟩⟩, .regular ⟨.polynomial 45,[18, 193, 183],⟨areaIndex (1,2,8),true,(281083/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 193, 4],⟨areaIndex (1,4,9),true,(240903/500000)⟩⟩, .regular ⟨.polynomial 16,[166, 19, 187],⟨areaIndex (3,4,7),false,(616207/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[188, 186, 13],⟨areaIndex (2,4,8),true,(170239/500000)⟩⟩, .regular ⟨.polynomial 18,[46, 184, 14],⟨areaIndex (3,4,7),true,(18653/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(18653/50000)⟩, ⟨areaIndex (2,4,8),true,(170239/500000)⟩, ⟨areaIndex (3,4,7),false,(616207/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(240903/500000)⟩, ⟨areaIndex (1,2,8),true,(281083/1000000)⟩, ⟨areaIndex (1,2,3),true,(64831/200000)⟩,
   ⟨areaIndex (0,2,8),true,(341961/1000000)⟩, ⟨areaIndex (0,1,3),true,(41017/100000)⟩, ⟨areaIndex (4,7,9),true,(73457/500000)⟩,
   ⟨areaIndex (1,4,7),true,(60473/250000)⟩, ⟨areaIndex (0,4,7),true,(42257/250000)⟩, ⟨areaIndex (2,5,7),true,(102663/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(64831/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[181, 201, 211, 13, 14, 25, 170],⟨areaIndex (2,4,8),false,(70547/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[182, 202, 212, 14, 19, 1, 148],⟨areaIndex (2,5,8),false,(309219/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[183, 203, 213, 15, 23, 206],⟨areaIndex (3,4,8),true,(125697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[182, 201, 211, 48, 46, 45, 18],⟨areaIndex (5,7,8),true,(81499/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[182, 26, 215, 11, 214, 24, 192],⟨areaIndex (4,5,8),true,(96573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[149, 194, 204, 29, 205, 25, 0],⟨areaIndex (4,5,7),true,(10539/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[176, 7, 197, 29, 224, 14, 223],⟨areaIndex (0,1,7),true,(66229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[177, 4, 9, 29, 225, 15, 224],⟨areaIndex (0,1,8),true,(225197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[178, 5, 10, 30, 26, 25, 218],⟨areaIndex (0,5,8),true,(167953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[179, 6, 11, 31, 9, 212, 209],⟨areaIndex (1,5,8),true,(47939/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[9, 26, 199, 201, 188, 31, 47],⟨areaIndex (0,3,7),false,(296903/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(296903/500000)⟩, ⟨areaIndex (1,5,8),true,(47939/125000)⟩, ⟨areaIndex (0,5,8),true,(167953/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(225197/1000000)⟩, ⟨areaIndex (0,1,7),true,(66229/500000)⟩, ⟨areaIndex (4,5,7),true,(10539/100000)⟩,
   ⟨areaIndex (4,5,8),true,(96573/1000000)⟩, ⟨areaIndex (5,7,8),true,(81499/500000)⟩, ⟨areaIndex (3,4,8),true,(125697/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(309219/500000)⟩, ⟨areaIndex (2,4,8),false,(70547/125000)⟩, ⟨areaIndex (1,2,5),true,(64831/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[10, 27, 200, 202, 207, 33],⟨areaIndex (2,3,7),true,(34047/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[11, 28, 201, 203, 205, 39, 197],⟨areaIndex (3,7,9),true,(64509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[11, 9, 202, 25, 13, 18],⟨areaIndex (1,2,7),true,(47703/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[17, 30, 200, 11, 35, 3],⟨areaIndex (0,3,8),false,(312283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[18, 31, 201, 12, 211, 3],⟨areaIndex (2,3,8),true,(132521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[185, 199, 201, 13, 49, 27, 224],⟨areaIndex (0,7,8),true,(133509/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[9, 228, 218],⟨areaIndex (0,1,3),true,(411197/1000000)⟩⟩, .regular ⟨.polynomial 23,[229, 1, 204],⟨areaIndex (0,3,7),true,(319509/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 221, 7],⟨areaIndex (1,2,3),true,(162297/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 219, 209],⟨areaIndex (1,2,8),true,(140703/500000)⟩⟩,
   .regular ⟨.polynomial 25,[223, 219, 8],⟨areaIndex (1,3,9),true,(157509/500000)⟩⟩, .regular ⟨.polynomial 26,[192, 10, 213],⟨areaIndex (3,4,7),false,(616091/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(616091/1000000)⟩, ⟨areaIndex (1,3,9),true,(157509/500000)⟩, ⟨areaIndex (1,2,8),true,(140703/500000)⟩,
   ⟨areaIndex (1,2,3),true,(162297/500000)⟩, ⟨areaIndex (0,3,7),true,(319509/1000000)⟩, ⟨areaIndex (0,1,3),true,(411197/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(133509/1000000)⟩, ⟨areaIndex (2,3,8),true,(132521/1000000)⟩, ⟨areaIndex (0,3,8),false,(312283/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(47703/500000)⟩, ⟨areaIndex (3,7,9),true,(64509/500000)⟩, ⟨areaIndex (2,3,7),true,(34047/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 27,[20, 209, 39],⟨areaIndex (3,4,7),true,(14927/40000)⟩⟩, .regular ⟨.polynomial 41,[21, 209, 207],⟨areaIndex (3,4,9),true,(311697/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[239, 216, 39, 13, 195],⟨areaIndex (0,2,7),true,(57943/500000)⟩⟩, .regular ⟨.polynomial 28,[6, 46, 26, 222, 173],⟨areaIndex (1,2,4),true,(293399/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[27, 216, 6, 39, 25],⟨areaIndex (1,2,7),true,(4773/50000)⟩⟩, .regular ⟨.polynomial 29,[224, 217, 12, 219, 27],⟨areaIndex (2,3,7),true,(136197/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[225, 215, 0, 26, 6],⟨areaIndex (2,3,8),true,(132547/1000000)⟩⟩, .regular ⟨.polynomial 31,[44, 218, 240, 226, 176],⟨areaIndex (0,3,4),true,(28549/100000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 219, 231, 227, 205],⟨areaIndex (2,4,5),true,(63447/500000)⟩⟩, .regular ⟨.polynomial 47,[232, 7, 36, 220, 206],⟨areaIndex (4,5,9),true,(2351/25000)⟩⟩,
   .regular ⟨.polynomial 33,[249, 228, 50, 33, 206],⟨areaIndex (0,2,5),true,(18899/125000)⟩⟩, .regular ⟨.polynomial 34,[0, 222, 244, 229, 180],⟨areaIndex (0,3,5),true,(257887/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(257887/1000000)⟩, ⟨areaIndex (0,2,5),true,(18899/125000)⟩, ⟨areaIndex (4,5,9),true,(2351/25000)⟩,
   ⟨areaIndex (2,4,5),true,(63447/500000)⟩, ⟨areaIndex (0,3,4),true,(28549/100000)⟩, ⟨areaIndex (2,3,8),true,(132547/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(136197/1000000)⟩, ⟨areaIndex (1,2,7),true,(4773/50000)⟩, ⟨areaIndex (1,2,4),true,(293399/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(57943/500000)⟩, ⟨areaIndex (3,4,9),true,(311697/1000000)⟩, ⟨areaIndex (3,4,7),true,(14927/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 7,[226, 236, 224, 239, 37, 237, 210],⟨areaIndex (4,7,8),true,(2414/15625)⟩⟩, .regular ⟨.polynomial 35,[31, 14, 219, 239, 3, 237, 210],⟨areaIndex (5,8,9),true,(23677/200000)⟩⟩,
   .regular ⟨.polynomial 36,[251, 237, 233, 253, 6, 37, 210],⟨areaIndex (0,2,4),true,(245827/1000000)⟩⟩, .regular ⟨.polynomial 37,[226, 10, 238, 9, 241, 229, 212],⟨areaIndex (2,5,7),true,(321/3125)⟩⟩,
   .regular ⟨.polynomial 38,[253, 33, 4, 230, 5, 15, 186],⟨areaIndex (0,4,7),true,(169289/1000000)⟩⟩, .regular ⟨.polynomial 43,[20, 34, 243, 231, 40, 16, 187],⟨areaIndex (1,4,7),true,(60647/250000)⟩⟩,
   .regular ⟨.polynomial 44,[245, 249, 10, 239, 258, 28, 222],⟨areaIndex (4,7,9),true,(146957/1000000)⟩⟩, .regular ⟨.polynomial 48,[16, 25, 231],⟨areaIndex (0,2,8),true,(68479/200000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 245, 14],⟨areaIndex (1,2,3),true,(324657/1000000)⟩⟩, .regular ⟨.polynomial 45,[16, 243, 233],⟨areaIndex (1,2,8),true,(14073/50000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 243, 3],⟨areaIndex (1,4,9),true,(96509/200000)⟩⟩, .regular ⟨.polynomial 16,[216, 17, 237],⟨areaIndex (3,4,7),false,(308041/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(308041/500000)⟩, ⟨areaIndex (1,4,9),true,(96509/200000)⟩, ⟨areaIndex (1,2,8),true,(14073/50000)⟩,
   ⟨areaIndex (1,2,3),true,(324657/1000000)⟩, ⟨areaIndex (0,2,8),true,(68479/200000)⟩, ⟨areaIndex (4,7,9),true,(146957/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(60647/250000)⟩, ⟨areaIndex (0,4,7),true,(169289/1000000)⟩, ⟨areaIndex (2,5,7),true,(321/3125)⟩,
   ⟨areaIndex (0,2,4),true,(245827/1000000)⟩, ⟨areaIndex (5,8,9),true,(23677/200000)⟩, ⟨areaIndex (4,7,8),true,(2414/15625)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[238, 236, 11],⟨areaIndex (2,4,8),true,(21281/62500)⟩⟩, .regular ⟨.polynomial 18,[45, 234, 12],⟨areaIndex (3,4,7),true,(373193/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(324657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[231, 251, 261, 42, 12, 23, 220],⟨areaIndex (2,4,8),false,(141043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[232, 252, 262, 43, 17, 1, 198],⟨areaIndex (2,5,8),false,(618321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[233, 253, 263, 44, 21, 256],⟨areaIndex (3,4,8),true,(25147/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[232, 251, 261, 46, 44, 43, 16],⟨areaIndex (5,7,8),true,(163099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[232, 24, 265, 11, 264, 22, 242],⟨areaIndex (4,5,8),true,(48293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[199, 244, 254, 27, 255, 23, 0],⟨areaIndex (4,5,7),true,(105419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[226, 7, 247, 27, 274, 38, 273],⟨areaIndex (0,1,7),true,(5303/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[227, 4, 9, 27, 275, 39, 274],⟨areaIndex (0,1,8),true,(11281/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[228, 5, 10, 28, 24, 23, 268],⟨areaIndex (0,5,8),true,(42019/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(42019/250000)⟩, ⟨areaIndex (0,1,8),true,(11281/50000)⟩, ⟨areaIndex (0,1,7),true,(5303/40000)⟩,
   ⟨areaIndex (4,5,7),true,(105419/1000000)⟩, ⟨areaIndex (4,5,8),true,(48293/500000)⟩, ⟨areaIndex (5,7,8),true,(163099/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25147/200000)⟩, ⟨areaIndex (2,5,8),false,(618321/1000000)⟩, ⟨areaIndex (2,4,8),false,(141043/250000)⟩,
   ⟨areaIndex (1,2,5),true,(324657/1000000)⟩, ⟨areaIndex (3,4,7),true,(373193/1000000)⟩, ⟨areaIndex (2,4,8),true,(21281/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[229, 6, 11, 29, 9, 262, 259],⟨areaIndex (1,5,8),true,(47951/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[9, 24, 249, 251, 238, 29, 45],⟨areaIndex (0,3,7),false,(74187/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[10, 25, 250, 252, 257, 31],⟨areaIndex (2,3,7),true,(109/800)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[11, 26, 251, 253, 255, 37, 247],⟨areaIndex (3,7,9),true,(2581/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[11, 9, 252, 24, 13, 18],⟨areaIndex (1,2,7),true,(23897/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[17, 28, 250, 11, 33, 3],⟨areaIndex (0,3,8),false,(155989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[18, 29, 251, 12, 261, 3],⟨areaIndex (2,3,8),true,(132569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[235, 249, 251, 13, 47, 26, 274],⟨areaIndex (0,7,8),true,(16697/125000)⟩⟩,
   .regular ⟨.polynomial 0,[9, 278, 268],⟨areaIndex (0,1,3),true,(20581/50000)⟩⟩, .regular ⟨.polynomial 23,[279, 1, 254],⟨areaIndex (0,3,7),true,(39947/125000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 271, 7],⟨areaIndex (1,2,3),true,(162419/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 269, 259],⟨areaIndex (1,2,8),true,(70397/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(70397/250000)⟩, ⟨areaIndex (1,2,3),true,(162419/500000)⟩, ⟨areaIndex (0,3,7),true,(39947/125000)⟩,
   ⟨areaIndex (0,1,3),true,(20581/50000)⟩, ⟨areaIndex (0,7,8),true,(16697/125000)⟩, ⟨areaIndex (2,3,8),true,(132569/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(155989/500000)⟩, ⟨areaIndex (1,2,7),true,(23897/250000)⟩, ⟨areaIndex (3,7,9),true,(2581/20000)⟩,
   ⟨areaIndex (2,3,7),true,(109/800)⟩, ⟨areaIndex (0,3,7),false,(74187/125000)⟩, ⟨areaIndex (1,5,8),true,(47951/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[273, 269, 8],⟨areaIndex (1,3,9),true,(6301/20000)⟩⟩, .regular ⟨.polynomial 26,[242, 10, 263],⟨areaIndex (3,4,7),false,(616029/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 259, 37],⟨areaIndex (3,4,7),true,(373231/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 259, 257],⟨areaIndex (3,4,9),true,(62347/200000)⟩⟩,
   .regular ⟨.polynomial 3,[289, 266, 37, 13, 245],⟨areaIndex (0,2,7),true,(5799/50000)⟩⟩, .regular ⟨.polynomial 28,[6, 44, 26, 272, 223],⟨areaIndex (1,2,4),true,(293861/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[27, 266, 6, 38, 25],⟨areaIndex (1,2,7),true,(9561/100000)⟩⟩, .regular ⟨.polynomial 29,[274, 267, 12, 269, 27],⟨areaIndex (2,3,7),true,(68127/500000)⟩⟩,
   .regular ⟨.polynomial 30,[275, 265, 0, 26, 6],⟨areaIndex (2,3,8),true,(132581/1000000)⟩⟩, .regular ⟨.polynomial 31,[42, 268, 290, 276, 226],⟨areaIndex (0,3,4),true,(285633/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 269, 281, 277, 255],⟨areaIndex (2,4,5),true,(126943/1000000)⟩⟩, .regular ⟨.polynomial 47,[282, 7, 36, 270, 256],⟨areaIndex (4,5,9),true,(23531/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(23531/250000)⟩, ⟨areaIndex (2,4,5),true,(126943/1000000)⟩, ⟨areaIndex (0,3,4),true,(285633/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(132581/1000000)⟩, ⟨areaIndex (2,3,7),true,(68127/500000)⟩, ⟨areaIndex (1,2,7),true,(9561/100000)⟩,
   ⟨areaIndex (1,2,4),true,(293861/1000000)⟩, ⟨areaIndex (0,2,7),true,(5799/50000)⟩, ⟨areaIndex (3,4,9),true,(62347/200000)⟩,
   ⟨areaIndex (3,4,7),true,(373231/1000000)⟩, ⟨areaIndex (3,4,7),false,(616029/1000000)⟩, ⟨areaIndex (1,3,9),true,(6301/20000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[299, 278, 48, 33, 256],⟨areaIndex (0,2,5),true,(151367/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 272, 294, 279, 230],⟨areaIndex (0,3,5),true,(12897/50000)⟩⟩,
   .regular ⟨.polynomial 7,[276, 286, 274, 289, 37, 287, 260],⟨areaIndex (4,7,8),true,(77249/500000)⟩⟩, .regular ⟨.polynomial 35,[31, 14, 269, 289, 3, 287, 260],⟨areaIndex (5,8,9),true,(59201/500000)⟩⟩,
   .regular ⟨.polynomial 36,[301, 287, 283, 303, 6, 37, 260],⟨areaIndex (0,2,4),true,(12301/50000)⟩⟩, .regular ⟨.polynomial 37,[276, 10, 288, 9, 291, 279, 262],⟨areaIndex (2,5,7),true,(12843/125000)⟩⟩,
   .regular ⟨.polynomial 38,[303, 33, 4, 280, 5, 15, 236],⟨areaIndex (0,4,7),true,(84699/500000)⟩⟩, .regular ⟨.polynomial 43,[20, 34, 293, 281, 40, 16, 237],⟨areaIndex (1,4,7),true,(121427/500000)⟩⟩,
   .regular ⟨.polynomial 44,[295, 299, 10, 289, 308, 28, 272],⟨areaIndex (4,7,9),true,(7349/50000)⟩⟩, .regular ⟨.polynomial 48,[16, 25, 281],⟨areaIndex (0,2,8),true,(85639/250000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 295, 14],⟨areaIndex (1,2,3),true,(5076/15625)⟩⟩, .regular ⟨.polynomial 45,[16, 293, 283],⟨areaIndex (1,2,8),true,(28161/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(28161/100000)⟩, ⟨areaIndex (1,2,3),true,(5076/15625)⟩, ⟨areaIndex (0,2,8),true,(85639/250000)⟩,
   ⟨areaIndex (4,7,9),true,(7349/50000)⟩, ⟨areaIndex (1,4,7),true,(121427/500000)⟩, ⟨areaIndex (0,4,7),true,(84699/500000)⟩,
   ⟨areaIndex (2,5,7),true,(12843/125000)⟩, ⟨areaIndex (0,2,4),true,(12301/50000)⟩, ⟨areaIndex (5,8,9),true,(59201/500000)⟩,
   ⟨areaIndex (4,7,8),true,(77249/500000)⟩, ⟨areaIndex (0,3,5),true,(12897/50000)⟩, ⟨areaIndex (0,2,5),true,(151367/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 46,[4, 293, 3],⟨areaIndex (1,4,9),true,(241417/500000)⟩⟩, .regular ⟨.polynomial 16,[266, 17, 287],⟨areaIndex (3,4,7),false,(24641/40000)⟩⟩,
   .regular ⟨.polynomial 17,[288, 286, 11],⟨areaIndex (2,4,8),true,(170249/500000)⟩⟩, .regular ⟨.polynomial 18,[45, 284, 12],⟨areaIndex (3,4,7),true,(373233/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (1,2,5),true,(5076/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[281, 301, 311, 42, 12, 23, 270],⟨areaIndex (2,4,8),false,(564089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[282, 302, 312, 43, 17, 1, 248],⟨areaIndex (2,5,8),false,(618273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[283, 303, 313, 44, 21, 306],⟨areaIndex (3,4,8),true,(125753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[282, 301, 311, 46, 44, 43, 16],⟨areaIndex (5,7,8),true,(163143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[282, 24, 315, 11, 314, 22, 292],⟨areaIndex (4,5,8),true,(6037/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[249, 294, 304, 27, 305, 23, 0],⟨areaIndex (4,5,7),true,(105431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[276, 7, 297, 27, 324, 38, 323],⟨areaIndex (0,1,7),true,(132623/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(132623/1000000)⟩, ⟨areaIndex (4,5,7),true,(105431/1000000)⟩, ⟨areaIndex (4,5,8),true,(6037/62500)⟩,
   ⟨areaIndex (5,7,8),true,(163143/1000000)⟩, ⟨areaIndex (3,4,8),true,(125753/1000000)⟩, ⟨areaIndex (2,5,8),false,(618273/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(564089/1000000)⟩, ⟨areaIndex (1,2,5),true,(5076/15625)⟩, ⟨areaIndex (3,4,7),true,(373233/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(170249/500000)⟩, ⟨areaIndex (3,4,7),false,(24641/40000)⟩, ⟨areaIndex (1,4,9),true,(241417/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[277, 4, 9, 27, 325, 39, 324],⟨areaIndex (0,1,8),true,(3528/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[278, 5, 10, 28, 24, 23, 318],⟨areaIndex (0,5,8),true,(269/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[279, 6, 11, 29, 9, 312, 309],⟨areaIndex (1,5,8),true,(76729/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[9, 24, 299, 301, 288, 29, 45],⟨areaIndex (0,3,7),false,(29669/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[10, 25, 300, 302, 307, 31],⟨areaIndex (2,3,7),true,(34069/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[11, 26, 301, 303, 305, 37, 297],⟨areaIndex (3,7,9),true,(64531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[11, 9, 302, 24, 13, 18],⟨areaIndex (1,2,7),true,(95663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[17, 28, 300, 11, 33, 3],⟨areaIndex (0,3,8),false,(311859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[18, 29, 301, 12, 311, 3],⟨areaIndex (2,3,8),true,(13259/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[285, 299, 301, 13, 47, 26, 324],⟨areaIndex (0,7,8),true,(167/1250)⟩⟩,
   .regular ⟨.polynomial 0,[9, 328, 318],⟨areaIndex (0,1,3),true,(25737/62500)⟩⟩, .regular ⟨.polynomial 23,[329, 1, 304],⟨areaIndex (0,3,7),true,(799/2500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(799/2500)⟩, ⟨areaIndex (0,1,3),true,(25737/62500)⟩, ⟨areaIndex (0,7,8),true,(167/1250)⟩,
   ⟨areaIndex (2,3,8),true,(13259/100000)⟩, ⟨areaIndex (0,3,8),false,(311859/1000000)⟩, ⟨areaIndex (1,2,7),true,(95663/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(64531/500000)⟩, ⟨areaIndex (2,3,7),true,(34069/250000)⟩, ⟨areaIndex (0,3,7),false,(29669/50000)⟩,
   ⟨areaIndex (1,5,8),true,(76729/200000)⟩, ⟨areaIndex (0,5,8),true,(269/1600)⟩, ⟨areaIndex (0,1,8),true,(3528/15625)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 24,[5, 321, 7],⟨areaIndex (1,2,3),true,(324939/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 319, 309],⟨areaIndex (1,2,8),true,(281663/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[323, 319, 8],⟨areaIndex (1,3,9),true,(157531/500000)⟩⟩, .regular ⟨.polynomial 26,[292, 10, 313],⟨areaIndex (3,4,7),false,(616003/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 309, 37],⟨areaIndex (3,4,7),true,(373251/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 309, 307],⟨areaIndex (3,4,9),true,(311753/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[339, 316, 37, 13, 295],⟨areaIndex (0,2,7),true,(116019/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 44, 26, 322, 273],⟨areaIndex (1,2,4),true,(294051/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[27, 316, 6, 38, 25],⟨areaIndex (1,2,7),true,(11959/125000)⟩⟩, .regular ⟨.polynomial 29,[324, 317, 12, 319, 27],⟨areaIndex (2,3,7),true,(136277/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[325, 315, 0, 26, 6],⟨areaIndex (2,3,8),true,(26519/200000)⟩⟩, .regular ⟨.polynomial 31,[42, 318, 340, 326, 276],⟨areaIndex (0,3,4),true,(71423/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(71423/250000)⟩, ⟨areaIndex (2,3,8),true,(26519/200000)⟩, ⟨areaIndex (2,3,7),true,(136277/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11959/125000)⟩, ⟨areaIndex (1,2,4),true,(294051/1000000)⟩, ⟨areaIndex (0,2,7),true,(116019/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(311753/1000000)⟩, ⟨areaIndex (3,4,7),true,(373251/1000000)⟩, ⟨areaIndex (3,4,7),false,(616003/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(157531/500000)⟩, ⟨areaIndex (1,2,8),true,(281663/1000000)⟩, ⟨areaIndex (1,2,3),true,(324939/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 32,[4, 319, 331, 327, 305],⟨areaIndex (2,4,5),true,(126963/1000000)⟩⟩, .regular ⟨.polynomial 47,[332, 7, 36, 320, 306],⟨areaIndex (4,5,9),true,(94157/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[349, 328, 48, 33, 306],⟨areaIndex (0,2,5),true,(151439/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 322, 344, 329, 280],⟨areaIndex (0,3,5),true,(128981/500000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 13, 318, 338, 2, 336, 309],⟨areaIndex (5,8,9),true,(118409/1000000)⟩⟩, .regular ⟨.polynomial 36,[350, 336, 332, 352, 5, 36, 309],⟨areaIndex (0,2,4),true,(2461/10000)⟩⟩,
   .regular ⟨.polynomial 37,[325, 9, 337, 8, 340, 328, 311],⟨areaIndex (2,5,7),true,(51377/500000)⟩⟩, .regular ⟨.polynomial 38,[352, 32, 3, 329, 4, 14, 285],⟨areaIndex (0,4,7),true,(84721/500000)⟩⟩,
   .regular ⟨.polynomial 43,[19, 33, 342, 330, 39, 15, 286],⟨areaIndex (1,4,7),true,(121481/500000)⟩⟩, .regular ⟨.polynomial 44,[344, 348, 9, 338, 357, 27, 321],⟨areaIndex (4,7,9),true,(146989/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 24, 330],⟨areaIndex (0,2,8),true,(342619/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 344, 13],⟨areaIndex (1,2,3),true,(324949/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(324949/1000000)⟩, ⟨areaIndex (0,2,8),true,(342619/1000000)⟩, ⟨areaIndex (4,7,9),true,(146989/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(121481/500000)⟩, ⟨areaIndex (0,4,7),true,(84721/500000)⟩, ⟨areaIndex (2,5,7),true,(51377/500000)⟩,
   ⟨areaIndex (0,2,4),true,(2461/10000)⟩, ⟨areaIndex (5,8,9),true,(118409/1000000)⟩, ⟨areaIndex (0,3,5),true,(128981/500000)⟩,
   ⟨areaIndex (0,2,5),true,(151439/1000000)⟩, ⟨areaIndex (4,5,9),true,(94157/1000000)⟩, ⟨areaIndex (2,4,5),true,(126963/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 45,[15, 342, 332],⟨areaIndex (1,2,8),true,(35209/125000)⟩⟩, .regular ⟨.polynomial 46,[4, 342, 3],⟨areaIndex (1,4,9),true,(482951/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[315, 16, 336],⟨areaIndex (3,4,7),false,(308001/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(324949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[328, 348, 358, 39, 10, 20, 317],⟨areaIndex (2,4,8),false,(112811/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[329, 349, 359, 40, 14, 1, 295],⟨areaIndex (2,5,8),false,(618253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[330, 350, 360, 41, 18, 353],⟨areaIndex (3,4,8),true,(393/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[329, 348, 358, 43, 41, 40, 14],⟨areaIndex (5,7,8),true,(4079/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[329, 21, 362, 9, 361, 19, 339],⟨areaIndex (4,5,8),true,(48297/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[296, 341, 351, 24, 352, 20, 0],⟨areaIndex (4,5,7),true,(21087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[323, 29, 344, 24, 371, 35, 370],⟨areaIndex (0,1,7),true,(132643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[324, 4, 56, 24, 372, 36, 371],⟨areaIndex (0,1,8),true,(112931/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(112931/500000)⟩, ⟨areaIndex (0,1,7),true,(132643/1000000)⟩, ⟨areaIndex (4,5,7),true,(21087/200000)⟩,
   ⟨areaIndex (4,5,8),true,(48297/500000)⟩, ⟨areaIndex (5,7,8),true,(4079/25000)⟩, ⟨areaIndex (3,4,8),true,(393/3125)⟩,
   ⟨areaIndex (2,5,8),false,(618253/1000000)⟩, ⟨areaIndex (2,4,8),false,(112811/200000)⟩, ⟨areaIndex (1,2,5),true,(324949/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(308001/500000)⟩, ⟨areaIndex (1,4,9),true,(482951/1000000)⟩, ⟨areaIndex (1,2,8),true,(35209/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[325, 5, 57, 25, 21, 20, 365],⟨areaIndex (0,5,8),true,(33629/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[326, 6, 58, 26, 9, 359, 356],⟨areaIndex (1,5,8),true,(383659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[9, 71, 346, 348, 335, 26, 42],⟨areaIndex (0,3,7),false,(593333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[10, 72, 347, 349, 354, 28],⟨areaIndex (2,3,7),true,(68143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[11, 73, 348, 350, 352, 34, 344],⟨areaIndex (3,7,9),true,(129067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[11, 9, 349, 22, 13, 16],⟨areaIndex (1,2,7),true,(47847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[15, 75, 347, 11, 30, 3],⟨areaIndex (0,3,8),false,(77953/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[16, 76, 348, 12, 358, 3],⟨areaIndex (2,3,8),true,(132599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[332, 346, 348, 13, 44, 24, 371],⟨areaIndex (0,7,8),true,(133609/1000000)⟩⟩, .regular ⟨.polynomial 0,[9, 375, 365],⟨areaIndex (0,1,3),true,(205931/500000)⟩⟩,
   .regular ⟨.polynomial 23,[376, 1, 351],⟨areaIndex (0,3,7),true,(319609/1000000)⟩⟩, .regular ⟨.polynomial 24,[5, 368, 7],⟨areaIndex (1,2,3),true,(16249/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(16249/50000)⟩, ⟨areaIndex (0,3,7),true,(319609/1000000)⟩, ⟨areaIndex (0,1,3),true,(205931/500000)⟩,
   ⟨areaIndex (0,7,8),true,(133609/1000000)⟩, ⟨areaIndex (2,3,8),true,(132599/1000000)⟩, ⟨areaIndex (0,3,8),false,(77953/250000)⟩,
   ⟨areaIndex (1,2,7),true,(47847/500000)⟩, ⟨areaIndex (3,7,9),true,(129067/1000000)⟩, ⟨areaIndex (2,3,7),true,(68143/500000)⟩,
   ⟨areaIndex (0,3,7),false,(593333/1000000)⟩, ⟨areaIndex (1,5,8),true,(383659/1000000)⟩, ⟨areaIndex (0,5,8),true,(33629/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[6, 366, 356],⟨areaIndex (1,2,8),true,(140847/500000)⟩⟩, .regular ⟨.polynomial 25,[370, 366, 8],⟨areaIndex (1,3,9),true,(315067/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[339, 10, 360],⟨areaIndex (3,4,7),false,(615993/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 356, 84],⟨areaIndex (3,4,7),true,(186629/500000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 356, 354],⟨areaIndex (3,4,9),true,(3897/12500)⟩⟩, .regular ⟨.polynomial 28,[5, 40, 25, 368, 319],⟨areaIndex (1,2,4),true,(294129/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[26, 362, 5, 35, 24],⟨areaIndex (1,2,7),true,(95697/1000000)⟩⟩, .regular ⟨.polynomial 29,[370, 363, 11, 365, 26],⟨areaIndex (2,3,7),true,(136287/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[371, 361, 0, 25, 5],⟨areaIndex (2,3,8),true,(132601/1000000)⟩⟩, .regular ⟨.polynomial 31,[39, 364, 386, 372, 322],⟨areaIndex (0,3,4),true,(71429/250000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 365, 377, 373, 351],⟨areaIndex (2,4,5),true,(126971/1000000)⟩⟩, .regular ⟨.polynomial 47,[378, 6, 33, 366, 352],⟨areaIndex (4,5,9),true,(9417/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(9417/100000)⟩, ⟨areaIndex (2,4,5),true,(126971/1000000)⟩, ⟨areaIndex (0,3,4),true,(71429/250000)⟩,
   ⟨areaIndex (2,3,8),true,(132601/1000000)⟩, ⟨areaIndex (2,3,7),true,(136287/1000000)⟩, ⟨areaIndex (1,2,7),true,(95697/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(294129/1000000)⟩, ⟨areaIndex (3,4,9),true,(3897/12500)⟩, ⟨areaIndex (3,4,7),true,(186629/500000)⟩,
   ⟨areaIndex (3,4,7),false,(615993/1000000)⟩, ⟨areaIndex (1,3,9),true,(315067/1000000)⟩, ⟨areaIndex (1,2,8),true,(140847/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 33,[395, 374, 44, 32, 352],⟨areaIndex (0,2,5),true,(151469/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 368, 390, 375, 326],⟨areaIndex (0,3,5),true,(257971/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[29, 12, 364, 384, 2, 382, 355],⟨areaIndex (5,8,9),true,(29603/250000)⟩⟩, .regular ⟨.polynomial 36,[396, 382, 378, 398, 5, 35, 355],⟨areaIndex (0,2,4),true,(61533/250000)⟩⟩,
   .regular ⟨.polynomial 37,[371, 9, 383, 8, 386, 374, 357],⟨areaIndex (2,5,7),true,(51379/500000)⟩⟩, .regular ⟨.polynomial 38,[398, 31, 3, 375, 4, 13, 331],⟨areaIndex (0,4,7),true,(169459/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 32, 388, 376, 38, 14, 332],⟨areaIndex (1,4,7),true,(121503/500000)⟩⟩, .regular ⟨.polynomial 44,[390, 394, 9, 384, 403, 26, 367],⟨areaIndex (4,7,9),true,(146993/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 389, 12],⟨areaIndex (1,2,3),true,(40623/125000)⟩⟩, .regular ⟨.polynomial 45,[14, 387, 377],⟨areaIndex (1,2,8),true,(281697/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[3, 387, 2],⟨areaIndex (1,4,9),true,(482999/1000000)⟩⟩, .regular ⟨.polynomial 16,[360, 15, 381],⟨areaIndex (3,4,7),false,(76999/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(76999/125000)⟩, ⟨areaIndex (1,4,9),true,(482999/1000000)⟩, ⟨areaIndex (1,2,8),true,(281697/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(40623/125000)⟩, ⟨areaIndex (4,7,9),true,(146993/1000000)⟩, ⟨areaIndex (1,4,7),true,(121503/500000)⟩,
   ⟨areaIndex (0,4,7),true,(169459/1000000)⟩, ⟨areaIndex (2,5,7),true,(51379/500000)⟩, ⟨areaIndex (0,2,4),true,(61533/250000)⟩,
   ⟨areaIndex (5,8,9),true,(29603/250000)⟩, ⟨areaIndex (0,3,5),true,(257971/1000000)⟩, ⟨areaIndex (0,2,5),true,(151469/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(40623/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[373, 393, 403, 37, 9, 19, 362],⟨areaIndex (2,4,8),false,(564041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[374, 394, 404, 38, 13, 1, 340],⟨areaIndex (2,5,8),false,(123649/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[375, 395, 405, 39, 17, 398],⟨areaIndex (3,4,8),true,(125763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[376, 396, 406, 40, 14, 398],⟨areaIndex (3,5,8),true,(24087/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[375, 394, 404, 42, 40, 39, 14],⟨areaIndex (5,7,8),true,(163167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[341, 386, 396, 23, 397, 19, 45],⟨areaIndex (4,5,7),true,(26359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[368, 27, 389, 23, 416, 33, 415],⟨areaIndex (0,1,7),true,(132651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[369, 4, 101, 23, 417, 34, 416],⟨areaIndex (0,1,8),true,(225891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[370, 5, 102, 24, 20, 19, 410],⟨areaIndex (0,5,8),true,(168153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[371, 6, 103, 25, 9, 404, 401],⟨areaIndex (1,5,8),true,(76733/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[9, 116, 391, 393, 380, 25, 40],⟨areaIndex (0,3,7),false,(296657/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(296657/500000)⟩, ⟨areaIndex (1,5,8),true,(76733/200000)⟩, ⟨areaIndex (0,5,8),true,(168153/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(225891/1000000)⟩, ⟨areaIndex (0,1,7),true,(132651/1000000)⟩, ⟨areaIndex (4,5,7),true,(26359/250000)⟩,
   ⟨areaIndex (5,7,8),true,(163167/1000000)⟩, ⟨areaIndex (3,5,8),true,(24087/200000)⟩, ⟨areaIndex (3,4,8),true,(125763/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(123649/200000)⟩, ⟨areaIndex (2,4,8),false,(564041/1000000)⟩, ⟨areaIndex (1,2,5),true,(40623/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[10, 117, 392, 394, 399, 27],⟨areaIndex (2,3,7),true,(136291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[11, 118, 393, 395, 397, 32, 389],⟨areaIndex (3,7,9),true,(129069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[11, 8, 394, 21, 13, 16],⟨areaIndex (1,2,7),true,(47853/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[15, 120, 392, 11, 29, 3],⟨areaIndex (0,3,8),false,(19487/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[376, 390, 392, 12, 41, 22, 415],⟨areaIndex (0,7,8),true,(33403/250000)⟩⟩, .regular ⟨.polynomial 0,[8, 419, 409],⟨areaIndex (0,1,3),true,(411891/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[420, 1, 395],⟨areaIndex (0,3,7),true,(79903/250000)⟩⟩, .regular ⟨.polynomial 24,[4, 412, 6],⟨areaIndex (1,2,3),true,(324997/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 410, 400],⟨areaIndex (1,2,8),true,(140853/500000)⟩⟩, .regular ⟨.polynomial 25,[414, 410, 7],⟨areaIndex (1,3,9),true,(315069/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[383, 9, 404],⟨areaIndex (3,4,7),false,(153997/250000)⟩⟩, .regular ⟨.polynomial 27,[19, 400, 128],⟨areaIndex (3,4,7),true,(373261/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(373261/1000000)⟩, ⟨areaIndex (3,4,7),false,(153997/250000)⟩, ⟨areaIndex (1,3,9),true,(315069/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(140853/500000)⟩, ⟨areaIndex (1,2,3),true,(324997/1000000)⟩, ⟨areaIndex (0,3,7),true,(79903/250000)⟩,
   ⟨areaIndex (0,1,3),true,(411891/1000000)⟩, ⟨areaIndex (0,7,8),true,(33403/250000)⟩, ⟨areaIndex (0,3,8),false,(19487/62500)⟩,
   ⟨areaIndex (1,2,7),true,(47853/500000)⟩, ⟨areaIndex (3,7,9),true,(129069/1000000)⟩, ⟨areaIndex (2,3,7),true,(136291/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 41,[20, 400, 398],⟨areaIndex (3,4,9),true,(311763/1000000)⟩⟩, .regular ⟨.polynomial 3,[430, 407, 33, 12, 386],⟨areaIndex (0,2,7),true,(116041/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 39, 25, 413, 364],⟨areaIndex (1,2,4),true,(294161/1000000)⟩⟩, .regular ⟨.polynomial 42,[26, 407, 6, 34, 24],⟨areaIndex (1,2,7),true,(23927/250000)⟩⟩,
   .regular ⟨.polynomial 30,[415, 405, 15, 24, 5],⟨areaIndex (2,3,8),true,(132603/1000000)⟩⟩, .regular ⟨.polynomial 31,[37, 408, 430, 416, 366],⟨areaIndex (0,3,4),true,(142863/500000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 409, 421, 417, 395],⟨areaIndex (2,4,5),true,(63487/500000)⟩⟩, .regular ⟨.polynomial 47,[422, 6, 32, 410, 396],⟨areaIndex (4,5,9),true,(3767/40000)⟩⟩,
   .regular ⟨.polynomial 33,[439, 418, 42, 31, 396],⟨areaIndex (0,2,5),true,(151481/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 412, 434, 419, 370],⟨areaIndex (0,3,5),true,(10319/40000)⟩⟩,
   .regular ⟨.polynomial 35,[73, 12, 408, 428, 2, 426, 399],⟨areaIndex (5,8,9),true,(118413/1000000)⟩⟩, .regular ⟨.polynomial 36,[440, 426, 422, 442, 5, 34, 399],⟨areaIndex (0,2,4),true,(123073/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(123073/500000)⟩, ⟨areaIndex (5,8,9),true,(118413/1000000)⟩, ⟨areaIndex (0,3,5),true,(10319/40000)⟩,
   ⟨areaIndex (0,2,5),true,(151481/1000000)⟩, ⟨areaIndex (4,5,9),true,(3767/40000)⟩, ⟨areaIndex (2,4,5),true,(63487/500000)⟩,
   ⟨areaIndex (0,3,4),true,(142863/500000)⟩, ⟨areaIndex (2,3,8),true,(132603/1000000)⟩, ⟨areaIndex (1,2,7),true,(23927/250000)⟩,
   ⟨areaIndex (1,2,4),true,(294161/1000000)⟩, ⟨areaIndex (0,2,7),true,(116041/1000000)⟩, ⟨areaIndex (3,4,9),true,(311763/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 37,[415, 8, 427, 23, 430, 418, 401],⟨areaIndex (2,5,7),true,(2569/25000)⟩⟩, .regular ⟨.polynomial 38,[442, 30, 3, 419, 4, 13, 375],⟨areaIndex (0,4,7),true,(84733/500000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 21, 418],⟨areaIndex (0,2,8),true,(342653/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 432, 26],⟨areaIndex (1,2,3),true,(324999/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 430, 420],⟨areaIndex (1,2,8),true,(70427/250000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (1,2,5),true,(324999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[414, 434, 444, 33, 6, 15, 403],⟨areaIndex (2,4,8),false,(112807/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[415, 435, 445, 34, 10, 1, 381],⟨areaIndex (2,5,8),false,(618241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[416, 436, 446, 35, 14, 439],⟨areaIndex (3,4,8),true,(25153/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[415, 434, 444, 37, 35, 34, 10],⟨areaIndex (5,7,8),true,(16317/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[415, 17, 448, 7, 447, 15, 425],⟨areaIndex (4,5,8),true,(19319/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[382, 427, 437, 19, 438, 16, 0],⟨areaIndex (4,5,7),true,(52719/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(52719/500000)⟩, ⟨areaIndex (4,5,8),true,(19319/200000)⟩, ⟨areaIndex (5,7,8),true,(16317/100000)⟩,
   ⟨areaIndex (3,4,8),true,(25153/200000)⟩, ⟨areaIndex (2,5,8),false,(618241/1000000)⟩, ⟨areaIndex (2,4,8),false,(112807/200000)⟩,
   ⟨areaIndex (1,2,5),true,(324999/1000000)⟩, ⟨areaIndex (1,2,8),true,(70427/250000)⟩, ⟨areaIndex (1,2,3),true,(324999/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(342653/1000000)⟩, ⟨areaIndex (0,4,7),true,(84733/500000)⟩, ⟨areaIndex (2,5,7),true,(2569/25000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[409, 3, 141, 19, 457, 30, 456],⟨areaIndex (0,1,8),true,(112951/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[6, 154, 429, 431, 418, 19, 33],⟨areaIndex (0,3,7),false,(593307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[7, 155, 430, 432, 437, 21],⟨areaIndex (2,3,7),true,(136293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 5, 431, 14, 9, 10],⟨areaIndex (1,2,7),true,(2991/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, false⟩,[29, 157, 429, 7, 22, 2],⟨areaIndex (0,3,8),false,(38973/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[413, 427, 429, 8, 34, 15, 452],⟨areaIndex (0,7,8),true,(66807/500000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 456, 446],⟨areaIndex (0,1,3),true,(205951/500000)⟩⟩, .regular ⟨.polynomial 23,[457, 1, 432],⟨areaIndex (0,3,7),true,(159807/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 449, 5],⟨areaIndex (1,2,3),true,(65001/200000)⟩⟩, .regular ⟨.polynomial 40,[5, 447, 437],⟨areaIndex (1,2,8),true,(17607/62500)⟩⟩,
   .regular ⟨.polynomial 26,[419, 7, 440],⟨areaIndex (3,4,7),false,(307993/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 436, 164],⟨areaIndex (3,4,7),true,(373263/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(373263/1000000)⟩, ⟨areaIndex (3,4,7),false,(307993/500000)⟩, ⟨areaIndex (1,2,8),true,(17607/62500)⟩,
   ⟨areaIndex (1,2,3),true,(65001/200000)⟩, ⟨areaIndex (0,3,7),true,(159807/500000)⟩, ⟨areaIndex (0,1,3),true,(205951/500000)⟩,
   ⟨areaIndex (0,7,8),true,(66807/500000)⟩, ⟨areaIndex (0,3,8),false,(38973/125000)⟩, ⟨areaIndex (1,2,7),true,(2991/31250)⟩,
   ⟨areaIndex (2,3,7),true,(136293/1000000)⟩, ⟨areaIndex (0,3,7),false,(593307/1000000)⟩, ⟨areaIndex (0,1,8),true,(112951/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 49,[55, 437, 14],⟨areaIndex (3,5,7),true,(75321/200000)⟩⟩, .regular ⟨.polynomial 28,[4, 30, 19, 448, 399],⟨areaIndex (1,2,4),true,(147087/500000)⟩⟩,
   .regular ⟨.polynomial 31,[26, 441, 463, 449, 399],⟨areaIndex (0,3,4),true,(28573/100000)⟩⟩, .regular ⟨.polynomial 32,[1, 442, 454, 450, 428],⟨areaIndex (2,4,5),true,(1984/15625)⟩⟩,
   .regular ⟨.polynomial 33,[471, 450, 30, 22, 428],⟨areaIndex (0,2,5),true,(75743/500000)⟩⟩, .regular ⟨.polynomial 34,[0, 444, 466, 451, 402],⟨areaIndex (0,3,5),true,(32247/125000)⟩⟩,
   .regular ⟨.polynomial 36,[471, 457, 453, 473, 3, 24, 430],⟨areaIndex (0,2,4),true,(30769/125000)⟩⟩, .regular ⟨.polynomial 38,[472, 19, 1, 449, 2, 7, 405],⟨areaIndex (0,4,7),true,(16947/100000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 21, 462, 161, 26, 23, 406],⟨areaIndex (1,4,8),true,(170733/500000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (1,2,5),true,(65001/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[442, 462, 472, 21, 3, 8, 431],⟨areaIndex (2,4,8),false,(564033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[443, 463, 473, 22, 6, 1, 409],⟨areaIndex (2,5,8),false,(1932/3125)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(1932/3125)⟩, ⟨areaIndex (2,4,8),false,(564033/1000000)⟩, ⟨areaIndex (1,2,5),true,(65001/200000)⟩,
   ⟨areaIndex (1,4,8),true,(170733/500000)⟩, ⟨areaIndex (0,4,7),true,(16947/100000)⟩, ⟨areaIndex (0,2,4),true,(30769/125000)⟩,
   ⟨areaIndex (0,3,5),true,(32247/125000)⟩, ⟨areaIndex (0,2,5),true,(75743/500000)⟩, ⟨areaIndex (2,4,5),true,(1984/15625)⟩,
   ⟨areaIndex (0,3,4),true,(28573/100000)⟩, ⟨areaIndex (1,2,4),true,(147087/500000)⟩, ⟨areaIndex (3,5,7),true,(75321/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[444, 464, 474, 23, 6, 466],⟨areaIndex (3,5,8),true,(30109/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[434, 13, 455, 22, 478, 6],⟨areaIndex (0,2,7),true,(23209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[435, 14, 456, 23, 412, 453],⟨areaIndex (3,5,7),false,(645969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,3, false⟩,[4, 180, 455, 457, 444, 12, 22],⟨areaIndex (0,3,7),false,(74163/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,8, false⟩,[5, 181, 456, 458, 411, 7],⟨areaIndex (1,7,8),false,(66451/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,5,8, false⟩,[6, 182, 457, 459, 5, 30],⟨areaIndex (5,7,8),false,(199219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 32, 458, 41, 8, 20],⟨areaIndex (1,2,7),true,(95713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 33, 459, 42, 15, 8],⟨areaIndex (2,4,7),false,(38903/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[8, 34, 460, 43, 8],⟨areaIndex (2,5,7),false,(36207/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[22, 186, 458, 36, 460, 6],⟨areaIndex (3,5,8),false,(11637/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[442, 456, 458, 37, 26, 14, 481],⟨areaIndex (0,7,8),true,(26723/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(26723/200000)⟩, ⟨areaIndex (3,5,8),false,(11637/31250)⟩, ⟨areaIndex (2,5,7),false,(36207/100000)⟩,
   ⟨areaIndex (2,4,7),false,(38903/125000)⟩, ⟨areaIndex (1,2,7),true,(95713/1000000)⟩, ⟨areaIndex (5,7,8),false,(199219/500000)⟩,
   ⟨areaIndex (1,7,8),false,(66451/200000)⟩, ⟨areaIndex (0,3,7),false,(74163/125000)⟩, ⟨areaIndex (3,5,7),false,(645969/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(23209/200000)⟩, ⟨areaIndex (3,5,8),true,(30109/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(205951/500000)⟩, ⟨areaIndex (0,1,3),false,(368844778019/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,3),false,(439405364159/500000000000)⟩, ⟨areaIndex (0,2,4),true,(30769/125000)⟩,
   ⟨areaIndex (0,2,4),false,(37385554517/50000000000)⟩, ⟨areaIndex (0,2,5),true,(75743/500000)⟩, ⟨areaIndex (0,2,5),false,(135115745557/200000000000)⟩,
   ⟨areaIndex (0,2,7),true,(23209/200000)⟩, ⟨areaIndex (0,3,4),true,(28573/100000)⟩, ⟨areaIndex (0,3,7),true,(159807/500000)⟩,
   ⟨areaIndex (0,3,7),false,(74163/125000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(26723/200000)⟩, ⟨areaIndex (1,2,4),true,(147087/500000)⟩, ⟨areaIndex (1,2,7),true,(95713/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(78747/200000)⟩, ⟨areaIndex (1,2,8),true,(17607/62500)⟩, ⟨areaIndex (1,3,4),true,(711861/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(878659/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,8),false,(66451/200000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),false,(422639069/500000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(136293/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(1984/15625)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(38903/125000)⟩, ⟨areaIndex (2,4,8),true,(170249/500000)⟩, ⟨areaIndex (2,4,8),false,(564033/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(2569/25000)⟩, ⟨areaIndex (2,5,7),false,(36207/100000)⟩, ⟨areaIndex (2,5,8),false,(1932/3125)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(25153/200000)⟩,
   ⟨areaIndex (3,5,7),true,(75321/200000)⟩, ⟨areaIndex (3,5,7),false,(645969/1000000)⟩, ⟨areaIndex (3,5,8),true,(30109/250000)⟩,
   ⟨areaIndex (3,5,8),false,(11637/31250)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(77249/500000)⟩,
   ⟨areaIndex (5,7,8),true,(16317/100000)⟩, ⟨areaIndex (5,7,8),false,(199219/500000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpmmmStage2
