module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(692393/1000000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((52917/500000),(87253/100000)), ((214453/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((158757/500000),(907/1000)), ((121299/1000000),(396223/500000)), ((52917/500000),(695331/1000000)), ((7721/62500),(34201/40000)), ((156737/200000),(1)), ((177419/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,5),false,(87253/100000)⟩, ⟨areaIndex (2,3,9),false,(114544217/250000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩, ⟨areaIndex (1,2,9),false,(11418882713/19625000000)⟩,
   ⟨areaIndex (1,2,4),false,(95837/125000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(10909519949/12500000000)⟩, ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(87253/100000)⟩, ⟨areaIndex (0,2,3),false,(87964404571/100000000000)⟩, ⟨areaIndex (0,1,4),false,(785577806489/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(12747/100000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(105327750317/250000000000)⟩, ⟨areaIndex (1,3,4),true,(153758589/1000000000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(76245780327/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (87253/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (114544217/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (76497038633/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (11418882713/19625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (95837/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (10909519949/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (87253/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (87964404571/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (785577806489/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (12747/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (105327750317/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (153758589/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (76245780327/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 2 1 3 4 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 8 2 4 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 1 3 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 8 0 2 4 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 2 4 5 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,4,5,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,3,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,4,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (0,5,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 8 1 2 3 4

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 8 2 3 4 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 4 0 1 3 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 4 5 7 8 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 5 1 3 4 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 4 7 2 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 8 2 3 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (0,2,3) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,5,7) 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 3 2 5 7 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 0 8 3 4 7 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,4,5,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,5,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,3,5) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,3,5,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (0,3,5) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 5 7 2 3 4 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 7 8 0 3 5 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,2,3,4)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,2,3,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,3,5,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 4 8 2 3 5 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,4,8,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 0 4 5 7 8 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 5 7 0 3 4 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 7 8 2 3 4 5

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (1,2,4,5)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 5 9 0 1 3 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 5 9 0 3 4 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 8 9 2 4 5 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (0,2,4,7)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,2,5,7)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (0,3,4,7)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (0,5,8,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (1,2,5,9)

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (1,3,4,7)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (2,3,5,9)

def clause89 : Clause := [(relation89.index facts true).getD []]

def terms90 : SignedPoly := [((-1),[(3,4,8),(4,7,8)]), ((-1023/1000),[(3,4,8)]), ((1023/1000),[(3,4,7)])]

def clause90 : Clause := [(terms90.index facts).getD []]

theorem clause90_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause90).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms90 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms90,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   clause90_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 40],⟨areaIndex (2,7,8),false,(6817/25000)⟩⟩, .regular ⟨.polynomial 1,[13, 45, 29],⟨areaIndex (0,2,7),false,(50053/100000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 45, 29],⟨areaIndex (0,2,8),false,(50053/100000)⟩⟩, .regular ⟨.polynomial 3,[4, 31, 29],⟨areaIndex (4,5,7),false,(50053/100000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 49, 53, 51, 18],⟨areaIndex (0,2,5),true,(5823/62500)⟩⟩, .regular ⟨.polynomial 5,[52, 31, 0, 33, 6],⟨areaIndex (0,2,7),true,(231843/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 7, 1, 34, 53],⟨areaIndex (2,5,7),false,(308403/500000)⟩⟩, .regular ⟨.polynomial 6,[40, 33, 39, 35, 8],⟨areaIndex (2,3,7),true,(11473/100000)⟩⟩,
   .regular ⟨.polynomial 7,[41, 32, 38, 37, 11],⟨areaIndex (2,4,9),true,(158489/1000000)⟩⟩, .regular ⟨.polynomial 8,[37, 33, 0, 35, 10],⟨areaIndex (2,7,9),true,(124649/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[47, 2, 46, 42, 17],⟨areaIndex (3,5,7),true,(162649/1000000)⟩⟩, .regular ⟨.polynomial 10,[56, 39, 55, 40, 23],⟨areaIndex (4,5,7),true,(9273/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(9273/40000)⟩, ⟨areaIndex (3,5,7),true,(162649/1000000)⟩, ⟨areaIndex (2,7,9),true,(124649/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(158489/1000000)⟩, ⟨areaIndex (2,3,7),true,(11473/100000)⟩, ⟨areaIndex (2,5,7),false,(308403/500000)⟩,
   ⟨areaIndex (0,2,7),true,(231843/1000000)⟩, ⟨areaIndex (0,2,5),true,(5823/62500)⟩, ⟨areaIndex (4,5,7),false,(50053/100000)⟩,
   ⟨areaIndex (0,2,8),false,(50053/100000)⟩, ⟨areaIndex (0,2,7),false,(50053/100000)⟩, ⟨areaIndex (2,7,8),false,(6817/25000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[41, 30, 36, 33, 15],⟨areaIndex (4,5,9),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 12,[45, 29, 38, 2, 6],⟨areaIndex (3,5,8),true,(64581/500000)⟩⟩,
   .regular ⟨.polynomial 13,[49, 40, 48, 42, 10],⟨areaIndex (1,2,7),true,(51839/500000)⟩⟩, .regular ⟨.polynomial 14,[41, 30, 5, 31, 14],⟨areaIndex (5,7,9),true,(34417/250000)⟩⟩,
   .regular ⟨.polynomial 15,[62, 43, 59, 47, 13],⟨areaIndex (3,4,8),true,(51839/500000)⟩⟩, .regular ⟨.polynomial 16,[42, 32, 39, 33, 16],⟨areaIndex (5,8,9),true,(126873/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[56, 12, 38, 69, 54, 65, 31],⟨areaIndex (1,4,7),true,(12373/100000)⟩⟩, .regular ⟨.polynomial 18,[48, 59, 45, 62, 47, 60, 15],⟨areaIndex (0,2,8),true,(99033/500000)⟩⟩,
   .regular ⟨.polynomial 19,[57, 48, 54, 53, 56, 49, 26],⟨areaIndex (3,5,7),true,(181673/1000000)⟩⟩, .regular ⟨.polynomial 20,[68, 37, 49, 62, 65, 46, 19],⟨areaIndex (4,5,8),true,(99033/500000)⟩⟩,
   .regular ⟨.polynomial 21,[51, 37, 9, 45, 13, 38, 22],⟨areaIndex (4,7,8),true,(6297/62500)⟩⟩, .regular ⟨.polynomial 22,[35, 3, 66],⟨areaIndex (2,4,8),false,(72683/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(72683/125000)⟩, ⟨areaIndex (4,7,8),true,(6297/62500)⟩, ⟨areaIndex (4,5,8),true,(99033/500000)⟩,
   ⟨areaIndex (3,5,7),true,(181673/1000000)⟩, ⟨areaIndex (0,2,8),true,(99033/500000)⟩, ⟨areaIndex (1,4,7),true,(12373/100000)⟩,
   ⟨areaIndex (5,8,9),true,(126873/1000000)⟩, ⟨areaIndex (3,4,8),true,(51839/500000)⟩, ⟨areaIndex (5,7,9),true,(34417/250000)⟩,
   ⟨areaIndex (1,2,7),true,(51839/500000)⟩, ⟨areaIndex (3,5,8),true,(64581/500000)⟩, ⟨areaIndex (4,5,9),true,(133709/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[70, 67, 7],⟨areaIndex (0,3,4),true,(144839/500000)⟩⟩, .regular ⟨.polynomial 24,[68, 65, 2],⟨areaIndex (0,4,7),true,(8961/31250)⟩⟩,
   .regular ⟨.polynomial 25,[11, 62, 18],⟨areaIndex (1,2,3),true,(19463/62500)⟩⟩, .regular ⟨.polynomial 26,[12, 8, 55],⟨areaIndex (1,2,4),true,(40051/125000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 51, 45],⟨areaIndex (2,3,8),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 28,[30, 57, 17],⟨areaIndex (2,5,7),false,(109541/200000)⟩⟩,
   .regular ⟨.polynomial 29,[58, 53, 7],⟨areaIndex (2,4,8),true,(8961/31250)⟩⟩, .support 30 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [73, 1] ⟨areaIndex (0,2,5),true,(1037/8000)⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (1,2,5),true,(19463/62500)⟩⟩, .regular ⟨.polynomial 32,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 32,[66],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 33,[64],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(19463/62500)⟩, ⟨areaIndex (0,2,5),true,(1037/8000)⟩, ⟨areaIndex (2,4,8),true,(8961/31250)⟩,
   ⟨areaIndex (2,5,7),false,(109541/200000)⟩, ⟨areaIndex (2,3,8),true,(30073/100000)⟩, ⟨areaIndex (1,2,4),true,(40051/125000)⟩,
   ⟨areaIndex (1,2,3),true,(19463/62500)⟩, ⟨areaIndex (0,4,7),true,(8961/31250)⟩, ⟨areaIndex (0,3,4),true,(144839/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[48, 64, 10, 30, 48],⟨areaIndex (0,2,7),false,(246389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[49, 65, 11, 31, 5, 38],⟨areaIndex (2,5,7),false,(239481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[50, 66, 12, 32, 83, 67],⟨areaIndex (4,5,7),true,(237991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[51, 8, 82, 19, 51],⟨areaIndex (0,2,8),false,(246389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[48, 22, 79, 81, 15, 61, 59],⟨areaIndex (3,4,8),true,(121397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[48, 33, 77, 26, 89, 21, 87],⟨areaIndex (0,7,8),true,(107079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,9, true⟩,[49, 34, 78, 27, 47, 44],⟨areaIndex (2,7,9),false,(242703/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 22, 69, 35, 94, 93, 92],⟨areaIndex (0,1,7),true,(1113/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 30, 69, 15, 95, 94, 93],⟨areaIndex (0,1,8),true,(991/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[46, 6, 71, 73, 17, 12],⟨areaIndex (1,2,7),true,(27129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[47, 24, 71, 15, 10, 11],⟨areaIndex (3,4,8),false,(54677/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[9, 63, 70, 72, 47, 4],⟨areaIndex (2,8,9),false,(130211/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(130211/200000)⟩, ⟨areaIndex (3,4,8),false,(54677/200000)⟩, ⟨areaIndex (1,2,7),true,(27129/200000)⟩,
   ⟨areaIndex (0,1,8),true,(991/10000)⟩, ⟨areaIndex (0,1,7),true,(1113/10000)⟩, ⟨areaIndex (2,7,9),false,(242703/500000)⟩,
   ⟨areaIndex (0,7,8),true,(107079/1000000)⟩, ⟨areaIndex (3,4,8),true,(121397/1000000)⟩, ⟨areaIndex (0,2,8),false,(246389/500000)⟩,
   ⟨areaIndex (4,5,7),true,(237991/1000000)⟩, ⟨areaIndex (2,5,7),false,(239481/500000)⟩, ⟨areaIndex (0,2,7),false,(246389/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 64, 71, 73, 80, 27],⟨areaIndex (3,5,8),true,(170029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 65, 72, 74, 73, 33],⟨areaIndex (5,8,9),true,(40371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 65, 40, 73, 83, 9, 69],⟨areaIndex (3,4,7),true,(323/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[3, 66, 41, 74, 83, 2, 69],⟨areaIndex (3,5,7),true,(193597/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 75],⟨areaIndex (0,2,4),true,(706929/1000000)⟩⟩, .regular ⟨.polynomial 34,[30, 69],⟨areaIndex (2,4,5),true,(350301/500000)⟩⟩,
   .regular ⟨.polynomial 35,[100, 97, 13],⟨areaIndex (0,3,4),true,(307397/1000000)⟩⟩, .regular ⟨.polynomial 36,[98, 13, 32],⟨areaIndex (0,4,7),true,(300831/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[97, 95, 6],⟨areaIndex (0,5,9),true,(86871/250000)⟩⟩, .regular ⟨.polynomial 38,[11, 93, 49],⟨areaIndex (1,2,3),true,(2747/8000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 39, 86],⟨areaIndex (1,2,4),true,(2819/8000)⟩⟩, .regular ⟨.polynomial 5,[6, 85, 27, 87, 60],⟨areaIndex (0,2,7),true,(239863/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(239863/1000000)⟩, ⟨areaIndex (1,2,4),true,(2819/8000)⟩, ⟨areaIndex (1,2,3),true,(2747/8000)⟩,
   ⟨areaIndex (0,5,9),true,(86871/250000)⟩, ⟨areaIndex (0,4,7),true,(300831/1000000)⟩, ⟨areaIndex (0,3,4),true,(307397/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(350301/500000)⟩, ⟨areaIndex (0,2,4),true,(706929/1000000)⟩, ⟨areaIndex (3,5,7),true,(193597/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(323/3125)⟩, ⟨areaIndex (5,8,9),true,(40371/250000)⟩, ⟨areaIndex (3,5,8),true,(170029/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[1, 86, 27, 88, 61],⟨areaIndex (1,2,7),true,(145867/1000000)⟩⟩, .regular ⟨.polynomial 7,[94, 85, 91, 7, 27],⟨areaIndex (2,4,9),true,(169371/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[94, 81, 92, 83, 26],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 42,[10, 82, 8, 1, 72],⟨areaIndex (2,3,4),true,(134983/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[73, 28, 11, 83, 9],⟨areaIndex (2,4,9),false,(654921/1000000)⟩⟩, .regular ⟨.polynomial 10,[110, 93, 9, 11, 77],⟨areaIndex (4,5,7),true,(125733/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 85, 4, 87, 30],⟨areaIndex (4,5,9),true,(264403/1000000)⟩⟩, .regular ⟨.polynomial 44,[116, 91, 10, 34, 71],⟨areaIndex (0,2,5),true,(88637/500000)⟩⟩,
   .regular ⟨.polynomial 12,[100, 84, 93, 16, 30],⟨areaIndex (3,5,8),true,(21543/125000)⟩⟩, .regular ⟨.polynomial 15,[115, 38, 112, 40, 22],⟨areaIndex (0,2,8),true,(199849/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[116, 48, 113, 1, 23],⟨areaIndex (0,5,8),true,(25201/200000)⟩⟩, .regular ⟨.polynomial 46,[13, 114, 7, 26, 12, 117, 31],⟨areaIndex (1,3,4),true,(158451/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(158451/1000000)⟩, ⟨areaIndex (0,5,8),true,(25201/200000)⟩, ⟨areaIndex (0,2,8),true,(199849/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(21543/125000)⟩, ⟨areaIndex (0,2,5),true,(88637/500000)⟩, ⟨areaIndex (4,5,9),true,(264403/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(125733/500000)⟩, ⟨areaIndex (2,4,9),false,(654921/1000000)⟩, ⟨areaIndex (2,3,4),true,(134983/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (2,4,9),true,(169371/1000000)⟩, ⟨areaIndex (1,2,7),true,(145867/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[91, 2, 10, 118, 102, 115, 36],⟨areaIndex (0,8,9),true,(70239/500000)⟩⟩, .regular ⟨.polynomial 18,[19, 31, 99, 116, 101, 2, 69],⟨areaIndex (0,2,8),true,(225131/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[124, 102, 110, 21, 30, 10, 80],⟨areaIndex (0,3,7),true,(61921/500000)⟩⟩, .regular ⟨.polynomial 49,[91, 13, 90, 21, 25, 103, 51],⟨areaIndex (5,7,9),true,(41243/250000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 102, 25, 43, 112, 22, 42],⟨areaIndex (1,4,7),true,(4877/31250)⟩⟩, .regular ⟨.polynomial 51,[14, 105, 101, 26, 107, 11, 43],⟨areaIndex (4,7,9),true,(32349/250000)⟩⟩,
   .regular ⟨.polynomial 20,[25, 94, 106, 7, 22, 103, 41],⟨areaIndex (4,5,8),true,(21397/100000)⟩⟩, .regular ⟨.polynomial 52,[111, 94, 16, 102, 109, 95, 79],⟨areaIndex (3,7,8),true,(104837/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[26, 95, 13, 103, 18, 96, 80],⟨areaIndex (4,7,8),true,(11589/100000)⟩⟩, .regular ⟨.polynomial 22,[93, 7, 124],⟨areaIndex (2,4,8),false,(554399/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[125, 40, 1],⟨areaIndex (0,4,7),true,(315969/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 119, 75],⟨areaIndex (1,2,3),true,(353597/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(353597/1000000)⟩, ⟨areaIndex (0,4,7),true,(315969/1000000)⟩, ⟨areaIndex (2,4,8),false,(554399/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(11589/100000)⟩, ⟨areaIndex (3,7,8),true,(104837/1000000)⟩, ⟨areaIndex (4,5,8),true,(21397/100000)⟩,
   ⟨areaIndex (4,7,9),true,(32349/250000)⟩, ⟨areaIndex (1,4,7),true,(4877/31250)⟩, ⟨areaIndex (5,7,9),true,(41243/250000)⟩,
   ⟨areaIndex (0,3,7),true,(61921/500000)⟩, ⟨areaIndex (0,2,8),true,(225131/1000000)⟩, ⟨areaIndex (0,8,9),true,(70239/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[23, 7, 112],⟨areaIndex (1,2,4),true,(394931/1000000)⟩⟩, .regular ⟨.polynomial 29,[113, 108, 4],⟨areaIndex (2,4,8),true,(30189/100000)⟩⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (1,2,5),true,(353597/1000000)⟩⟩, .regular ⟨.polynomial 33,[23],⟨areaIndex (2,4,5),false,(865017/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[34],⟨areaIndex (2,3,4),false,(149699/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[101, 117, 6, 29, 101],⟨areaIndex (0,2,7),false,(463561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[102, 118, 7, 30, 22, 2],⟨areaIndex (2,5,7),false,(17627/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[103, 119, 8, 31, 136, 37],⟨areaIndex (4,5,7),true,(263621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[104, 6, 135, 18, 104],⟨areaIndex (0,2,8),false,(11941/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[105, 7, 136, 19, 104, 28],⟨areaIndex (2,8,9),false,(304973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[102, 44, 21, 23, 39, 115, 113],⟨areaIndex (3,4,8),true,(331/2500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[102, 87, 131, 34, 50, 21, 141],⟨areaIndex (0,7,8),true,(55857/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(55857/500000)⟩, ⟨areaIndex (3,4,8),true,(331/2500)⟩, ⟨areaIndex (2,8,9),false,(304973/500000)⟩,
   ⟨areaIndex (0,2,8),false,(11941/25000)⟩, ⟨areaIndex (4,5,7),true,(263621/1000000)⟩, ⟨areaIndex (2,5,7),false,(17627/40000)⟩,
   ⟨areaIndex (0,2,7),false,(463561/1000000)⟩, ⟨areaIndex (2,3,4),false,(149699/500000)⟩, ⟨areaIndex (2,4,5),false,(865017/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(353597/1000000)⟩, ⟨areaIndex (2,4,8),true,(30189/100000)⟩, ⟨areaIndex (1,2,4),true,(394931/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[8, 4, 122, 124, 43, 28],⟨areaIndex (0,2,7),true,(247069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[9, 5, 123, 125, 109, 142],⟨areaIndex (0,4,7),false,(487301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[10, 6, 124, 126, 13, 11],⟨areaIndex (1,2,7),true,(33079/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 7, 125, 127, 35, 131],⟨areaIndex (2,3,7),true,(2363/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[12, 8, 126, 128, 38, 124],⟨areaIndex (2,7,9),true,(129241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 127, 129, 12, 66],⟨areaIndex (3,4,7),false,(51323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 10, 128, 130, 132, 121, 39],⟨areaIndex (3,7,9),true,(27179/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 11, 129, 131, 15],⟨areaIndex (4,5,7),false,(493017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[16, 25, 129, 18, 15, 69],⟨areaIndex (3,4,8),false,(271469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 121, 128, 130, 137, 53],⟨areaIndex (3,5,8),true,(93659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 122, 129, 131, 130, 30],⟨areaIndex (5,8,9),true,(181277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[13, 122, 6, 130, 43, 12, 126],⟨areaIndex (3,4,7),true,(107749/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(107749/1000000)⟩, ⟨areaIndex (5,8,9),true,(181277/1000000)⟩, ⟨areaIndex (3,5,8),true,(93659/500000)⟩,
   ⟨areaIndex (3,4,8),false,(271469/1000000)⟩, ⟨areaIndex (4,5,7),false,(493017/1000000)⟩, ⟨areaIndex (3,7,9),true,(27179/250000)⟩,
   ⟨areaIndex (3,4,7),false,(51323/250000)⟩, ⟨areaIndex (2,7,9),true,(129241/1000000)⟩, ⟨areaIndex (2,3,7),true,(2363/20000)⟩,
   ⟨areaIndex (1,2,7),true,(33079/200000)⟩, ⟨areaIndex (0,4,7),false,(487301/1000000)⟩, ⟨areaIndex (0,2,7),true,(247069/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[14, 123, 7, 131, 140, 2, 45],⟨areaIndex (3,5,7),true,(272481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[15, 124, 8, 132, 55, 30, 42],⟨areaIndex (4,5,7),true,(295857/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 133],⟨areaIndex (0,2,4),true,(177891/250000)⟩⟩, .regular ⟨.polynomial 53,[31, 127],⟨areaIndex (2,3,5),true,(704687/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[31, 128],⟨areaIndex (2,4,5),true,(35787/50000)⟩⟩, .regular ⟨.polynomial 54,[16, 38, 13],⟨areaIndex (0,2,3),true,(489061/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[160, 157, 19],⟨areaIndex (0,3,4),true,(199/625)⟩⟩, .regular ⟨.polynomial 36,[158, 19, 34],⟨areaIndex (0,4,7),true,(80151/250000)⟩⟩,
   .regular ⟨.polynomial 55,[45, 20, 132],⟨areaIndex (0,5,7),true,(330719/1000000)⟩⟩, .regular ⟨.polynomial 37,[46, 44, 10],⟨areaIndex (0,5,9),true,(5597/12500)⟩⟩,
   .regular ⟨.polynomial 38,[19, 154, 18],⟨areaIndex (1,2,3),true,(75309/200000)⟩⟩, .regular ⟨.polynomial 39,[20, 42, 147],⟨areaIndex (1,2,4),true,(414459/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(414459/1000000)⟩, ⟨areaIndex (1,2,3),true,(75309/200000)⟩, ⟨areaIndex (0,5,9),true,(5597/12500)⟩,
   ⟨areaIndex (0,5,7),true,(330719/1000000)⟩, ⟨areaIndex (0,4,7),true,(80151/250000)⟩, ⟨areaIndex (0,3,4),true,(199/625)⟩,
   ⟨areaIndex (0,2,3),true,(489061/1000000)⟩, ⟨areaIndex (2,4,5),true,(35787/50000)⟩, ⟨areaIndex (2,3,5),true,(704687/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(177891/250000)⟩, ⟨areaIndex (4,5,7),true,(295857/1000000)⟩, ⟨areaIndex (3,5,7),true,(272481/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[9, 146, 52, 148, 32],⟨areaIndex (0,2,7),true,(62141/250000)⟩⟩, .regular ⟨.polynomial 40,[1, 147, 34, 149, 33],⟨areaIndex (1,2,7),true,(85847/500000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 148, 10, 150, 34],⟨areaIndex (2,3,7),true,(119299/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 147, 153, 10, 89],⟨areaIndex (2,4,9),true,(5521/31250)⟩⟩,
   .regular ⟨.polynomial 56,[10, 143, 9, 154, 35],⟨areaIndex (0,3,9),true,(3919/15625)⟩⟩, .regular ⟨.polynomial 41,[13, 144, 155, 146, 36],⟨areaIndex (3,5,9),true,(12389/50000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 145, 11, 2, 135],⟨areaIndex (2,3,4),true,(35069/250000)⟩⟩, .regular ⟨.polynomial 42,[136, 38, 16, 146, 12],⟨areaIndex (2,4,9),false,(612839/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 147, 4, 149, 39],⟨areaIndex (4,5,9),true,(277203/1000000)⟩⟩, .regular ⟨.polynomial 44,[178, 153, 11, 42, 133],⟨areaIndex (0,2,5),true,(7147/31250)⟩⟩,
   .regular ⟨.polynomial 12,[18, 146, 155, 21, 39],⟨areaIndex (3,5,8),true,(206221/1000000)⟩⟩, .regular ⟨.polynomial 45,[177, 52, 174, 0, 26],⟨areaIndex (0,5,8),true,(143949/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(143949/1000000)⟩, ⟨areaIndex (3,5,8),true,(206221/1000000)⟩, ⟨areaIndex (0,2,5),true,(7147/31250)⟩,
   ⟨areaIndex (4,5,9),true,(277203/1000000)⟩, ⟨areaIndex (2,4,9),false,(612839/1000000)⟩, ⟨areaIndex (2,3,4),true,(35069/250000)⟩,
   ⟨areaIndex (3,5,9),true,(12389/50000)⟩, ⟨areaIndex (0,3,9),true,(3919/15625)⟩, ⟨areaIndex (2,4,9),true,(5521/31250)⟩,
   ⟨areaIndex (2,3,7),true,(119299/1000000)⟩, ⟨areaIndex (1,2,7),true,(85847/500000)⟩, ⟨areaIndex (0,2,7),true,(62141/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 57,[158, 178, 148, 18, 157, 57, 142],⟨areaIndex (2,7,8),true,(94397/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 176, 6, 88, 13, 179, 40],⟨areaIndex (1,3,4),true,(91559/500000)⟩⟩,
   .regular ⟨.polynomial 18,[21, 38, 160, 177, 162, 2, 30],⟨areaIndex (0,2,8),true,(60491/250000)⟩⟩, .regular ⟨.polynomial 58,[57, 181, 32, 178, 154, 39, 33],⟨areaIndex (0,8,9),true,(6339/40000)⟩⟩,
   .regular ⟨.polynomial 48,[186, 164, 172, 25, 92, 9, 142],⟨areaIndex (0,3,7),true,(125173/1000000)⟩⟩, .regular ⟨.polynomial 49,[153, 13, 152, 24, 30, 165, 55],⟨areaIndex (5,7,9),true,(18011/100000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 164, 30, 51, 174, 25, 104],⟨areaIndex (1,4,7),true,(171723/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 167, 163, 31, 169, 29, 105],⟨areaIndex (4,7,9),true,(138187/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[29, 156, 168, 8, 24, 165, 50],⟨areaIndex (4,5,8),true,(235953/1000000)⟩⟩, .regular ⟨.polynomial 52,[29, 156, 15, 8, 171, 157, 141],⟨areaIndex (3,7,8),true,(107187/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[29, 157, 13, 9, 18, 158, 142],⟨areaIndex (4,7,8),true,(29979/250000)⟩⟩, .regular ⟨.polynomial 59,[45, 26, 33],⟨areaIndex (0,4,5),true,(5571/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(5571/40000)⟩, ⟨areaIndex (4,7,8),true,(29979/250000)⟩, ⟨areaIndex (3,7,8),true,(107187/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(235953/1000000)⟩, ⟨areaIndex (4,7,9),true,(138187/1000000)⟩, ⟨areaIndex (1,4,7),true,(171723/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(18011/100000)⟩, ⟨areaIndex (0,3,7),true,(125173/1000000)⟩, ⟨areaIndex (0,8,9),true,(6339/40000)⟩,
   ⟨areaIndex (0,2,8),true,(60491/250000)⟩, ⟨areaIndex (1,3,4),true,(91559/500000)⟩, ⟨areaIndex (2,7,8),true,(94397/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[187, 48, 1],⟨areaIndex (0,4,7),true,(32463/100000)⟩⟩, .regular ⟨.polynomial 25,[23, 181, 22],⟨areaIndex (1,2,3),true,(383993/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 7, 174],⟨areaIndex (1,2,4),true,(436417/1000000)⟩⟩, .regular ⟨.polynomial 29,[175, 14, 4],⟨areaIndex (2,4,8),true,(307313/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[173, 15, 164],⟨areaIndex (2,5,7),true,(280397/1000000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(383993/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[38],⟨areaIndex (3,4,5),false,(295313/1000000)⟩⟩, .regular ⟨.polynomial 33,[24],⟨areaIndex (2,4,5),false,(214931/250000)⟩⟩,
   .regular ⟨.polynomial 33,[39],⟨areaIndex (2,3,4),false,(14213/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[165, 181, 8, 32, 165],⟨areaIndex (0,2,7),false,(4549/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[166, 182, 9, 33, 24, 2],⟨areaIndex (2,5,7),false,(423847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[167, 183, 10, 34, 30, 185, 174],⟨areaIndex (3,7,9),true,(109821/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(109821/1000000)⟩, ⟨areaIndex (2,5,7),false,(423847/1000000)⟩, ⟨areaIndex (0,2,7),false,(4549/10000)⟩,
   ⟨areaIndex (2,3,4),false,(14213/50000)⟩, ⟨areaIndex (2,4,5),false,(214931/250000)⟩, ⟨areaIndex (3,4,5),false,(295313/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(383993/1000000)⟩, ⟨areaIndex (2,5,7),true,(280397/1000000)⟩, ⟨areaIndex (2,4,8),true,(307313/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(436417/1000000)⟩, ⟨areaIndex (1,2,3),true,(383993/1000000)⟩, ⟨areaIndex (0,4,7),true,(32463/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[168, 8, 199, 21, 168],⟨areaIndex (0,2,8),false,(472217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[169, 9, 200, 22, 168, 29],⟨areaIndex (2,8,9),false,(298761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[166, 51, 22, 26, 43, 179, 177],⟨areaIndex (3,4,8),true,(279/2000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[166, 36, 195, 37, 114, 24, 205],⟨areaIndex (0,7,8),true,(11401/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[126, 51, 11, 37, 211, 210, 209],⟨areaIndex (0,1,7),true,(111391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[9, 51, 12, 189, 50, 31],⟨areaIndex (0,2,7),true,(128407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[10, 52, 13, 190, 174, 18],⟨areaIndex (0,4,7),false,(239253/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 53, 14, 191, 16, 13],⟨areaIndex (1,2,7),true,(91937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 54, 15, 192, 37, 52],⟨areaIndex (2,3,7),true,(121979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[13, 55, 16, 193, 41, 189],⟨areaIndex (2,7,9),true,(66347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 56, 17, 194, 13, 15],⟨areaIndex (3,4,7),false,(97597/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 57, 18, 195, 15],⟨areaIndex (4,5,7),false,(486327/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(486327/1000000)⟩, ⟨areaIndex (3,4,7),false,(97597/500000)⟩, ⟨areaIndex (2,7,9),true,(66347/500000)⟩,
   ⟨areaIndex (2,3,7),true,(121979/1000000)⟩, ⟨areaIndex (1,2,7),true,(91937/500000)⟩, ⟨areaIndex (0,4,7),false,(239253/500000)⟩,
   ⟨areaIndex (0,2,7),true,(128407/500000)⟩, ⟨areaIndex (0,1,7),true,(111391/1000000)⟩, ⟨areaIndex (0,7,8),true,(11401/100000)⟩,
   ⟨areaIndex (3,4,8),true,(279/2000)⟩, ⟨areaIndex (2,8,9),false,(298761/500000)⟩, ⟨areaIndex (0,2,8),false,(472217/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[16, 27, 193, 20, 16],⟨areaIndex (2,4,8),false,(530771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 28, 194, 21, 16, 18],⟨areaIndex (3,4,8),false,(52067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 186, 37, 195, 58, 61],⟨areaIndex (3,5,8),true,(214409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[16, 187, 38, 196, 195, 33],⟨areaIndex (5,8,9),true,(47949/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[14, 187, 6, 39, 45, 13, 191],⟨areaIndex (3,4,7),true,(27671/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[15, 188, 7, 40, 61, 2, 47],⟨areaIndex (3,5,7),true,(295989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[16, 189, 8, 41, 61, 33, 45],⟨areaIndex (4,5,7),true,(63429/200000)⟩⟩, .regular ⟨.polynomial 0,[15, 42],⟨areaIndex (0,2,4),true,(715257/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[34, 192],⟨areaIndex (2,3,5),true,(707037/1000000)⟩⟩, .regular ⟨.polynomial 34,[34, 193],⟨areaIndex (2,4,5),true,(359883/500000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 41, 13],⟨areaIndex (0,2,3),true,(251983/500000)⟩⟩, .regular ⟨.polynomial 35,[225, 222, 20],⟨areaIndex (0,3,4),true,(651/2000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(651/2000)⟩, ⟨areaIndex (0,2,3),true,(251983/500000)⟩, ⟨areaIndex (2,4,5),true,(359883/500000)⟩,
   ⟨areaIndex (2,3,5),true,(707037/1000000)⟩, ⟨areaIndex (0,2,4),true,(715257/1000000)⟩, ⟨areaIndex (4,5,7),true,(63429/200000)⟩,
   ⟨areaIndex (3,5,7),true,(295989/1000000)⟩, ⟨areaIndex (3,4,7),true,(27671/250000)⟩, ⟨areaIndex (5,8,9),true,(47949/250000)⟩,
   ⟨areaIndex (3,5,8),true,(214409/1000000)⟩, ⟨areaIndex (3,4,8),false,(52067/200000)⟩, ⟨areaIndex (2,4,8),false,(530771/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[223, 20, 37],⟨areaIndex (0,4,7),true,(163463/500000)⟩⟩, .regular ⟨.polynomial 55,[49, 21, 197],⟨areaIndex (0,5,7),true,(350959/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[50, 46, 10],⟨areaIndex (0,5,9),true,(24711/50000)⟩⟩, .regular ⟨.polynomial 38,[19, 219, 18],⟨areaIndex (1,2,3),true,(398853/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 45, 212],⟨areaIndex (1,2,4),true,(448597/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 36, 55, 213, 33],⟨areaIndex (0,2,7),true,(258019/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 37, 36, 214, 34],⟨areaIndex (1,2,7),true,(187847/1000000)⟩⟩, .regular ⟨.polynomial 6,[60, 38, 10, 215, 35],⟨areaIndex (2,3,7),true,(122233/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[61, 212, 218, 10, 154],⟨areaIndex (2,4,9),true,(36227/200000)⟩⟩, .regular ⟨.polynomial 56,[10, 208, 9, 219, 36],⟨areaIndex (0,3,9),true,(67843/250000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 209, 220, 211, 37],⟨areaIndex (3,5,9),true,(16359/62500)⟩⟩, .regular ⟨.polynomial 42,[15, 210, 11, 2, 200],⟨areaIndex (2,3,4),true,(143771/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(143771/1000000)⟩, ⟨areaIndex (3,5,9),true,(16359/62500)⟩, ⟨areaIndex (0,3,9),true,(67843/250000)⟩,
   ⟨areaIndex (2,4,9),true,(36227/200000)⟩, ⟨areaIndex (2,3,7),true,(122233/1000000)⟩, ⟨areaIndex (1,2,7),true,(187847/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(258019/1000000)⟩, ⟨areaIndex (1,2,4),true,(448597/1000000)⟩, ⟨areaIndex (1,2,3),true,(398853/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(24711/50000)⟩, ⟨areaIndex (0,5,7),true,(350959/1000000)⟩, ⟨areaIndex (0,4,7),true,(163463/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[201, 39, 16, 211, 12],⟨areaIndex (2,4,9),false,(278913/500000)⟩⟩, .regular ⟨.polynomial 43,[15, 212, 4, 214, 40],⟨areaIndex (4,5,9),true,(294743/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[243, 218, 11, 44, 198],⟨areaIndex (0,2,5),true,(260977/1000000)⟩⟩, .regular ⟨.polynomial 12,[18, 211, 220, 21, 40],⟨areaIndex (3,5,8),true,(110041/500000)⟩⟩,
   .regular ⟨.polynomial 45,[242, 55, 239, 0, 26],⟨areaIndex (0,5,8),true,(16291/100000)⟩⟩, .regular ⟨.polynomial 57,[48, 243, 213, 18, 222, 60, 207],⟨areaIndex (2,7,8),true,(96263/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 241, 6, 153, 13, 244, 41],⟨areaIndex (1,3,4),true,(197071/1000000)⟩⟩, .regular ⟨.polynomial 18,[21, 39, 50, 242, 227, 2, 31],⟨areaIndex (0,2,8),true,(63377/250000)⟩⟩,
   .regular ⟨.polynomial 58,[60, 246, 44, 243, 219, 40, 33],⟨areaIndex (0,8,9),true,(172483/1000000)⟩⟩, .regular ⟨.polynomial 48,[251, 229, 237, 25, 40, 9, 207],⟨areaIndex (0,3,7),true,(25229/200000)⟩⟩,
   .regular ⟨.polynomial 49,[218, 13, 217, 24, 30, 230, 33],⟨areaIndex (5,7,9),true,(95729/500000)⟩⟩, .regular ⟨.polynomial 50,[4, 54, 30, 53, 239, 25, 169],⟨areaIndex (1,4,7),true,(36317/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(36317/200000)⟩, ⟨areaIndex (5,7,9),true,(95729/500000)⟩, ⟨areaIndex (0,3,7),true,(25229/200000)⟩,
   ⟨areaIndex (0,8,9),true,(172483/1000000)⟩, ⟨areaIndex (0,2,8),true,(63377/250000)⟩, ⟨areaIndex (1,3,4),true,(197071/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(96263/1000000)⟩, ⟨areaIndex (0,5,8),true,(16291/100000)⟩, ⟨areaIndex (3,5,8),true,(110041/500000)⟩,
   ⟨areaIndex (0,2,5),true,(260977/1000000)⟩, ⟨areaIndex (4,5,9),true,(294743/1000000)⟩, ⟨areaIndex (2,4,9),false,(278913/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[13, 232, 228, 31, 234, 29, 170],⟨areaIndex (4,7,9),true,(144047/1000000)⟩⟩, .regular ⟨.polynomial 20,[29, 221, 233, 8, 24, 230, 51],⟨areaIndex (4,5,8),true,(246369/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[28, 221, 12, 8, 17, 222, 206],⟨areaIndex (4,7,8),true,(61603/500000)⟩⟩, .regular ⟨.polynomial 59,[44, 25, 32],⟨areaIndex (0,4,5),true,(94799/500000)⟩⟩,
   .regular ⟨.polynomial 24,[251, 48, 1],⟨areaIndex (0,4,7),true,(41277/125000)⟩⟩, .regular ⟨.polynomial 25,[22, 245, 21],⟨areaIndex (1,2,3),true,(10077/25000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 6, 238],⟨areaIndex (1,2,4),true,(14451/31250)⟩⟩, .regular ⟨.polynomial 29,[239, 13, 4],⟨areaIndex (2,4,8),true,(312469/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[237, 14, 228],⟨areaIndex (2,5,7),true,(282263/1000000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(10077/25000)⟩⟩,
   .regular ⟨.polynomial 32,[37],⟨areaIndex (3,4,5),false,(292963/1000000)⟩⟩, .regular ⟨.polynomial 33,[23],⟨areaIndex (2,4,5),false,(856229/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(856229/1000000)⟩, ⟨areaIndex (3,4,5),false,(292963/1000000)⟩, ⟨areaIndex (1,2,5),true,(10077/25000)⟩,
   ⟨areaIndex (2,5,7),true,(282263/1000000)⟩, ⟨areaIndex (2,4,8),true,(312469/1000000)⟩, ⟨areaIndex (1,2,4),true,(14451/31250)⟩,
   ⟨areaIndex (1,2,3),true,(10077/25000)⟩, ⟨areaIndex (0,4,7),true,(41277/125000)⟩, ⟨areaIndex (0,4,5),true,(94799/500000)⟩,
   ⟨areaIndex (4,7,8),true,(61603/500000)⟩, ⟨areaIndex (4,5,8),true,(246369/1000000)⟩, ⟨areaIndex (4,7,9),true,(144047/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[38],⟨areaIndex (2,3,4),false,(140117/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[229, 245, 8, 31, 229],⟨areaIndex (0,2,7),false,(224657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[230, 246, 9, 32, 23, 2],⟨areaIndex (2,5,7),false,(25819/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[231, 247, 10, 33, 29, 249, 238],⟨areaIndex (3,7,9),true,(28003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[232, 8, 263, 20, 232],⟨areaIndex (0,2,8),false,(467061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[233, 9, 264, 21, 232, 28],⟨areaIndex (2,8,9),false,(116093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[230, 50, 21, 25, 42, 243, 241],⟨areaIndex (3,4,8),true,(35937/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[230, 35, 259, 36, 178, 23, 269],⟨areaIndex (0,7,8),true,(115583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[190, 50, 11, 36, 275, 274, 273],⟨areaIndex (0,1,7),true,(55757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[9, 50, 12, 253, 49, 30],⟨areaIndex (0,2,7),true,(33017/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[10, 51, 13, 254, 238, 18],⟨areaIndex (0,4,7),false,(46953/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 52, 14, 255, 16, 13],⟨areaIndex (1,2,7),true,(7849/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(7849/40000)⟩, ⟨areaIndex (0,4,7),false,(46953/100000)⟩, ⟨areaIndex (0,2,7),true,(33017/125000)⟩,
   ⟨areaIndex (0,1,7),true,(55757/500000)⟩, ⟨areaIndex (0,7,8),true,(115583/1000000)⟩, ⟨areaIndex (3,4,8),true,(35937/250000)⟩,
   ⟨areaIndex (2,8,9),false,(116093/200000)⟩, ⟨areaIndex (0,2,8),false,(467061/1000000)⟩, ⟨areaIndex (3,7,9),true,(28003/250000)⟩,
   ⟨areaIndex (2,5,7),false,(25819/62500)⟩, ⟨areaIndex (0,2,7),false,(224657/500000)⟩, ⟨areaIndex (2,3,4),false,(140117/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 53, 15, 256, 36, 51],⟨areaIndex (2,3,7),true,(12419/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[13, 54, 16, 257, 40, 253],⟨areaIndex (2,7,9),true,(33773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 55, 17, 258, 13, 15],⟨areaIndex (3,4,7),false,(191671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 56, 18, 259, 15],⟨areaIndex (4,5,7),false,(240483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[16, 26, 257, 20, 16],⟨areaIndex (2,4,8),false,(25843/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 27, 258, 21, 16, 18],⟨areaIndex (3,4,8),false,(6437/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 250, 36, 259, 57, 60],⟨areaIndex (3,5,8),true,(112903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[16, 251, 37, 260, 259, 32],⟨areaIndex (5,8,9),true,(99669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[14, 251, 6, 38, 44, 13, 255],⟨areaIndex (3,4,7),true,(7059/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[15, 252, 7, 39, 60, 2, 46],⟨areaIndex (3,5,7),true,(154433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[16, 253, 8, 40, 60, 32, 44],⟨areaIndex (4,5,7),true,(330237/1000000)⟩⟩, .regular ⟨.polynomial 0,[15, 41],⟨areaIndex (0,2,4),true,(89837/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(89837/125000)⟩, ⟨areaIndex (4,5,7),true,(330237/1000000)⟩, ⟨areaIndex (3,5,7),true,(154433/500000)⟩,
   ⟨areaIndex (3,4,7),true,(7059/62500)⟩, ⟨areaIndex (5,8,9),true,(99669/500000)⟩, ⟨areaIndex (3,5,8),true,(112903/500000)⟩,
   ⟨areaIndex (3,4,8),false,(6437/25000)⟩, ⟨areaIndex (2,4,8),false,(25843/50000)⟩, ⟨areaIndex (4,5,7),false,(240483/500000)⟩,
   ⟨areaIndex (3,4,7),false,(191671/1000000)⟩, ⟨areaIndex (2,7,9),true,(33773/250000)⟩, ⟨areaIndex (2,3,7),true,(12419/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[33, 256],⟨areaIndex (2,4,5),true,(45191/62500)⟩⟩, .regular ⟨.polynomial 54,[15, 39, 12],⟨areaIndex (0,2,3),true,(514471/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[288, 285, 19],⟨areaIndex (0,3,4),true,(82437/250000)⟩⟩, .regular ⟨.polynomial 36,[286, 19, 36],⟨areaIndex (0,4,7),true,(331789/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[47, 20, 260],⟨areaIndex (0,5,7),true,(371493/1000000)⟩⟩, .regular ⟨.polynomial 37,[48, 44, 9],⟨areaIndex (0,5,9),true,(534731/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 282, 17],⟨areaIndex (1,2,3),true,(82683/200000)⟩⟩, .regular ⟨.polynomial 39,[19, 43, 275],⟨areaIndex (1,2,4),true,(47081/100000)⟩⟩,
   .regular ⟨.polynomial 61,[19, 35, 10],⟨areaIndex (2,3,5),true,(715319/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 36, 35, 277, 33],⟨areaIndex (1,2,7),true,(198987/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[58, 274, 280, 9, 216],⟨areaIndex (2,4,9),true,(92073/500000)⟩⟩, .regular ⟨.polynomial 56,[9, 270, 8, 281, 34],⟨areaIndex (0,3,9),true,(280167/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(280167/1000000)⟩, ⟨areaIndex (2,4,9),true,(92073/500000)⟩, ⟨areaIndex (1,2,7),true,(198987/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(715319/1000000)⟩, ⟨areaIndex (1,2,4),true,(47081/100000)⟩, ⟨areaIndex (1,2,3),true,(82683/200000)⟩,
   ⟨areaIndex (0,5,9),true,(534731/1000000)⟩, ⟨areaIndex (0,5,7),true,(371493/1000000)⟩, ⟨areaIndex (0,4,7),true,(331789/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(82437/250000)⟩, ⟨areaIndex (0,2,3),true,(514471/1000000)⟩, ⟨areaIndex (2,4,5),true,(45191/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[3, 271, 282, 273, 35],⟨areaIndex (3,5,9),true,(268253/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 272, 10, 2, 262],⟨areaIndex (2,3,4),true,(146157/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[263, 37, 14, 273, 11],⟨areaIndex (2,4,9),false,(269507/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 274, 4, 276, 38],⟨areaIndex (4,5,9),true,(301069/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[305, 280, 10, 42, 260],⟨areaIndex (0,2,5),true,(143707/500000)⟩⟩, .regular ⟨.polynomial 12,[8, 273, 282, 19, 38],⟨areaIndex (3,5,8),true,(230569/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 45, 13, 286, 26],⟨areaIndex (0,2,7),true,(66637/250000)⟩⟩, .regular ⟨.polynomial 63,[287, 21, 46, 22, 27],⟨areaIndex (2,3,7),true,(25201/200000)⟩⟩,
   .regular ⟨.polynomial 45,[306, 54, 303, 2, 26],⟨areaIndex (0,5,8),true,(86133/500000)⟩⟩, .regular ⟨.polynomial 57,[48, 307, 277, 19, 286, 59, 271],⟨areaIndex (2,7,8),true,(3907/40000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 305, 8, 217, 14, 308, 41],⟨areaIndex (1,3,4),true,(8283/40000)⟩⟩, .regular ⟨.polynomial 18,[22, 39, 50, 306, 291, 2, 31],⟨areaIndex (0,2,8),true,(16353/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(16353/62500)⟩, ⟨areaIndex (1,3,4),true,(8283/40000)⟩, ⟨areaIndex (2,7,8),true,(3907/40000)⟩,
   ⟨areaIndex (0,5,8),true,(86133/500000)⟩, ⟨areaIndex (2,3,7),true,(25201/200000)⟩, ⟨areaIndex (0,2,7),true,(66637/250000)⟩,
   ⟨areaIndex (3,5,8),true,(230569/1000000)⟩, ⟨areaIndex (0,2,5),true,(143707/500000)⟩, ⟨areaIndex (4,5,9),true,(301069/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(269507/500000)⟩, ⟨areaIndex (2,3,4),true,(146157/1000000)⟩, ⟨areaIndex (3,5,9),true,(268253/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 58,[59, 310, 44, 307, 283, 40, 33],⟨areaIndex (0,8,9),true,(180323/1000000)⟩⟩, .regular ⟨.polynomial 48,[315, 293, 301, 25, 40, 11, 271],⟨areaIndex (0,3,7),true,(31733/250000)⟩⟩,
   .regular ⟨.polynomial 49,[282, 15, 281, 25, 30, 294, 33],⟨areaIndex (5,7,9),true,(99551/500000)⟩⟩, .regular ⟨.polynomial 50,[4, 54, 30, 53, 303, 26, 233],⟨areaIndex (1,4,7),true,(7551/40000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 296, 292, 31, 298, 29, 234],⟨areaIndex (4,7,9),true,(73893/500000)⟩⟩, .regular ⟨.polynomial 20,[29, 285, 297, 8, 25, 294, 51],⟨areaIndex (4,5,8),true,(253087/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[29, 285, 14, 8, 19, 286, 270],⟨areaIndex (4,7,8),true,(62493/500000)⟩⟩, .regular ⟨.polynomial 59,[44, 26, 32],⟨areaIndex (0,4,5),true,(1161/5000)⟩⟩,
   .regular ⟨.polynomial 24,[315, 48, 1],⟨areaIndex (0,4,7),true,(333569/1000000)⟩⟩, .regular ⟨.polynomial 25,[23, 309, 13],⟨areaIndex (1,2,3),true,(52249/125000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 6, 302],⟨areaIndex (1,2,4),true,(240381/500000)⟩⟩, .regular ⟨.polynomial 64,[15, 62, 37],⟨areaIndex (2,3,5),true,(358567/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(358567/500000)⟩, ⟨areaIndex (1,2,4),true,(240381/500000)⟩, ⟨areaIndex (1,2,3),true,(52249/125000)⟩,
   ⟨areaIndex (0,4,7),true,(333569/1000000)⟩, ⟨areaIndex (0,4,5),true,(1161/5000)⟩, ⟨areaIndex (4,7,8),true,(62493/500000)⟩,
   ⟨areaIndex (4,5,8),true,(253087/1000000)⟩, ⟨areaIndex (4,7,9),true,(73893/500000)⟩, ⟨areaIndex (1,4,7),true,(7551/40000)⟩,
   ⟨areaIndex (5,7,9),true,(99551/500000)⟩, ⟨areaIndex (0,3,7),true,(31733/250000)⟩, ⟨areaIndex (0,8,9),true,(180323/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 29,[304, 14, 5],⟨areaIndex (2,4,8),true,(315661/1000000)⟩⟩, .regular ⟨.polynomial 60,[302, 15, 293],⟨areaIndex (2,5,7),true,(11347/40000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(52249/125000)⟩⟩, .regular ⟨.polynomial 32,[3],⟨areaIndex (3,4,5),false,(141433/500000)⟩⟩,
   .regular ⟨.polynomial 33,[26],⟨areaIndex (2,4,5),false,(853843/1000000)⟩⟩, .regular ⟨.polynomial 33,[40],⟨areaIndex (2,3,4),false,(17309/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[294, 310, 9, 23, 294],⟨areaIndex (0,2,7),false,(445961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[295, 311, 10, 24, 26, 2],⟨areaIndex (2,5,7),false,(25361/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[296, 312, 11, 25, 32, 314, 303],⟨areaIndex (3,7,9),true,(112949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[297, 8, 328, 21, 297],⟨areaIndex (0,2,8),false,(463869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[298, 9, 329, 22, 297, 31],⟨areaIndex (2,8,9),false,(573553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[295, 51, 22, 26, 44, 308, 306],⟨areaIndex (3,4,8),true,(146707/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(146707/1000000)⟩, ⟨areaIndex (2,8,9),false,(573553/1000000)⟩, ⟨areaIndex (0,2,8),false,(463869/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(112949/1000000)⟩, ⟨areaIndex (2,5,7),false,(25361/62500)⟩, ⟨areaIndex (0,2,7),false,(445961/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(17309/62500)⟩, ⟨areaIndex (2,4,5),false,(853843/1000000)⟩, ⟨areaIndex (3,4,5),false,(141433/500000)⟩,
   ⟨areaIndex (1,2,5),true,(52249/125000)⟩, ⟨areaIndex (2,5,7),true,(11347/40000)⟩, ⟨areaIndex (2,4,8),true,(315661/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[295, 28, 324, 38, 243, 24, 334],⟨areaIndex (0,7,8),true,(116707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[255, 51, 11, 29, 340, 339, 338],⟨areaIndex (0,1,7),true,(55803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[9, 51, 12, 318, 50, 33],⟨areaIndex (0,2,7),true,(270079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[10, 52, 13, 319, 303, 19],⟨areaIndex (0,4,7),false,(462321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 53, 14, 320, 17, 13],⟨areaIndex (1,2,7),true,(51313/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 54, 15, 321, 39, 17],⟨areaIndex (2,3,7),true,(126667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[13, 55, 16, 322, 43, 318],⟨areaIndex (2,7,9),true,(136769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 56, 17, 323, 13, 15],⟨areaIndex (3,4,7),false,(186599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 57, 18, 324, 15],⟨areaIndex (4,5,7),false,(29823/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[16, 27, 322, 20, 16],⟨areaIndex (2,4,8),false,(126939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 28, 323, 21, 16, 18],⟨areaIndex (3,4,8),false,(125151/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 315, 37, 324, 23, 61],⟨areaIndex (3,5,8),true,(235149/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(235149/1000000)⟩, ⟨areaIndex (3,4,8),false,(125151/500000)⟩, ⟨areaIndex (2,4,8),false,(126939/250000)⟩,
   ⟨areaIndex (4,5,7),false,(29823/62500)⟩, ⟨areaIndex (3,4,7),false,(186599/1000000)⟩, ⟨areaIndex (2,7,9),true,(136769/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(126667/1000000)⟩, ⟨areaIndex (1,2,7),true,(51313/250000)⟩, ⟨areaIndex (0,4,7),false,(462321/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(270079/1000000)⟩, ⟨areaIndex (0,1,7),true,(55803/500000)⟩, ⟨areaIndex (0,7,8),true,(116707/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[16, 316, 38, 325, 324, 33],⟨areaIndex (5,8,9),true,(20469/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[14, 316, 6, 39, 47, 13, 320],⟨areaIndex (3,4,7),true,(57213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[15, 317, 7, 40, 26, 2, 49],⟨areaIndex (3,5,7),true,(318939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[16, 318, 8, 41, 62, 33, 47],⟨areaIndex (4,5,7),true,(168731/500000)⟩⟩,
   .regular ⟨.polynomial 0,[15, 42],⟨areaIndex (0,2,4),true,(45077/62500)⟩⟩, .regular ⟨.polynomial 34,[34, 321],⟨areaIndex (2,4,5),true,(181209/250000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 40, 12],⟨areaIndex (0,2,3),true,(261839/500000)⟩⟩, .regular ⟨.polynomial 35,[353, 350, 19],⟨areaIndex (0,3,4),true,(332707/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[351, 19, 37],⟨areaIndex (0,4,7),true,(334693/1000000)⟩⟩, .regular ⟨.polynomial 55,[48, 20, 325],⟨areaIndex (0,5,7),true,(381973/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[49, 45, 9],⟨areaIndex (0,5,9),true,(557279/1000000)⟩⟩, .regular ⟨.polynomial 38,[18, 347, 17],⟨areaIndex (1,2,3),true,(424919/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(424919/1000000)⟩, ⟨areaIndex (0,5,9),true,(557279/1000000)⟩, ⟨areaIndex (0,5,7),true,(381973/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(334693/1000000)⟩, ⟨areaIndex (0,3,4),true,(332707/1000000)⟩, ⟨areaIndex (0,2,3),true,(261839/500000)⟩,
   ⟨areaIndex (2,4,5),true,(181209/250000)⟩, ⟨areaIndex (0,2,4),true,(45077/62500)⟩, ⟨areaIndex (4,5,7),true,(168731/500000)⟩,
   ⟨areaIndex (3,5,7),true,(318939/1000000)⟩, ⟨areaIndex (3,4,7),true,(57213/500000)⟩, ⟨areaIndex (5,8,9),true,(20469/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 39,[19, 44, 340],⟨areaIndex (1,2,4),true,(487027/1000000)⟩⟩, .regular ⟨.polynomial 61,[19, 35, 10],⟨areaIndex (2,3,5),true,(729281/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 36, 35, 342, 33],⟨areaIndex (1,2,7),true,(207333/1000000)⟩⟩, .regular ⟨.polynomial 7,[61, 339, 345, 9, 281],⟨areaIndex (2,4,9),true,(37231/200000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 335, 8, 346, 34],⟨areaIndex (0,3,9),true,(14379/50000)⟩⟩, .regular ⟨.polynomial 41,[3, 336, 347, 338, 35],⟨areaIndex (3,5,9),true,(8629/31250)⟩⟩,
   .regular ⟨.polynomial 42,[13, 337, 10, 2, 327],⟨areaIndex (2,3,4),true,(147817/1000000)⟩⟩, .regular ⟨.polynomial 42,[328, 37, 14, 338, 11],⟨areaIndex (2,4,9),false,(524881/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 339, 4, 341, 38],⟨areaIndex (4,5,9),true,(152959/500000)⟩⟩, .regular ⟨.polynomial 44,[370, 345, 10, 42, 325],⟨areaIndex (0,2,5),true,(305269/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 338, 347, 19, 38],⟨areaIndex (3,5,8),true,(120121/500000)⟩⟩, .regular ⟨.polynomial 62,[14, 45, 13, 351, 26],⟨areaIndex (0,2,7),true,(13671/50000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(13671/50000)⟩, ⟨areaIndex (3,5,8),true,(120121/500000)⟩, ⟨areaIndex (0,2,5),true,(305269/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(152959/500000)⟩, ⟨areaIndex (2,4,9),false,(524881/1000000)⟩, ⟨areaIndex (2,3,4),true,(147817/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(8629/31250)⟩, ⟨areaIndex (0,3,9),true,(14379/50000)⟩, ⟨areaIndex (2,4,9),true,(37231/200000)⟩,
   ⟨areaIndex (1,2,7),true,(207333/1000000)⟩, ⟨areaIndex (2,3,5),true,(729281/1000000)⟩, ⟨areaIndex (1,2,4),true,(487027/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 63,[352, 21, 46, 22, 27],⟨areaIndex (2,3,7),true,(130187/1000000)⟩⟩, .regular ⟨.polynomial 45,[371, 55, 368, 2, 26],⟨areaIndex (0,5,8),true,(2864/15625)⟩⟩,
   .regular ⟨.polynomial 57,[48, 372, 342, 19, 351, 60, 336],⟨areaIndex (2,7,8),true,(49441/500000)⟩⟩, .regular ⟨.polynomial 46,[15, 370, 8, 282, 14, 373, 41],⟨areaIndex (1,3,4),true,(214413/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[22, 39, 50, 371, 356, 2, 31],⟨areaIndex (0,2,8),true,(134147/500000)⟩⟩, .regular ⟨.polynomial 58,[60, 375, 44, 372, 348, 40, 33],⟨areaIndex (0,8,9),true,(37623/200000)⟩⟩,
   .regular ⟨.polynomial 48,[380, 358, 366, 25, 40, 11, 336],⟨areaIndex (0,3,7),true,(127499/1000000)⟩⟩, .regular ⟨.polynomial 49,[347, 15, 346, 25, 30, 359, 33],⟨areaIndex (5,7,9),true,(102173/500000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 54, 30, 53, 368, 26, 298],⟨areaIndex (1,4,7),true,(38823/200000)⟩⟩, .regular ⟨.polynomial 51,[15, 361, 357, 31, 363, 29, 299],⟨areaIndex (4,7,9),true,(150469/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[29, 350, 362, 8, 25, 359, 51],⟨areaIndex (4,5,8),true,(10337/40000)⟩⟩, .regular ⟨.polynomial 21,[29, 350, 14, 8, 19, 351, 335],⟨areaIndex (4,7,8),true,(126299/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(126299/1000000)⟩, ⟨areaIndex (4,5,8),true,(10337/40000)⟩, ⟨areaIndex (4,7,9),true,(150469/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(38823/200000)⟩, ⟨areaIndex (5,7,9),true,(102173/500000)⟩, ⟨areaIndex (0,3,7),true,(127499/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(37623/200000)⟩, ⟨areaIndex (0,2,8),true,(134147/500000)⟩, ⟨areaIndex (1,3,4),true,(214413/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(49441/500000)⟩, ⟨areaIndex (0,5,8),true,(2864/15625)⟩, ⟨areaIndex (2,3,7),true,(130187/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 59,[44, 26, 32],⟨areaIndex (0,4,5),true,(128557/500000)⟩⟩, .regular ⟨.polynomial 24,[380, 48, 1],⟨areaIndex (0,4,7),true,(168003/500000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 374, 13],⟨areaIndex (1,2,3),true,(10763/25000)⟩⟩, .regular ⟨.polynomial 26,[24, 6, 367],⟨areaIndex (1,2,4),true,(30903/62500)⟩⟩,
   .regular ⟨.polynomial 64,[15, 62, 37],⟨areaIndex (2,3,5),true,(732801/1000000)⟩⟩, .regular ⟨.polynomial 29,[369, 14, 5],⟨areaIndex (2,4,8),true,(318181/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[367, 15, 358],⟨areaIndex (2,5,7),true,(142441/500000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(10763/25000)⟩⟩,
   .regular ⟨.polynomial 32,[3],⟨areaIndex (3,4,5),false,(267199/1000000)⟩⟩, .regular ⟨.polynomial 33,[26],⟨areaIndex (2,4,5),false,(852183/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[40],⟨areaIndex (2,3,4),false,(68791/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[359, 375, 9, 23, 359],⟨areaIndex (0,2,7),false,(110881/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(110881/250000)⟩, ⟨areaIndex (2,3,4),false,(68791/250000)⟩, ⟨areaIndex (2,4,5),false,(852183/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(267199/1000000)⟩, ⟨areaIndex (1,2,5),true,(10763/25000)⟩, ⟨areaIndex (2,5,7),true,(142441/500000)⟩,
   ⟨areaIndex (2,4,8),true,(318181/1000000)⟩, ⟨areaIndex (2,3,5),true,(732801/1000000)⟩, ⟨areaIndex (1,2,4),true,(30903/62500)⟩,
   ⟨areaIndex (1,2,3),true,(10763/25000)⟩, ⟨areaIndex (0,4,7),true,(168003/500000)⟩, ⟨areaIndex (0,4,5),true,(128557/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[360, 376, 10, 24, 26, 2],⟨areaIndex (2,5,7),false,(100161/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[361, 377, 11, 25, 32, 379, 368],⟨areaIndex (3,7,9),true,(113739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[362, 8, 393, 21, 362],⟨areaIndex (0,2,8),false,(461349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[363, 9, 394, 22, 362, 31],⟨areaIndex (2,8,9),false,(568027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[360, 51, 22, 26, 44, 373, 371],⟨areaIndex (3,4,8),true,(74419/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[360, 28, 389, 38, 308, 24, 399],⟨areaIndex (0,7,8),true,(58817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[320, 51, 11, 29, 405, 404, 403],⟨areaIndex (0,1,7),true,(22337/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[9, 51, 12, 383, 50, 33],⟨areaIndex (0,2,7),true,(274419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[10, 52, 13, 384, 368, 19],⟨areaIndex (0,4,7),false,(457567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 53, 14, 385, 17, 13],⟨areaIndex (1,2,7),true,(8491/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[12, 54, 15, 386, 42, 382],⟨areaIndex (2,7,9),true,(8623/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 55, 16, 387, 12, 14],⟨areaIndex (3,4,7),false,(182309/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(182309/1000000)⟩, ⟨areaIndex (2,7,9),true,(8623/62500)⟩, ⟨areaIndex (1,2,7),true,(8491/40000)⟩,
   ⟨areaIndex (0,4,7),false,(457567/1000000)⟩, ⟨areaIndex (0,2,7),true,(274419/1000000)⟩, ⟨areaIndex (0,1,7),true,(22337/200000)⟩,
   ⟨areaIndex (0,7,8),true,(58817/500000)⟩, ⟨areaIndex (3,4,8),true,(74419/500000)⟩, ⟨areaIndex (2,8,9),false,(568027/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(461349/1000000)⟩, ⟨areaIndex (3,7,9),true,(113739/1000000)⟩, ⟨areaIndex (2,5,7),false,(100161/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 56, 17, 388, 326, 381],⟨areaIndex (3,5,7),false,(473721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 57, 18, 389, 15],⟨areaIndex (4,5,7),false,(474301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[16, 27, 387, 20, 16],⟨areaIndex (2,4,8),false,(250379/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 28, 388, 21, 16, 18],⟨areaIndex (3,4,8),false,(121081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 380, 37, 389, 23, 61],⟨areaIndex (3,5,8),true,(30517/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[16, 381, 38, 390, 389, 33],⟨areaIndex (5,8,9),true,(208529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[14, 381, 7, 39, 47, 13, 385],⟨areaIndex (3,4,7),true,(115537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[15, 382, 8, 40, 26, 2, 49],⟨areaIndex (3,5,7),true,(329711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[16, 383, 9, 41, 62, 33, 47],⟨areaIndex (4,5,7),true,(68611/200000)⟩⟩, .regular ⟨.polynomial 0,[15, 42],⟨areaIndex (0,2,4),true,(361683/500000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 386],⟨areaIndex (2,4,5),true,(726149/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 40, 46],⟨areaIndex (0,2,3),true,(106421/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(106421/200000)⟩, ⟨areaIndex (2,4,5),true,(726149/1000000)⟩, ⟨areaIndex (0,2,4),true,(361683/500000)⟩,
   ⟨areaIndex (4,5,7),true,(68611/200000)⟩, ⟨areaIndex (3,5,7),true,(329711/1000000)⟩, ⟨areaIndex (3,4,7),true,(115537/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(208529/1000000)⟩, ⟨areaIndex (3,5,8),true,(30517/125000)⟩, ⟨areaIndex (3,4,8),false,(121081/500000)⟩,
   ⟨areaIndex (2,4,8),false,(250379/500000)⟩, ⟨areaIndex (4,5,7),false,(474301/1000000)⟩, ⟨areaIndex (3,5,7),false,(473721/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 35,[418, 415, 19],⟨areaIndex (0,3,4),true,(167419/500000)⟩⟩, .regular ⟨.polynomial 65,[419, 47, 8],⟨areaIndex (0,3,5),true,(32527/62500)⟩⟩,
   .regular ⟨.polynomial 36,[417, 20, 38],⟨areaIndex (0,4,7),true,(336933/1000000)⟩⟩, .regular ⟨.polynomial 55,[49, 21, 391],⟨areaIndex (0,5,7),true,(39393/100000)⟩⟩,
   .regular ⟨.polynomial 37,[50, 46, 10],⟨areaIndex (0,5,9),true,(28997/50000)⟩⟩, .regular ⟨.polynomial 38,[19, 413, 52],⟨areaIndex (1,2,3),true,(217731/500000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 45, 406],⟨areaIndex (1,2,4),true,(49939/100000)⟩⟩, .regular ⟨.polynomial 61,[54, 36, 11],⟨areaIndex (2,3,5),true,(37239/50000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 37, 36, 408, 34],⟨areaIndex (1,2,7),true,(213927/1000000)⟩⟩, .regular ⟨.polynomial 7,[62, 405, 411, 10, 347],⟨areaIndex (2,4,9),true,(187559/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 401, 9, 412, 35],⟨areaIndex (0,3,9),true,(293009/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 402, 413, 404, 36],⟨areaIndex (3,5,9),true,(283153/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(283153/1000000)⟩, ⟨areaIndex (0,3,9),true,(293009/1000000)⟩, ⟨areaIndex (2,4,9),true,(187559/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(213927/1000000)⟩, ⟨areaIndex (2,3,5),true,(37239/50000)⟩, ⟨areaIndex (1,2,4),true,(49939/100000)⟩,
   ⟨areaIndex (1,2,3),true,(217731/500000)⟩, ⟨areaIndex (0,5,9),true,(28997/50000)⟩, ⟨areaIndex (0,5,7),true,(39393/100000)⟩,
   ⟨areaIndex (0,4,7),true,(336933/1000000)⟩, ⟨areaIndex (0,3,5),true,(32527/62500)⟩, ⟨areaIndex (0,3,4),true,(167419/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 42,[14, 403, 11, 2, 393],⟨areaIndex (2,3,4),true,(74519/500000)⟩⟩, .regular ⟨.polynomial 42,[394, 38, 15, 404, 12],⟨areaIndex (2,4,9),false,(129077/250000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 405, 4, 407, 39],⟨areaIndex (4,5,9),true,(61763/200000)⟩⟩, .regular ⟨.polynomial 44,[436, 411, 10, 43, 391],⟨areaIndex (0,2,5),true,(64489/200000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 404, 413, 20, 39],⟨areaIndex (3,5,8),true,(249417/1000000)⟩⟩, .regular ⟨.polynomial 62,[14, 46, 13, 417, 27],⟨areaIndex (0,2,7),true,(139807/500000)⟩⟩,
   .regular ⟨.polynomial 63,[418, 22, 47, 23, 28],⟨areaIndex (2,3,7),true,(33511/250000)⟩⟩, .regular ⟨.polynomial 45,[437, 56, 434, 2, 27],⟨areaIndex (0,5,8),true,(195031/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[49, 438, 408, 20, 417, 61, 402],⟨areaIndex (2,7,8),true,(49981/500000)⟩⟩, .regular ⟨.polynomial 46,[15, 436, 8, 348, 14, 439, 42],⟨areaIndex (1,3,4),true,(13779/62500)⟩⟩,
   .regular ⟨.polynomial 18,[23, 40, 51, 437, 422, 2, 32],⟨areaIndex (0,2,8),true,(68549/250000)⟩⟩, .regular ⟨.polynomial 58,[61, 441, 45, 438, 414, 41, 35],⟨areaIndex (0,8,9),true,(97393/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(97393/500000)⟩, ⟨areaIndex (0,2,8),true,(68549/250000)⟩, ⟨areaIndex (1,3,4),true,(13779/62500)⟩,
   ⟨areaIndex (2,7,8),true,(49981/500000)⟩, ⟨areaIndex (0,5,8),true,(195031/1000000)⟩, ⟨areaIndex (2,3,7),true,(33511/250000)⟩,
   ⟨areaIndex (0,2,7),true,(139807/500000)⟩, ⟨areaIndex (3,5,8),true,(249417/1000000)⟩, ⟨areaIndex (0,2,5),true,(64489/200000)⟩,
   ⟨areaIndex (4,5,9),true,(61763/200000)⟩, ⟨areaIndex (2,4,9),false,(129077/250000)⟩, ⟨areaIndex (2,3,4),true,(74519/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 48,[446, 424, 432, 26, 41, 11, 402],⟨areaIndex (0,3,7),true,(127951/1000000)⟩⟩, .regular ⟨.polynomial 49,[413, 15, 412, 26, 31, 425, 34],⟨areaIndex (5,7,9),true,(10421/50000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 55, 31, 54, 434, 27, 364],⟨areaIndex (1,4,7),true,(198543/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 427, 423, 32, 429, 30, 365],⟨areaIndex (4,7,9),true,(152613/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[15, 2, 419, 57, 430, 31, 39],⟨areaIndex (2,4,9),true,(94423/500000)⟩⟩, .regular ⟨.polynomial 20,[31, 417, 429, 9, 26, 426, 53],⟨areaIndex (4,5,8),true,(131611/500000)⟩⟩,
   .regular ⟨.polynomial 67,[28, 417, 18, 48, 19, 418, 410],⟨areaIndex (3,7,8),true,(123999/1000000)⟩⟩, .regular ⟨.polynomial 21,[32, 418, 16, 10, 2, 419, 403],⟨areaIndex (4,7,8),true,(127389/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[416, 31, 57],⟨areaIndex (0,2,3),false,(101607/125000)⟩⟩, .regular ⟨.polynomial 69,[15, 8, 14],⟨areaIndex (0,2,3),true,(541609/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[452, 14, 17],⟨areaIndex (0,3,5),true,(67181/125000)⟩⟩, .regular ⟨.polynomial 59,[50, 31, 38],⟨areaIndex (0,4,5),true,(139709/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(139709/500000)⟩, ⟨areaIndex (0,3,5),true,(67181/125000)⟩, ⟨areaIndex (0,2,3),true,(541609/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(101607/125000)⟩, ⟨areaIndex (4,7,8),true,(127389/1000000)⟩, ⟨areaIndex (3,7,8),true,(123999/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(131611/500000)⟩, ⟨areaIndex (2,4,9),true,(94423/500000)⟩, ⟨areaIndex (4,7,9),true,(152613/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(198543/1000000)⟩, ⟨areaIndex (5,7,9),true,(10421/50000)⟩, ⟨areaIndex (0,3,7),true,(127951/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 24,[451, 54, 4],⟨areaIndex (0,4,7),true,(338023/1000000)⟩⟩, .regular ⟨.polynomial 25,[28, 445, 18],⟨areaIndex (1,2,3),true,(440971/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[29, 11, 438],⟨areaIndex (1,2,4),true,(50547/100000)⟩⟩, .regular ⟨.polynomial 64,[20, 68, 43],⟨areaIndex (2,3,5),true,(748637/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[440, 19, 8],⟨areaIndex (2,4,8),true,(320351/1000000)⟩⟩, .regular ⟨.polynomial 60,[438, 20, 429],⟨areaIndex (2,5,7),true,(142981/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(440971/1000000)⟩⟩, .regular ⟨.polynomial 32,[3],⟨areaIndex (3,4,5),false,(251363/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[31],⟨areaIndex (2,4,5),false,(425481/500000)⟩⟩, .regular ⟨.polynomial 33,[46],⟨areaIndex (2,3,4),false,(273851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[430, 446, 9, 28, 430],⟨areaIndex (0,2,7),false,(441507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[431, 447, 10, 29, 31, 2],⟨areaIndex (2,5,7),false,(198113/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(198113/500000)⟩, ⟨areaIndex (0,2,7),false,(441507/1000000)⟩, ⟨areaIndex (2,3,4),false,(273851/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(425481/500000)⟩, ⟨areaIndex (3,4,5),false,(251363/1000000)⟩, ⟨areaIndex (1,2,5),true,(440971/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(142981/500000)⟩, ⟨areaIndex (2,4,8),true,(320351/1000000)⟩, ⟨areaIndex (2,3,5),true,(748637/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(50547/100000)⟩, ⟨areaIndex (1,2,3),true,(440971/1000000)⟩, ⟨areaIndex (0,4,7),true,(338023/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[432, 448, 11, 30, 37, 450, 439],⟨areaIndex (3,7,9),true,(57159/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[433, 8, 464, 26, 433],⟨areaIndex (0,2,8),false,(459179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[434, 9, 465, 27, 433, 36],⟨areaIndex (2,8,9),false,(564189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[431, 57, 27, 31, 50, 444, 442],⟨areaIndex (3,4,8),true,(150391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[431, 33, 460, 43, 379, 29, 470],⟨areaIndex (0,7,8),true,(118459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[391, 57, 11, 34, 476, 475, 474],⟨areaIndex (0,1,7),true,(27939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[9, 57, 12, 454, 21, 53, 19],⟨areaIndex (0,3,7),false,(279607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[10, 58, 13, 455, 439, 19],⟨areaIndex (0,4,7),false,(226713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 59, 14, 456, 17, 13],⟨areaIndex (1,2,7),true,(218053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[12, 60, 15, 457, 28, 453],⟨areaIndex (2,7,9),true,(69653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 61, 16, 458, 12, 14],⟨areaIndex (3,4,7),false,(179367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 62, 17, 459, 397, 452],⟨areaIndex (3,5,7),false,(471831/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(471831/1000000)⟩, ⟨areaIndex (3,4,7),false,(179367/1000000)⟩, ⟨areaIndex (2,7,9),true,(69653/500000)⟩,
   ⟨areaIndex (1,2,7),true,(218053/1000000)⟩, ⟨areaIndex (0,4,7),false,(226713/500000)⟩, ⟨areaIndex (0,3,7),false,(279607/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(27939/250000)⟩, ⟨areaIndex (0,7,8),true,(118459/1000000)⟩, ⟨areaIndex (3,4,8),true,(150391/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(564189/1000000)⟩, ⟨areaIndex (0,2,8),false,(459179/1000000)⟩, ⟨areaIndex (3,7,9),true,(57159/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[15, 63, 18, 460, 15],⟨areaIndex (4,5,7),false,(59/125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[16, 31, 458, 20, 16],⟨areaIndex (2,4,8),false,(24737/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 32, 459, 21, 16, 18],⟨areaIndex (3,4,8),false,(235457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 451, 42, 460, 23, 67],⟨areaIndex (3,5,8),true,(253103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[16, 452, 43, 461, 460, 38],⟨areaIndex (5,8,9),true,(211811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[14, 452, 7, 44, 52, 13, 456],⟨areaIndex (3,4,7),true,(116407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[15, 453, 8, 45, 26, 2, 54],⟨areaIndex (3,5,7),true,(34011/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[16, 454, 9, 46, 68, 37, 52],⟨areaIndex (4,5,7),true,(43451/125000)⟩⟩,
   .regular ⟨.polynomial 0,[15, 47],⟨areaIndex (0,2,4),true,(725271/1000000)⟩⟩, .regular ⟨.polynomial 34,[37, 457],⟨areaIndex (2,4,5),true,(727239/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[488, 485, 18],⟨areaIndex (0,3,4),true,(336391/1000000)⟩⟩, .regular ⟨.polynomial 65,[489, 51, 7],⟨areaIndex (0,3,5),true,(270567/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(270567/500000)⟩, ⟨areaIndex (0,3,4),true,(336391/1000000)⟩, ⟨areaIndex (2,4,5),true,(727239/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(725271/1000000)⟩, ⟨areaIndex (4,5,7),true,(43451/125000)⟩, ⟨areaIndex (3,5,7),true,(34011/100000)⟩,
   ⟨areaIndex (3,4,7),true,(116407/1000000)⟩, ⟨areaIndex (5,8,9),true,(211811/1000000)⟩, ⟨areaIndex (3,5,8),true,(253103/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(235457/1000000)⟩, ⟨areaIndex (2,4,8),false,(24737/50000)⟩, ⟨areaIndex (4,5,7),false,(59/125)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 36,[487, 19, 40],⟨areaIndex (0,4,7),true,(10589/31250)⟩⟩, .regular ⟨.polynomial 55,[53, 20, 461],⟨areaIndex (0,5,7),true,(40649/100000)⟩⟩,
   .regular ⟨.polynomial 37,[54, 50, 9],⟨areaIndex (0,5,9),true,(150407/250000)⟩⟩, .regular ⟨.polynomial 38,[18, 483, 56],⟨areaIndex (1,2,3),true,(445097/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 49, 476],⟨areaIndex (1,2,4),true,(127399/250000)⟩⟩, .regular ⟨.polynomial 61,[58, 35, 10],⟨areaIndex (2,3,5),true,(190029/250000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 36, 35, 478, 33],⟨areaIndex (1,2,7),true,(2743/12500)⟩⟩, .regular ⟨.polynomial 56,[45, 470, 8, 481, 33],⟨areaIndex (0,3,9),true,(298169/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 471, 482, 473, 34],⟨areaIndex (3,5,9),true,(144859/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 472, 10, 52, 462],⟨areaIndex (2,3,4),true,(150071/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[463, 36, 13, 473, 11],⟨areaIndex (2,4,9),false,(63749/125000)⟩⟩, .regular ⟨.polynomial 43,[13, 474, 54, 476, 37],⟨areaIndex (4,5,9),true,(311103/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(311103/1000000)⟩, ⟨areaIndex (2,4,9),false,(63749/125000)⟩, ⟨areaIndex (2,3,4),true,(150071/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(144859/500000)⟩, ⟨areaIndex (0,3,9),true,(298169/1000000)⟩, ⟨areaIndex (1,2,7),true,(2743/12500)⟩,
   ⟨areaIndex (2,3,5),true,(190029/250000)⟩, ⟨areaIndex (1,2,4),true,(127399/250000)⟩, ⟨areaIndex (1,2,3),true,(445097/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(150407/250000)⟩, ⟨areaIndex (0,5,7),true,(40649/100000)⟩, ⟨areaIndex (0,4,7),true,(10589/31250)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 44,[505, 480, 9, 41, 460],⟨areaIndex (0,2,5),true,(169239/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 473, 482, 18, 37],⟨areaIndex (3,5,8),true,(258239/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[13, 44, 12, 486, 25],⟨areaIndex (0,2,7),true,(285383/1000000)⟩⟩, .regular ⟨.polynomial 63,[487, 20, 45, 21, 26],⟨areaIndex (2,3,7),true,(68769/500000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 476, 46, 57, 28],⟨areaIndex (2,7,8),true,(102261/1000000)⟩⟩, .regular ⟨.polynomial 45,[507, 59, 504, 3, 26],⟨areaIndex (0,5,8),true,(51491/250000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 505, 8, 417, 13, 508, 40],⟨areaIndex (1,3,4),true,(225747/1000000)⟩⟩, .regular ⟨.polynomial 18,[21, 38, 49, 506, 491, 1, 30],⟨areaIndex (0,2,8),true,(279443/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[64, 510, 43, 507, 483, 39, 33],⟨areaIndex (0,8,9),true,(9991/50000)⟩⟩, .regular ⟨.polynomial 48,[515, 493, 501, 24, 39, 11, 471],⟨areaIndex (0,3,7),true,(128347/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[482, 65, 481, 24, 29, 494, 32],⟨areaIndex (5,7,9),true,(212019/1000000)⟩⟩, .regular ⟨.polynomial 50,[4, 53, 29, 52, 503, 25, 433],⟨areaIndex (1,4,7),true,(202337/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(202337/1000000)⟩, ⟨areaIndex (5,7,9),true,(212019/1000000)⟩, ⟨areaIndex (0,3,7),true,(128347/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(9991/50000)⟩, ⟨areaIndex (0,2,8),true,(279443/1000000)⟩, ⟨areaIndex (1,3,4),true,(225747/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(51491/250000)⟩, ⟨areaIndex (2,7,8),true,(102261/1000000)⟩, ⟨areaIndex (2,3,7),true,(68769/500000)⟩,
   ⟨areaIndex (0,2,7),true,(285383/1000000)⟩, ⟨areaIndex (3,5,8),true,(258239/1000000)⟩, ⟨areaIndex (0,2,5),true,(169239/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 51,[15, 496, 492, 30, 498, 28, 434],⟨areaIndex (4,7,9),true,(77209/500000)⟩⟩, .regular ⟨.polynomial 72,[16, 56, 493, 45, 499, 67, 435],⟨areaIndex (4,8,9),true,(24439/100000)⟩⟩,
   .regular ⟨.polynomial 66,[16, 3, 489, 56, 500, 30, 38],⟨areaIndex (2,4,9),true,(96157/500000)⟩⟩, .regular ⟨.polynomial 20,[30, 487, 499, 9, 26, 496, 52],⟨areaIndex (4,5,8),true,(267533/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[28, 487, 19, 47, 20, 488, 480],⟨areaIndex (3,7,8),true,(127887/1000000)⟩⟩, .regular ⟨.polynomial 21,[31, 488, 17, 12, 2, 489, 473],⟨areaIndex (4,7,8),true,(128891/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[486, 31, 56],⟨areaIndex (0,2,3),false,(80999/100000)⟩⟩, .regular ⟨.polynomial 69,[16, 9, 15],⟨areaIndex (0,2,3),true,(137817/250000)⟩⟩,
   .regular ⟨.polynomial 70,[522, 14, 18],⟨areaIndex (0,3,5),true,(557203/1000000)⟩⟩, .regular ⟨.polynomial 59,[49, 31, 37],⟨areaIndex (0,4,5),true,(4698/15625)⟩⟩,
   .regular ⟨.polynomial 24,[521, 53, 4],⟨areaIndex (0,4,7),true,(6807/20000)⟩⟩, .regular ⟨.polynomial 73,[522, 14, 9],⟨areaIndex (0,4,9),true,(53721/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(53721/100000)⟩, ⟨areaIndex (0,4,7),true,(6807/20000)⟩, ⟨areaIndex (0,4,5),true,(4698/15625)⟩,
   ⟨areaIndex (0,3,5),true,(557203/1000000)⟩, ⟨areaIndex (0,2,3),true,(137817/250000)⟩, ⟨areaIndex (0,2,3),false,(80999/100000)⟩,
   ⟨areaIndex (4,7,8),true,(128891/1000000)⟩, ⟨areaIndex (3,7,8),true,(127887/1000000)⟩, ⟨areaIndex (4,5,8),true,(267533/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(96157/500000)⟩, ⟨areaIndex (4,8,9),true,(24439/100000)⟩, ⟨areaIndex (4,7,9),true,(77209/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 25,[29, 516, 20],⟨areaIndex (1,2,3),true,(224989/500000)⟩⟩, .regular ⟨.polynomial 26,[30, 13, 509],⟨areaIndex (1,2,4),true,(514777/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 68, 43],⟨areaIndex (2,3,5),true,(76361/100000)⟩⟩, .regular ⟨.polynomial 29,[511, 22, 9],⟨areaIndex (2,4,8),true,(40519/125000)⟩⟩,
   .regular ⟨.polynomial 60,[509, 23, 500],⟨areaIndex (2,5,7),true,(288261/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(224989/500000)⟩⟩,
   .regular ⟨.polynomial 32,[3],⟨areaIndex (3,4,5),false,(23639/100000)⟩⟩, .regular ⟨.polynomial 33,[33],⟨areaIndex (2,4,5),false,(849929/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[46],⟨areaIndex (2,3,4),false,(272761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[501, 517, 10, 30, 501],⟨areaIndex (0,2,7),false,(21959/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[502, 518, 11, 31, 33, 2],⟨areaIndex (2,5,7),false,(391727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[503, 519, 12, 32, 39, 521, 510],⟨areaIndex (3,7,9),true,(28717/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(28717/250000)⟩, ⟨areaIndex (2,5,7),false,(391727/1000000)⟩, ⟨areaIndex (0,2,7),false,(21959/50000)⟩,
   ⟨areaIndex (2,3,4),false,(272761/1000000)⟩, ⟨areaIndex (2,4,5),false,(849929/1000000)⟩, ⟨areaIndex (3,4,5),false,(23639/100000)⟩,
   ⟨areaIndex (1,2,5),true,(224989/500000)⟩, ⟨areaIndex (2,5,7),true,(288261/1000000)⟩, ⟨areaIndex (2,4,8),true,(40519/125000)⟩,
   ⟨areaIndex (2,3,5),true,(76361/100000)⟩, ⟨areaIndex (1,2,4),true,(514777/1000000)⟩, ⟨areaIndex (1,2,3),true,(224989/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[504, 8, 535, 28, 504],⟨areaIndex (0,2,8),false,(227689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[505, 9, 536, 29, 504, 38],⟨areaIndex (2,8,9),false,(280549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,7, false⟩,[66, 20, 69, 537, 67, 63],⟨areaIndex (3,7,8),false,(196071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[503, 58, 30, 33, 52, 516, 514],⟨areaIndex (3,4,8),true,(151669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[503, 36, 532, 45, 451, 32, 542],⟨areaIndex (0,7,8),true,(119193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[463, 58, 12, 37, 548, 547, 546],⟨areaIndex (0,1,7),true,(111907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[10, 58, 13, 526, 23, 55, 21],⟨areaIndex (0,3,7),false,(135793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[11, 59, 14, 527, 511, 21],⟨areaIndex (0,4,7),false,(448231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 60, 15, 528, 18, 14],⟨areaIndex (1,2,7),true,(55957/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[13, 61, 16, 529, 30, 525],⟨areaIndex (2,7,9),true,(141163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 62, 17, 530, 13, 15],⟨areaIndex (3,4,7),false,(11017/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 63, 18, 531, 469, 524],⟨areaIndex (3,5,7),false,(468597/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(468597/1000000)⟩, ⟨areaIndex (3,4,7),false,(11017/62500)⟩, ⟨areaIndex (2,7,9),true,(141163/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(55957/250000)⟩, ⟨areaIndex (0,4,7),false,(448231/1000000)⟩, ⟨areaIndex (0,3,7),false,(135793/500000)⟩,
   ⟨areaIndex (0,1,7),true,(111907/1000000)⟩, ⟨areaIndex (0,7,8),true,(119193/1000000)⟩, ⟨areaIndex (3,4,8),true,(151669/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(196071/1000000)⟩, ⟨areaIndex (2,8,9),false,(280549/500000)⟩, ⟨areaIndex (0,2,8),false,(227689/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[16, 64, 19, 532, 16],⟨areaIndex (4,5,7),false,(117167/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 33, 530, 21, 16, 18],⟨areaIndex (3,4,8),false,(57261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 522, 45, 531, 23, 67],⟨areaIndex (3,5,8),true,(131017/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[16, 523, 46, 532, 531, 40],⟨areaIndex (5,8,9),true,(107549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[14, 523, 6, 47, 54, 12, 527],⟨areaIndex (3,4,7),true,(117219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[15, 524, 7, 48, 26, 2, 56],⟨areaIndex (3,5,7),true,(350213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[16, 525, 8, 49, 68, 38, 54],⟨areaIndex (4,5,7),true,(87917/250000)⟩⟩, .regular ⟨.polynomial 0,[14, 50],⟨areaIndex (0,2,4),true,(45519/62500)⟩⟩,
   .regular ⟨.polynomial 35,[558, 555, 16],⟨areaIndex (0,3,4),true,(337669/1000000)⟩⟩, .regular ⟨.polynomial 65,[559, 51, 6],⟨areaIndex (0,3,5),true,(280499/500000)⟩⟩,
   .regular ⟨.polynomial 36,[557, 17, 40],⟨areaIndex (0,4,7),true,(85271/250000)⟩⟩, .regular ⟨.polynomial 55,[53, 18, 531],⟨areaIndex (0,5,7),true,(418157/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(418157/1000000)⟩, ⟨areaIndex (0,4,7),true,(85271/250000)⟩, ⟨areaIndex (0,3,5),true,(280499/500000)⟩,
   ⟨areaIndex (0,3,4),true,(337669/1000000)⟩, ⟨areaIndex (0,2,4),true,(45519/62500)⟩, ⟨areaIndex (4,5,7),true,(87917/250000)⟩,
   ⟨areaIndex (3,5,7),true,(350213/1000000)⟩, ⟨areaIndex (3,4,7),true,(117219/1000000)⟩, ⟨areaIndex (5,8,9),true,(107549/500000)⟩,
   ⟨areaIndex (3,5,8),true,(131017/500000)⟩, ⟨areaIndex (3,4,8),false,(57261/250000)⟩, ⟨areaIndex (4,5,7),false,(117167/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 37,[54, 51, 8],⟨areaIndex (0,5,9),true,(310441/500000)⟩⟩, .regular ⟨.polynomial 38,[16, 553, 57],⟨areaIndex (1,2,3),true,(227183/500000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 50, 546],⟨areaIndex (1,2,4),true,(103833/200000)⟩⟩, .regular ⟨.polynomial 61,[59, 34, 9],⟨areaIndex (2,3,5),true,(194003/250000)⟩⟩,
   .regular ⟨.polynomial 3,[548, 35, 9],⟨areaIndex (2,4,5),true,(732929/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 36, 35, 549, 33],⟨areaIndex (1,2,7),true,(56329/250000)⟩⟩,
   .regular ⟨.polynomial 56,[46, 541, 9, 552, 33],⟨areaIndex (0,3,9),true,(30309/100000)⟩⟩, .regular ⟨.polynomial 41,[3, 542, 553, 544, 34],⟨areaIndex (3,5,9),true,(37037/125000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 543, 11, 53, 533],⟨areaIndex (2,3,4),true,(38003/250000)⟩⟩, .regular ⟨.polynomial 42,[534, 36, 13, 544, 12],⟨areaIndex (2,4,9),false,(504409/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 545, 55, 547, 37],⟨areaIndex (4,5,9),true,(78867/250000)⟩⟩, .regular ⟨.polynomial 44,[576, 551, 10, 41, 531],⟨areaIndex (0,2,5),true,(35293/100000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(35293/100000)⟩, ⟨areaIndex (4,5,9),true,(78867/250000)⟩, ⟨areaIndex (2,4,9),false,(504409/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(38003/250000)⟩, ⟨areaIndex (3,5,9),true,(37037/125000)⟩, ⟨areaIndex (0,3,9),true,(30309/100000)⟩,
   ⟨areaIndex (1,2,7),true,(56329/250000)⟩, ⟨areaIndex (2,4,5),true,(732929/1000000)⟩, ⟨areaIndex (2,3,5),true,(194003/250000)⟩,
   ⟨areaIndex (1,2,4),true,(103833/200000)⟩, ⟨areaIndex (1,2,3),true,(227183/500000)⟩, ⟨areaIndex (0,5,9),true,(310441/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 12,[8, 544, 553, 18, 37],⟨areaIndex (3,5,8),true,(267377/1000000)⟩⟩, .regular ⟨.polynomial 62,[14, 44, 13, 557, 24],⟨areaIndex (0,2,7),true,(58553/200000)⟩⟩,
   .regular ⟨.polynomial 63,[558, 20, 45, 21, 25],⟨areaIndex (2,3,7),true,(141591/1000000)⟩⟩, .regular ⟨.polynomial 71,[0, 547, 46, 58, 27],⟨areaIndex (2,7,8),true,(106771/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[22, 547, 40, 548, 37],⟨areaIndex (5,7,9),true,(55149/250000)⟩⟩, .regular ⟨.polynomial 45,[579, 61, 576, 4, 27],⟨areaIndex (0,5,8),true,(27149/125000)⟩⟩,
   .regular ⟨.polynomial 75,[550, 54, 549, 56, 1, 577, 34],⟨areaIndex (5,8,9),true,(43923/200000)⟩⟩, .regular ⟨.polynomial 46,[17, 578, 10, 490, 16, 581, 42],⟨areaIndex (1,3,4),true,(231901/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 39, 51, 579, 564, 2, 31],⟨areaIndex (0,2,8),true,(2867/10000)⟩⟩, .regular ⟨.polynomial 58,[68, 583, 45, 580, 556, 40, 34],⟨areaIndex (0,8,9),true,(204959/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[588, 566, 574, 26, 40, 13, 544],⟨areaIndex (0,3,7),true,(129027/1000000)⟩⟩, .regular ⟨.polynomial 50,[3, 54, 30, 53, 575, 18, 505],⟨areaIndex (1,4,7),true,(6469/31250)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(6469/31250)⟩, ⟨areaIndex (0,3,7),true,(129027/1000000)⟩, ⟨areaIndex (0,8,9),true,(204959/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(2867/10000)⟩, ⟨areaIndex (1,3,4),true,(231901/1000000)⟩, ⟨areaIndex (5,8,9),true,(43923/200000)⟩,
   ⟨areaIndex (0,5,8),true,(27149/125000)⟩, ⟨areaIndex (5,7,9),true,(55149/250000)⟩, ⟨areaIndex (2,7,8),true,(106771/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(141591/1000000)⟩, ⟨areaIndex (0,2,7),true,(58553/200000)⟩, ⟨areaIndex (3,5,8),true,(267377/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 51,[16, 568, 564, 31, 570, 29, 506],⟨areaIndex (4,7,9),true,(15613/100000)⟩⟩, .regular ⟨.polynomial 72,[17, 57, 565, 45, 571, 69, 507],⟨areaIndex (4,8,9),true,(399/1600)⟩⟩,
   .regular ⟨.polynomial 76,[29, 558, 585, 32, 588, 31, 36],⟨areaIndex (0,5,7),true,(211047/500000)⟩⟩, .regular ⟨.polynomial 66,[18, 10, 562, 58, 573, 32, 39],⟨areaIndex (2,4,9),true,(49641/250000)⟩⟩,
   .regular ⟨.polynomial 20,[32, 560, 572, 10, 29, 569, 54],⟨areaIndex (4,5,8),true,(272443/1000000)⟩⟩, .regular ⟨.polynomial 67,[31, 560, 21, 48, 22, 561, 553],⟨areaIndex (3,7,8),true,(32911/250000)⟩⟩,
   .regular ⟨.polynomial 77,[21, 562, 567, 14, 25, 0, 512],⟨areaIndex (4,7,8),true,(132913/1000000)⟩⟩, .regular ⟨.polynomial 69,[17, 8, 16],⟨areaIndex (0,2,3),true,(563383/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[48, 5, 37],⟨areaIndex (0,4,5),true,(325531/1000000)⟩⟩, .regular ⟨.polynomial 24,[592, 52, 2],⟨areaIndex (0,4,7),true,(172553/500000)⟩⟩,
   .regular ⟨.polynomial 73,[593, 12, 8],⟨areaIndex (0,4,9),true,(273667/500000)⟩⟩, .regular ⟨.polynomial 25,[29, 587, 20],⟨areaIndex (1,2,3),true,(459907/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(459907/1000000)⟩, ⟨areaIndex (0,4,9),true,(273667/500000)⟩, ⟨areaIndex (0,4,7),true,(172553/500000)⟩,
   ⟨areaIndex (0,4,5),true,(325531/1000000)⟩, ⟨areaIndex (0,2,3),true,(563383/1000000)⟩, ⟨areaIndex (4,7,8),true,(132913/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(32911/250000)⟩, ⟨areaIndex (4,5,8),true,(272443/1000000)⟩, ⟨areaIndex (2,4,9),true,(49641/250000)⟩,
   ⟨areaIndex (0,5,7),true,(211047/500000)⟩, ⟨areaIndex (4,8,9),true,(399/1600)⟩, ⟨areaIndex (4,7,9),true,(15613/100000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 78,[558, 66, 31],⟨areaIndex (1,4,5),true,(416211/1000000)⟩⟩, .regular ⟨.polynomial 26,[31, 13, 581],⟨areaIndex (1,2,4),true,(131331/250000)⟩⟩,
   .regular ⟨.polynomial 64,[23, 69, 44],⟨areaIndex (2,3,5),true,(156013/200000)⟩⟩, .regular ⟨.polynomial 27,[24, 23, 9],⟨areaIndex (2,3,8),true,(190003/500000)⟩⟩,
   .regular ⟨.polynomial 29,[584, 24, 9],⟨areaIndex (2,4,8),true,(83171/250000)⟩⟩, .regular ⟨.polynomial 60,[582, 25, 573],⟨areaIndex (2,5,7),true,(292771/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(459907/1000000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (3,4,5),false,(43987/200000)⟩⟩,
   .regular ⟨.polynomial 33,[35],⟨areaIndex (2,4,5),false,(211997/250000)⟩⟩, .regular ⟨.polynomial 33,[40],⟨areaIndex (2,3,4),false,(267071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[574, 590, 12, 32, 574],⟨areaIndex (0,2,7),false,(54303/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[575, 591, 13, 33, 35, 2],⟨areaIndex (2,5,7),false,(96147/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(96147/250000)⟩, ⟨areaIndex (0,2,7),false,(54303/125000)⟩, ⟨areaIndex (2,3,4),false,(267071/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(211997/250000)⟩, ⟨areaIndex (3,4,5),false,(43987/200000)⟩, ⟨areaIndex (1,2,5),true,(459907/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(292771/1000000)⟩, ⟨areaIndex (2,4,8),true,(83171/250000)⟩, ⟨areaIndex (2,3,8),true,(190003/500000)⟩,
   ⟨areaIndex (2,3,5),true,(156013/200000)⟩, ⟨areaIndex (1,2,4),true,(131331/250000)⟩, ⟨areaIndex (1,4,5),true,(416211/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[576, 592, 14, 34, 575, 38],⟨areaIndex (2,7,9),false,(355893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[577, 593, 15, 35, 42, 595, 584],⟨areaIndex (3,7,9),true,(1803/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[578, 9, 609, 29, 578],⟨areaIndex (0,2,8),false,(223423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,7, false⟩,[67, 20, 70, 610, 68, 64],⟨areaIndex (3,7,8),false,(189891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[576, 33, 30, 34, 55, 589, 587],⟨areaIndex (3,4,8),true,(3083/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[576, 38, 605, 47, 524, 32, 615],⟨areaIndex (0,7,8),true,(120201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[536, 60, 12, 39, 621, 620, 619],⟨areaIndex (0,1,7),true,(112203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[10, 60, 13, 599, 583, 22],⟨areaIndex (0,4,7),false,(439893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[11, 61, 14, 600, 18, 13],⟨areaIndex (1,2,7),true,(3622/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[12, 62, 15, 601, 579, 20],⟨areaIndex (1,4,7),false,(372261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[13, 63, 16, 602, 30, 598],⟨areaIndex (2,7,9),true,(72333/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 64, 17, 603, 13, 15],⟨areaIndex (3,4,7),false,(33939/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(33939/200000)⟩, ⟨areaIndex (2,7,9),true,(72333/500000)⟩, ⟨areaIndex (1,4,7),false,(372261/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(3622/15625)⟩, ⟨areaIndex (0,4,7),false,(439893/1000000)⟩, ⟨areaIndex (0,1,7),true,(112203/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(120201/1000000)⟩, ⟨areaIndex (3,4,8),true,(3083/20000)⟩, ⟨areaIndex (3,7,8),false,(189891/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(223423/500000)⟩, ⟨areaIndex (3,7,9),true,(1803/15625)⟩, ⟨areaIndex (2,7,9),false,(355893/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 65, 18, 604, 542, 597],⟨areaIndex (3,5,7),false,(18491/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[16, 66, 19, 605, 16],⟨areaIndex (4,5,7),false,(462217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[17, 33, 603, 21, 16, 18],⟨areaIndex (3,4,8),false,(219289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[15, 595, 47, 604, 579, 14],⟨areaIndex (2,8,9),false,(556117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 596, 48, 605, 25, 70],⟨areaIndex (3,5,8),true,(6833/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[17, 597, 49, 606, 609, 3],⟨areaIndex (4,7,8),false,(27023/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 598, 50, 607, 606, 49],⟨areaIndex (5,8,9),true,(44233/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 598, 8, 51, 58, 14, 602],⟨areaIndex (3,4,7),true,(4751/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[4, 599, 9, 52, 29, 3, 60],⟨areaIndex (3,5,7),true,(181237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[5, 600, 10, 53, 64, 40, 58],⟨areaIndex (4,5,7),true,(357711/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 54],⟨areaIndex (0,2,4),true,(366911/500000)⟩⟩, .regular ⟨.polynomial 35,[633, 630, 18],⟨areaIndex (0,3,4),true,(6803/20000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(6803/20000)⟩, ⟨areaIndex (0,2,4),true,(366911/500000)⟩, ⟨areaIndex (4,5,7),true,(357711/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(181237/500000)⟩, ⟨areaIndex (3,4,7),true,(4751/40000)⟩, ⟨areaIndex (5,8,9),true,(44233/200000)⟩,
   ⟨areaIndex (4,7,8),false,(27023/125000)⟩, ⟨areaIndex (3,5,8),true,(6833/25000)⟩, ⟨areaIndex (2,8,9),false,(556117/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(219289/1000000)⟩, ⟨areaIndex (4,5,7),false,(462217/1000000)⟩, ⟨areaIndex (3,5,7),false,(18491/40000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 65,[634, 54, 7],⟨areaIndex (0,3,5),true,(72939/125000)⟩⟩, .regular ⟨.polynomial 36,[632, 19, 42],⟨areaIndex (0,4,7),true,(173057/500000)⟩⟩,
   .regular ⟨.polynomial 55,[56, 20, 606],⟨areaIndex (0,5,7),true,(430393/1000000)⟩⟩, .regular ⟨.polynomial 37,[57, 53, 8],⟨areaIndex (0,5,9),true,(160829/250000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 628, 61],⟨areaIndex (1,2,3),true,(466399/1000000)⟩⟩, .regular ⟨.polynomial 39,[20, 53, 621],⟨areaIndex (1,2,4),true,(66477/125000)⟩⟩,
   .regular ⟨.polynomial 61,[63, 36, 9],⟨areaIndex (2,3,5),true,(199209/250000)⟩⟩, .regular ⟨.polynomial 3,[623, 37, 9],⟨areaIndex (2,4,5),true,(371741/500000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 38, 37, 624, 35],⟨areaIndex (1,2,7),true,(4681/20000)⟩⟩, .regular ⟨.polynomial 56,[49, 616, 9, 627, 35],⟨areaIndex (0,3,9),true,(31463/100000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 617, 628, 619, 36],⟨areaIndex (3,5,9),true,(15493/50000)⟩⟩, .regular ⟨.polynomial 79,[43, 618, 629, 30, 37],⟨areaIndex (3,8,9),true,(46501/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(46501/250000)⟩, ⟨areaIndex (3,5,9),true,(15493/50000)⟩, ⟨areaIndex (0,3,9),true,(31463/100000)⟩,
   ⟨areaIndex (1,2,7),true,(4681/20000)⟩, ⟨areaIndex (2,4,5),true,(371741/500000)⟩, ⟨areaIndex (2,3,5),true,(199209/250000)⟩,
   ⟨areaIndex (1,2,4),true,(66477/125000)⟩, ⟨areaIndex (1,2,3),true,(466399/1000000)⟩, ⟨areaIndex (0,5,9),true,(160829/250000)⟩,
   ⟨areaIndex (0,5,7),true,(430393/1000000)⟩, ⟨areaIndex (0,4,7),true,(173057/500000)⟩, ⟨areaIndex (0,3,5),true,(72939/125000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 42,[13, 619, 12, 56, 609],⟨areaIndex (2,3,4),true,(155583/1000000)⟩⟩, .regular ⟨.polynomial 42,[610, 39, 14, 620, 13],⟨areaIndex (2,4,9),false,(242311/500000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 621, 58, 623, 40],⟨areaIndex (4,5,9),true,(328041/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 619, 628, 18, 39],⟨areaIndex (3,5,8),true,(280341/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 46, 13, 632, 26],⟨areaIndex (0,2,7),true,(305827/1000000)⟩⟩, .regular ⟨.polynomial 63,[633, 20, 47, 21, 27],⟨areaIndex (2,3,7),true,(37041/250000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 622, 48, 60, 29],⟨areaIndex (2,7,8),true,(113181/1000000)⟩⟩, .regular ⟨.polynomial 74,[22, 622, 41, 623, 39],⟨areaIndex (5,7,9),true,(234037/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[654, 51, 651, 52, 29],⟨areaIndex (0,2,8),true,(1209/4000)⟩⟩, .regular ⟨.polynomial 45,[655, 64, 652, 5, 30],⟨areaIndex (0,5,8),true,(117217/500000)⟩⟩,
   .regular ⟨.polynomial 75,[626, 59, 625, 61, 2, 653, 38],⟨areaIndex (5,8,9),true,(46803/200000)⟩⟩, .regular ⟨.polynomial 46,[18, 654, 10, 566, 17, 657, 44],⟨areaIndex (1,3,4),true,(121129/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(121129/500000)⟩, ⟨areaIndex (5,8,9),true,(46803/200000)⟩, ⟨areaIndex (0,5,8),true,(117217/500000)⟩,
   ⟨areaIndex (0,2,8),true,(1209/4000)⟩, ⟨areaIndex (5,7,9),true,(234037/1000000)⟩, ⟨areaIndex (2,7,8),true,(113181/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(37041/250000)⟩, ⟨areaIndex (0,2,7),true,(305827/1000000)⟩, ⟨areaIndex (3,5,8),true,(280341/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(328041/1000000)⟩, ⟨areaIndex (2,4,9),false,(242311/500000)⟩, ⟨areaIndex (2,3,4),true,(155583/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 58,[71, 658, 46, 655, 631, 42, 36],⟨areaIndex (0,8,9),true,(5367/25000)⟩⟩, .regular ⟨.polynomial 50,[1, 55, 29, 54, 649, 17, 579],⟨areaIndex (1,4,7),true,(107329/500000)⟩⟩,
   .regular ⟨.polynomial 72,[15, 57, 638, 45, 644, 69, 580],⟨areaIndex (4,8,9),true,(259539/1000000)⟩⟩, .regular ⟨.polynomial 76,[27, 631, 658, 30, 661, 29, 36],⟨areaIndex (0,5,7),true,(89937/200000)⟩⟩,
   .regular ⟨.polynomial 66,[15, 8, 635, 58, 646, 30, 39],⟨areaIndex (2,4,9),true,(20963/100000)⟩⟩, .regular ⟨.polynomial 20,[30, 633, 645, 7, 27, 642, 54],⟨areaIndex (4,5,8),true,(2251/8000)⟩⟩,
   .regular ⟨.polynomial 80,[668, 10, 654, 26, 47, 19, 622],⟨areaIndex (0,3,7),true,(26739/200000)⟩⟩, .regular ⟨.polynomial 81,[31, 8, 662, 20, 665, 16, 627],⟨areaIndex (3,4,8),true,(79051/500000)⟩⟩,
   .regular ⟨.polynomial 67,[31, 635, 21, 50, 22, 636, 628],⟨areaIndex (3,7,8),true,(34361/250000)⟩⟩, .regular ⟨.polynomial 77,[20, 637, 642, 14, 25, 0, 587],⟨areaIndex (4,7,8),true,(70111/500000)⟩⟩,
   .regular ⟨.polynomial 82,[26, 637, 64, 7, 650, 11, 44],⟨areaIndex (2,8,9),true,(36107/100000)⟩⟩, .regular ⟨.polynomial 83,[18, 33, 651],⟨areaIndex (0,2,4),true,(744941/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(744941/1000000)⟩, ⟨areaIndex (2,8,9),true,(36107/100000)⟩, ⟨areaIndex (4,7,8),true,(70111/500000)⟩,
   ⟨areaIndex (3,7,8),true,(34361/250000)⟩, ⟨areaIndex (3,4,8),true,(79051/500000)⟩, ⟨areaIndex (0,3,7),true,(26739/200000)⟩,
   ⟨areaIndex (4,5,8),true,(2251/8000)⟩, ⟨areaIndex (2,4,9),true,(20963/100000)⟩, ⟨areaIndex (0,5,7),true,(89937/200000)⟩,
   ⟨areaIndex (4,8,9),true,(259539/1000000)⟩, ⟨areaIndex (1,4,7),true,(107329/500000)⟩, ⟨areaIndex (0,8,9),true,(5367/25000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 84,[19, 8, 60],⟨areaIndex (0,2,5),true,(92731/250000)⟩⟩, .regular ⟨.polynomial 85,[6, 53, 49],⟨areaIndex (0,3,4),false,(475893/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[672, 669, 6],⟨areaIndex (0,3,4),true,(172051/500000)⟩⟩, .regular ⟨.polynomial 59,[55, 11, 41],⟨areaIndex (0,4,5),true,(367503/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[671, 58, 6],⟨areaIndex (0,4,7),true,(353423/1000000)⟩⟩, .regular ⟨.polynomial 73,[672, 16, 14],⟨areaIndex (0,4,9),true,(567219/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[20, 17, 19],⟨areaIndex (0,5,9),true,(683129/1000000)⟩⟩, .regular ⟨.polynomial 25,[34, 667, 25],⟨areaIndex (1,2,3),true,(237607/500000)⟩⟩,
   .regular ⟨.polynomial 26,[35, 18, 660],⟨areaIndex (1,2,4),true,(135427/250000)⟩⟩, .regular ⟨.polynomial 87,[74, 637, 657],⟨areaIndex (1,2,9),true,(89711/500000)⟩⟩,
   .regular ⟨.polynomial 88,[670, 60, 58],⟨areaIndex (1,3,4),false,(112239/250000)⟩⟩, .regular ⟨.polynomial 64,[29, 77, 50],⟨areaIndex (2,3,5),true,(803409/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(803409/1000000)⟩, ⟨areaIndex (1,3,4),false,(112239/250000)⟩, ⟨areaIndex (1,2,9),true,(89711/500000)⟩,
   ⟨areaIndex (1,2,4),true,(135427/250000)⟩, ⟨areaIndex (1,2,3),true,(237607/500000)⟩, ⟨areaIndex (0,5,9),true,(683129/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(567219/1000000)⟩, ⟨areaIndex (0,4,7),true,(353423/1000000)⟩, ⟨areaIndex (0,4,5),true,(367503/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(172051/500000)⟩, ⟨areaIndex (0,3,4),false,(475893/1000000)⟩, ⟨areaIndex (0,2,5),true,(92731/250000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 89,[602, 660, 37],⟨areaIndex (2,3,9),true,(4843/50000)⟩⟩, .regular ⟨.polynomial 27,[31, 30, 16],⟨areaIndex (2,3,8),true,(398789/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[666, 31, 16],⟨areaIndex (2,4,8),true,(346403/1000000)⟩⟩, .regular ⟨.polynomial 60,[664, 32, 655],⟨areaIndex (2,5,7),true,(299181/1000000)⟩⟩,
   .support 90 ⟨areaIndex (3,4,8), areaIndex (4,7,8), areaIndex (3,4,7), (1023/1000)⟩ [20, 58] ⟨areaIndex (3,4,7),true,(124691/1000000)⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (1,2,5),true,(237607/500000)⟩⟩,
   .regular ⟨.polynomial 33,[41],⟨areaIndex (2,4,5),false,(844417/1000000)⟩⟩, .regular ⟨.polynomial 33,[47],⟨areaIndex (2,3,4),false,(128259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[656, 672, 15, 39, 19, 1],⟨areaIndex (2,5,7),false,(372843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[657, 673, 16, 40, 656, 43],⟨areaIndex (2,7,9),false,(21219/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[654, 35, 33, 36, 19, 667, 665],⟨areaIndex (3,4,8),true,(159873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[654, 41, 683, 50, 602, 38, 693],⟨areaIndex (0,7,8),true,(122343/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(122343/1000000)⟩, ⟨areaIndex (3,4,8),true,(159873/1000000)⟩, ⟨areaIndex (2,7,9),false,(21219/62500)⟩,
   ⟨areaIndex (2,5,7),false,(372843/1000000)⟩, ⟨areaIndex (2,3,4),false,(128259/500000)⟩, ⟨areaIndex (2,4,5),false,(844417/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(237607/500000)⟩, ⟨areaIndex (3,4,7),true,(124691/1000000)⟩, ⟨areaIndex (2,5,7),true,(299181/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(346403/1000000)⟩, ⟨areaIndex (2,3,8),true,(398789/1000000)⟩, ⟨areaIndex (2,3,9),true,(4843/50000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[614, 44, 673, 10, 16, 6],⟨areaIndex (1,2,8),true,(64417/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[6, 63, 9, 677, 16, 7],⟨areaIndex (1,2,7),true,(244267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[7, 64, 10, 678, 33, 674],⟨areaIndex (2,7,9),true,(75353/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 65, 11, 679, 617, 672],⟨areaIndex (3,5,7),false,(452803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 66, 12, 680, 15, 671, 53],⟨areaIndex (3,7,9),true,(118519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[8, 669, 46, 678, 653, 7],⟨areaIndex (2,8,9),false,(540871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[0, 669, 3, 47, 58, 36, 51],⟨areaIndex (4,5,7),true,(370597/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(370597/1000000)⟩, ⟨areaIndex (2,8,9),false,(540871/1000000)⟩, ⟨areaIndex (3,7,9),true,(118519/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(452803/1000000)⟩, ⟨areaIndex (2,7,9),true,(75353/500000)⟩, ⟨areaIndex (1,2,7),true,(244267/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(64417/250000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(744941/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(92731/250000)⟩, ⟨areaIndex (0,2,7),true,(305827/1000000)⟩, ⟨areaIndex (0,3,4),true,(172051/500000)⟩,
   ⟨areaIndex (0,3,4),false,(475893/1000000)⟩, ⟨areaIndex (0,3,9),true,(31463/100000)⟩, ⟨areaIndex (0,4,5),true,(367503/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(353423/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(567219/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(89937/200000)⟩, ⟨areaIndex (0,5,8),true,(117217/500000)⟩, ⟨areaIndex (0,5,9),true,(683129/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(122343/1000000)⟩, ⟨areaIndex (1,2,3),true,(237607/500000)⟩, ⟨areaIndex (1,2,4),true,(135427/250000)⟩,
   ⟨areaIndex (1,2,7),true,(244267/1000000)⟩, ⟨areaIndex (1,2,8),true,(64417/250000)⟩, ⟨areaIndex (1,2,9),true,(89711/500000)⟩,
   ⟨areaIndex (1,3,4),false,(112239/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(128259/500000)⟩,
   ⟨areaIndex (2,3,5),true,(803409/1000000)⟩, ⟨areaIndex (2,3,8),true,(398789/1000000)⟩, ⟨areaIndex (2,3,9),true,(4843/50000)⟩,
   ⟨areaIndex (2,4,5),true,(371741/500000)⟩, ⟨areaIndex (2,4,5),false,(844417/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(346403/1000000)⟩, ⟨areaIndex (2,5,7),true,(299181/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(113181/1000000)⟩, ⟨areaIndex (2,7,9),true,(75353/500000)⟩,
   ⟨areaIndex (2,8,9),true,(36107/100000)⟩, ⟨areaIndex (3,4,7),true,(124691/1000000)⟩, ⟨areaIndex (3,4,8),true,(159873/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(452803/1000000)⟩, ⟨areaIndex (3,7,9),true,(118519/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(46501/250000)⟩, ⟨areaIndex (4,5,7),true,(370597/1000000)⟩, ⟨areaIndex (4,5,8),true,(2251/8000)⟩,
   ⟨areaIndex (4,8,9),true,(259539/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hsub : exported.all (state54.contains) = true := by decide +kernel
  intro e he
  exact hb55 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmpStage0
