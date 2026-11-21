module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmppStage0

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,5),false,(87253/100000)⟩, ⟨areaIndex (2,3,9),false,(114544217/250000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩, ⟨areaIndex (1,4,5),false,(87253/100000)⟩,
   ⟨areaIndex (1,2,5),false,(95837/125000)⟩, ⟨areaIndex (1,2,4),false,(95837/125000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(87253/100000)⟩, ⟨areaIndex (0,2,3),false,(87964404571/100000000000)⟩, ⟨areaIndex (0,1,4),false,(785577806489/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(12747/100000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(153758589/1000000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(12035595429/100000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (87253/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (95837/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (12747/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (153758589/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (12035595429/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 2 1 3 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 8 2 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 8 0 2 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 2 4 5 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,4,5,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[(0,5,7),(0,3,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,3,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,3,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,4,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,2,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 8 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 4 5 7 8 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 5 1 3 4 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 5 1 3 8 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 5 8 0 2 4 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 8 2 3 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,3,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,5,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,5,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (2,4,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,4,5,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,3,5) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,3,5,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,3,5,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,2,4,5)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,7,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,3,4,7)

def clause65 : Clause := [(relation65.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 37],⟨areaIndex (2,7,8),false,(6817/25000)⟩⟩, .regular ⟨.polynomial 1,[10, 42, 25],⟨areaIndex (0,2,7),false,(50053/100000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 26, 25],⟨areaIndex (4,5,7),false,(50053/100000)⟩⟩, .regular ⟨.polynomial 3,[53, 45, 52, 50, 14],⟨areaIndex (0,2,5),true,(5823/62500)⟩⟩,
   .regular ⟨.polynomial 4,[51, 27, 0, 28, 5],⟨areaIndex (0,2,7),true,(231843/1000000)⟩⟩, .regular ⟨.polynomial 5,[33, 28, 32, 29, 6],⟨areaIndex (2,3,7),true,(11473/100000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 27, 32, 31, 9],⟨areaIndex (2,4,9),true,(158489/1000000)⟩⟩, .regular ⟨.polynomial 7,[31, 28, 0, 30, 8],⟨areaIndex (2,7,9),true,(124649/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 2, 52, 35, 18],⟨areaIndex (3,5,7),true,(29031/125000)⟩⟩, .regular ⟨.polynomial 9,[51, 0, 48, 27, 6],⟨areaIndex (0,3,5),true,(94991/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 25, 31, 28, 13],⟨areaIndex (4,5,9),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 11,[44, 34, 43, 35, 8],⟨areaIndex (1,2,7),true,(51839/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(51839/500000)⟩, ⟨areaIndex (4,5,9),true,(133709/1000000)⟩, ⟨areaIndex (0,3,5),true,(94991/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(29031/125000)⟩, ⟨areaIndex (2,7,9),true,(124649/1000000)⟩, ⟨areaIndex (2,4,9),true,(158489/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(11473/100000)⟩, ⟨areaIndex (0,2,7),true,(231843/1000000)⟩, ⟨areaIndex (0,2,5),true,(5823/62500)⟩,
   ⟨areaIndex (4,5,7),false,(50053/100000)⟩, ⟨areaIndex (0,2,7),false,(50053/100000)⟩, ⟨areaIndex (2,7,8),false,(6817/25000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 24, 4, 25, 11],⟨areaIndex (5,7,9),true,(34417/250000)⟩⟩, .regular ⟨.polynomial 13,[35, 25, 32, 26, 12],⟨areaIndex (5,8,9),true,(126873/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 9, 31, 64, 49, 61, 24],⟨areaIndex (1,4,7),true,(12373/100000)⟩⟩, .regular ⟨.polynomial 15,[40, 59, 38, 61, 39, 5, 25],⟨areaIndex (4,5,7),true,(53667/200000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 53, 39, 56, 40, 54, 13],⟨areaIndex (0,2,8),true,(99033/500000)⟩⟩, .regular ⟨.polynomial 17,[65, 30, 11, 55, 61, 39, 15],⟨areaIndex (3,5,8),true,(202103/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 30, 7, 38, 11, 31, 18],⟨areaIndex (4,7,8),true,(6297/62500)⟩⟩, .regular ⟨.polynomial 19,[29, 14, 13],⟨areaIndex (0,3,7),false,(33317/62500)⟩⟩,
   .regular ⟨.polynomial 19,[30, 64, 14],⟨areaIndex (0,2,7),false,(97183/200000)⟩⟩, .regular ⟨.polynomial 20,[61, 58, 2],⟨areaIndex (0,4,7),true,(8961/31250)⟩⟩,
   .regular ⟨.polynomial 21,[10, 57, 16],⟨areaIndex (1,2,3),true,(19463/62500)⟩⟩, .regular ⟨.polynomial 22,[11, 8, 47],⟨areaIndex (1,2,4),true,(40051/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(40051/125000)⟩, ⟨areaIndex (1,2,3),true,(19463/62500)⟩, ⟨areaIndex (0,4,7),true,(8961/31250)⟩,
   ⟨areaIndex (0,2,7),false,(97183/200000)⟩, ⟨areaIndex (0,3,7),false,(33317/62500)⟩, ⟨areaIndex (4,7,8),true,(6297/62500)⟩,
   ⟨areaIndex (3,5,8),true,(202103/1000000)⟩, ⟨areaIndex (0,2,8),true,(99033/500000)⟩, ⟨areaIndex (4,5,7),true,(53667/200000)⟩,
   ⟨areaIndex (1,4,7),true,(12373/100000)⟩, ⟨areaIndex (5,8,9),true,(126873/1000000)⟩, ⟨areaIndex (5,7,9),true,(34417/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[18, 44, 38],⟨areaIndex (2,3,8),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 24,[26, 49, 9],⟨areaIndex (2,5,7),false,(102239/200000)⟩⟩,
   .support 25 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [65, 0] ⟨areaIndex (0,2,5),true,(139583/1000000)⟩, .support 26 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [66, 7] ⟨areaIndex (0,3,5),true,(8351/62500)⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(19463/62500)⟩⟩, .regular ⟨.polynomial 28,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 29,[55],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[41, 25, 75, 26, 73, 56, 49],⟨areaIndex (4,5,7),true,(283621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,4, true⟩,[42, 7, 75, 15, 79, 78],⟨areaIndex (0,4,8),true,(12559/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[43, 8, 76, 16, 42, 61],⟨areaIndex (2,4,8),false,(555117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[44, 9, 77, 17, 42, 36],⟨areaIndex (2,8,9),false,(70941/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[44, 59, 13, 30, 8, 36],⟨areaIndex (2,5,7),false,(477901/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(477901/1000000)⟩, ⟨areaIndex (2,8,9),false,(70941/125000)⟩, ⟨areaIndex (2,4,8),false,(555117/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(12559/125000)⟩, ⟨areaIndex (4,5,7),true,(283621/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(19463/62500)⟩, ⟨areaIndex (0,3,5),true,(8351/62500)⟩,
   ⟨areaIndex (0,2,5),true,(139583/1000000)⟩, ⟨areaIndex (2,5,7),false,(102239/200000)⟩, ⟨areaIndex (2,3,8),true,(30073/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[40, 22, 65, 67, 72, 54, 52],⟨areaIndex (3,4,8),true,(10091/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[38, 5, 60, 61, 84, 10],⟨areaIndex (0,2,7),true,(23679/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[39, 6, 61, 62, 48, 84, 10],⟨areaIndex (0,3,7),false,(90377/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[40, 7, 62, 63, 48, 81],⟨areaIndex (0,4,7),false,(245309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[41, 8, 63, 64, 16, 11],⟨areaIndex (1,2,7),true,(27129/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[5, 54, 61, 63, 12, 73],⟨areaIndex (1,5,8),true,(114893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 55, 62, 64, 63, 29],⟨areaIndex (5,8,9),true,(161843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 55, 35, 63, 71, 6, 59],⟨areaIndex (3,4,7),true,(20077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[9, 56, 36, 64, 65, 1],⟨areaIndex (5,7,9),true,(149271/1000000)⟩⟩, .regular ⟨.polynomial 30,[26, 58],⟨areaIndex (2,4,5),true,(350301/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 89, 83],⟨areaIndex (3,7,8),false,(53177/200000)⟩⟩, .regular ⟨.polynomial 32,[14, 84, 28],⟨areaIndex (0,4,7),true,(18389/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(18389/62500)⟩, ⟨areaIndex (3,7,8),false,(53177/200000)⟩, ⟨areaIndex (2,4,5),true,(350301/500000)⟩,
   ⟨areaIndex (5,7,9),true,(149271/1000000)⟩, ⟨areaIndex (3,4,7),true,(20077/200000)⟩, ⟨areaIndex (5,8,9),true,(161843/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(114893/1000000)⟩, ⟨areaIndex (1,2,7),true,(27129/200000)⟩, ⟨areaIndex (0,4,7),false,(245309/500000)⟩,
   ⟨areaIndex (0,3,7),false,(90377/200000)⟩, ⟨areaIndex (0,2,7),true,(23679/100000)⟩, ⟨areaIndex (3,4,8),true,(10091/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[7, 83, 42],⟨areaIndex (1,2,3),true,(2747/8000)⟩⟩, .regular ⟨.polynomial 34,[8, 34, 73],⟨areaIndex (1,2,4),true,(2819/8000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 80, 63],⟨areaIndex (1,5,7),true,(300893/1000000)⟩⟩, .regular ⟨.polynomial 36,[1, 74, 22, 75, 52],⟨areaIndex (1,2,7),true,(145867/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[80, 73, 78, 6, 22],⟨areaIndex (2,4,9),true,(169371/1000000)⟩⟩, .regular ⟨.polynomial 7,[77, 74, 0, 76, 54],⟨areaIndex (2,7,9),true,(128129/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[102, 70, 100, 80, 23],⟨areaIndex (0,3,9),true,(99/400)⟩⟩, .regular ⟨.polynomial 38,[6, 71, 91, 81, 24],⟨areaIndex (1,3,9),true,(151089/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[83, 72, 82, 74, 25],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 40,[32, 73, 83, 20, 26],⟨areaIndex (3,8,9),true,(122067/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 74, 5, 76, 27],⟨areaIndex (4,5,9),true,(264403/1000000)⟩⟩, .regular ⟨.polynomial 42,[30, 72, 8, 81, 23],⟨areaIndex (1,5,8),true,(59577/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(59577/500000)⟩, ⟨areaIndex (4,5,9),true,(264403/1000000)⟩, ⟨areaIndex (3,8,9),true,(122067/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (1,3,9),true,(151089/1000000)⟩, ⟨areaIndex (0,3,9),true,(99/400)⟩,
   ⟨areaIndex (2,7,9),true,(128129/1000000)⟩, ⟨areaIndex (2,4,9),true,(169371/1000000)⟩, ⟨areaIndex (1,2,7),true,(145867/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(300893/1000000)⟩, ⟨areaIndex (1,2,4),true,(2819/8000)⟩, ⟨areaIndex (1,2,3),true,(2747/8000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 43,[82, 15, 81, 73, 24],⟨areaIndex (5,8,9),true,(164101/1000000)⟩⟩, .regular ⟨.polynomial 44,[104, 74, 98, 43, 14],⟨areaIndex (0,5,8),true,(103219/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[90, 0, 80, 45, 16, 105, 32],⟨areaIndex (0,4,8),true,(26663/250000)⟩⟩, .regular ⟨.polynomial 16,[17, 100, 86, 0, 87, 1, 60],⟨areaIndex (0,2,8),true,(208801/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[77, 11, 76, 18, 3, 88, 30],⟨areaIndex (5,7,9),true,(4331/25000)⟩⟩, .regular ⟨.polynomial 47,[101, 88, 21, 36, 100, 19, 35],⟨areaIndex (1,4,7),true,(96/625)⟩⟩,
   .regular ⟨.polynomial 48,[100, 87, 8, 37, 10, 88, 36],⟨areaIndex (1,8,9),true,(64281/500000)⟩⟩, .regular ⟨.polynomial 49,[114, 80, 91, 5, 19, 89, 46],⟨areaIndex (4,5,8),true,(52223/250000)⟩⟩,
   .regular ⟨.polynomial 50,[95, 80, 11, 88, 94, 81, 68],⟨areaIndex (3,7,8),true,(104837/1000000)⟩⟩, .regular ⟨.polynomial 18,[23, 81, 10, 89, 16, 82, 69],⟨areaIndex (4,7,8),true,(11589/100000)⟩⟩,
   .regular ⟨.polynomial 51,[113, 107, 1],⟨areaIndex (0,3,7),true,(290837/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 108, 1],⟨areaIndex (0,4,7),true,(157771/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(157771/500000)⟩, ⟨areaIndex (0,3,7),true,(290837/1000000)⟩, ⟨areaIndex (4,7,8),true,(11589/100000)⟩,
   ⟨areaIndex (3,7,8),true,(104837/1000000)⟩, ⟨areaIndex (4,5,8),true,(52223/250000)⟩, ⟨areaIndex (1,8,9),true,(64281/500000)⟩,
   ⟨areaIndex (1,4,7),true,(96/625)⟩, ⟨areaIndex (5,7,9),true,(4331/25000)⟩, ⟨areaIndex (0,2,8),true,(208801/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(26663/250000)⟩, ⟨areaIndex (0,5,8),true,(103219/1000000)⟩, ⟨areaIndex (5,8,9),true,(164101/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 52,[10, 109, 85],⟨areaIndex (0,5,7),true,(289219/1000000)⟩⟩, .regular ⟨.polynomial 21,[21, 108, 67],⟨areaIndex (1,2,3),true,(353597/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[22, 8, 98],⟨areaIndex (1,2,4),true,(392467/1000000)⟩⟩, .regular ⟨.polynomial 53,[15, 105, 88],⟨areaIndex (1,5,7),true,(152577/500000)⟩⟩,
   .regular ⟨.polynomial 23,[70, 96, 7],⟨areaIndex (2,3,8),true,(312567/1000000)⟩⟩, .regular ⟨.polynomial 54,[101, 97, 7],⟨areaIndex (2,4,8),true,(30189/100000)⟩⟩,
   .support 25 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [5, 42] ⟨areaIndex (0,2,5),true,(38527/250000)⟩, .support 26 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [6, 40] ⟨areaIndex (0,3,5),true,(161463/1000000)⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (1,2,5),true,(353597/1000000)⟩⟩, .regular ⟨.polynomial 29,[35],⟨areaIndex (2,3,4),false,(149699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[92, 76, 11, 44, 124, 36, 100],⟨areaIndex (4,5,7),true,(293891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[93, 6, 126, 19, 92, 111],⟨areaIndex (2,4,8),false,(542913/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(542913/1000000)⟩, ⟨areaIndex (4,5,7),true,(293891/1000000)⟩, ⟨areaIndex (2,3,4),false,(149699/500000)⟩,
   ⟨areaIndex (1,2,5),true,(353597/1000000)⟩, ⟨areaIndex (0,3,5),true,(161463/1000000)⟩, ⟨areaIndex (0,2,5),true,(38527/250000)⟩,
   ⟨areaIndex (2,4,8),true,(30189/100000)⟩, ⟨areaIndex (2,3,8),true,(312567/1000000)⟩, ⟨areaIndex (1,5,7),true,(152577/500000)⟩,
   ⟨areaIndex (1,2,4),true,(392467/1000000)⟩, ⟨areaIndex (1,2,3),true,(353597/1000000)⟩, ⟨areaIndex (0,5,7),true,(289219/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[94, 7, 127, 20, 92, 86],⟨areaIndex (2,8,9),false,(11293/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[94, 109, 13, 47, 94],⟨areaIndex (0,2,7),false,(115997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,5, false⟩,[95, 110, 14, 48, 135, 92, 91],⟨areaIndex (1,5,7),false,(45709/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[96, 111, 15, 49, 8, 88],⟨areaIndex (2,5,7),false,(447563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[97, 10, 25, 24, 33, 114, 104],⟨areaIndex (3,8,9),true,(18307/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[50, 20, 126, 132, 3, 83],⟨areaIndex (2,7,8),false,(49879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[94, 29, 23, 30, 126, 108, 106],⟨areaIndex (3,4,8),true,(103231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[92, 8, 114, 115, 138, 12],⟨areaIndex (0,2,7),true,(238339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[93, 9, 115, 116, 102, 138, 12],⟨areaIndex (0,3,7),false,(448917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[94, 10, 116, 117, 18, 12],⟨areaIndex (1,2,7),true,(163183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[6, 107, 114, 116, 13, 18],⟨areaIndex (1,5,8),true,(136883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[7, 108, 115, 117, 116, 30],⟨areaIndex (5,8,9),true,(36041/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(36041/200000)⟩, ⟨areaIndex (1,5,8),true,(136883/1000000)⟩, ⟨areaIndex (1,2,7),true,(163183/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(448917/1000000)⟩, ⟨areaIndex (0,2,7),true,(238339/1000000)⟩, ⟨areaIndex (3,4,8),true,(103231/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(49879/200000)⟩, ⟨areaIndex (3,8,9),true,(18307/125000)⟩, ⟨areaIndex (2,5,7),false,(447563/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(45709/62500)⟩, ⟨areaIndex (0,2,7),false,(115997/250000)⟩, ⟨areaIndex (2,8,9),false,(11293/20000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[11, 108, 42, 116, 124, 5, 112],⟨areaIndex (3,4,7),true,(50499/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[12, 109, 43, 117, 51, 29, 38],⟨areaIndex (4,5,7),true,(299021/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[29, 111],⟨areaIndex (2,3,5),true,(704687/1000000)⟩⟩, .regular ⟨.polynomial 30,[29, 112],⟨areaIndex (2,4,5),true,(35787/50000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 135, 94],⟨areaIndex (1,2,3),true,(370913/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 35, 125],⟨areaIndex (1,2,4),true,(409783/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 132, 115],⟨areaIndex (1,5,7),true,(322883/1000000)⟩⟩, .regular ⟨.polynomial 36,[1, 126, 22, 127, 104],⟨areaIndex (1,2,7),true,(2109/12500)⟩⟩,
   .regular ⟨.polynomial 5,[132, 127, 5, 128, 105],⟨areaIndex (2,3,7),true,(115869/1000000)⟩⟩, .regular ⟨.polynomial 6,[133, 126, 131, 5, 75],⟨areaIndex (2,4,9),true,(170923/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[130, 127, 0, 129, 107],⟨areaIndex (2,7,9),true,(1029/8000)⟩⟩, .regular ⟨.polynomial 37,[155, 123, 153, 133, 25],⟨areaIndex (0,3,9),true,(252957/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(252957/1000000)⟩, ⟨areaIndex (2,7,9),true,(1029/8000)⟩, ⟨areaIndex (2,4,9),true,(170923/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(115869/1000000)⟩, ⟨areaIndex (1,2,7),true,(2109/12500)⟩, ⟨areaIndex (1,5,7),true,(322883/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(409783/1000000)⟩, ⟨areaIndex (1,2,3),true,(370913/1000000)⟩, ⟨areaIndex (2,4,5),true,(35787/50000)⟩,
   ⟨areaIndex (2,3,5),true,(704687/1000000)⟩, ⟨areaIndex (4,5,7),true,(299021/1000000)⟩, ⟨areaIndex (3,4,7),true,(50499/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[7, 124, 144, 134, 26],⟨areaIndex (1,3,9),true,(6519/40000)⟩⟩, .regular ⟨.polynomial 39,[10, 125, 135, 127, 27],⟨areaIndex (3,5,9),true,(12389/50000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 126, 4, 128, 28],⟨areaIndex (4,5,9),true,(137709/500000)⟩⟩, .regular ⟨.polynomial 56,[160, 134, 38, 30, 24],⟨areaIndex (0,2,5),true,(10957/62500)⟩⟩,
   .regular ⟨.polynomial 42,[31, 125, 9, 134, 24],⟨areaIndex (1,5,8),true,(140567/1000000)⟩⟩, .regular ⟨.polynomial 57,[49, 126, 150, 135, 23],⟨areaIndex (0,5,8),true,(56271/500000)⟩⟩,
   .regular ⟨.polynomial 45,[142, 0, 132, 50, 14, 157, 84],⟨areaIndex (0,4,8),true,(22123/200000)⟩⟩, .regular ⟨.polynomial 16,[15, 152, 138, 0, 139, 1, 112],⟨areaIndex (0,2,8),true,(43111/200000)⟩⟩,
   .regular ⟨.polynomial 46,[129, 10, 128, 16, 20, 140, 32],⟨areaIndex (5,7,9),true,(5711/31250)⟩⟩, .regular ⟨.polynomial 47,[153, 140, 20, 36, 152, 17, 87],⟨areaIndex (1,4,7),true,(8003/50000)⟩⟩,
   .regular ⟨.polynomial 48,[152, 139, 29, 37, 9, 140, 88],⟨areaIndex (1,8,9),true,(144967/1000000)⟩⟩, .regular ⟨.polynomial 49,[166, 132, 143, 5, 47, 141, 33],⟨areaIndex (4,5,8),true,(112453/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(112453/500000)⟩, ⟨areaIndex (1,8,9),true,(144967/1000000)⟩, ⟨areaIndex (1,4,7),true,(8003/50000)⟩,
   ⟨areaIndex (5,7,9),true,(5711/31250)⟩, ⟨areaIndex (0,2,8),true,(43111/200000)⟩, ⟨areaIndex (0,4,8),true,(22123/200000)⟩,
   ⟨areaIndex (0,5,8),true,(56271/500000)⟩, ⟨areaIndex (1,5,8),true,(140567/1000000)⟩, ⟨areaIndex (0,2,5),true,(10957/62500)⟩,
   ⟨areaIndex (4,5,9),true,(137709/500000)⟩, ⟨areaIndex (3,5,9),true,(12389/50000)⟩, ⟨areaIndex (1,3,9),true,(6519/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 50,[21, 132, 10, 140, 146, 133, 120],⟨areaIndex (3,7,8),true,(106807/1000000)⟩⟩, .regular ⟨.polynomial 18,[21, 133, 10, 141, 15, 134, 121],⟨areaIndex (4,7,8),true,(118721/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[165, 159, 1],⟨areaIndex (0,3,7),true,(292807/1000000)⟩⟩, .regular ⟨.polynomial 58,[83, 50, 25],⟨areaIndex (0,4,5),true,(48811/500000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 161, 2],⟨areaIndex (0,4,7),true,(10073/31250)⟩⟩, .regular ⟨.polynomial 52,[11, 162, 138],⟨areaIndex (0,5,7),true,(149271/500000)⟩⟩,
   .regular ⟨.polynomial 21,[22, 161, 21],⟨areaIndex (1,2,3),true,(377589/1000000)⟩⟩, .regular ⟨.polynomial 22,[23, 9, 151],⟨areaIndex (1,2,4),true,(21089/50000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 158, 141],⟨areaIndex (1,5,7),true,(326567/1000000)⟩⟩, .regular ⟨.polynomial 23,[24, 149, 8],⟨areaIndex (2,3,8),true,(78919/250000)⟩⟩,
   .regular ⟨.polynomial 54,[154, 150, 8],⟨areaIndex (2,4,8),true,(304721/1000000)⟩⟩, .support 26 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [5, 38] ⟨areaIndex (0,3,5),true,(83767/500000)⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(83767/500000)⟩, ⟨areaIndex (2,4,8),true,(304721/1000000)⟩, ⟨areaIndex (2,3,8),true,(78919/250000)⟩,
   ⟨areaIndex (1,5,7),true,(326567/1000000)⟩, ⟨areaIndex (1,2,4),true,(21089/50000)⟩, ⟨areaIndex (1,2,3),true,(377589/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(149271/500000)⟩, ⟨areaIndex (0,4,7),true,(10073/31250)⟩, ⟨areaIndex (0,4,5),true,(48811/500000)⟩,
   ⟨areaIndex (0,3,7),true,(292807/1000000)⟩, ⟨areaIndex (4,7,8),true,(118721/1000000)⟩, ⟨areaIndex (3,7,8),true,(106807/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(377589/1000000)⟩⟩, .regular ⟨.polynomial 29,[33],⟨areaIndex (2,3,4),false,(14213/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[144, 29, 11, 42, 10, 34, 152],⟨areaIndex (4,5,7),true,(3009/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[145, 5, 178, 19, 144, 163],⟨areaIndex (2,4,8),false,(107047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[146, 6, 179, 20, 144, 138],⟨areaIndex (2,8,9),false,(14071/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[146, 161, 12, 45, 146],⟨areaIndex (0,2,7),false,(228597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,5, false⟩,[147, 162, 13, 46, 187, 144, 143],⟨areaIndex (1,5,7),false,(18263/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[148, 163, 14, 47, 27, 140],⟨areaIndex (2,5,7),false,(438509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[149, 9, 25, 24, 32, 166, 156],⟨areaIndex (3,8,9),true,(148863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[48, 20, 178, 184, 3, 36],⟨areaIndex (2,7,8),false,(243761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[146, 46, 23, 29, 178, 160, 158],⟨areaIndex (3,4,8),true,(20847/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[144, 8, 166, 167, 190, 31],⟨areaIndex (0,2,7),true,(240599/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(240599/1000000)⟩, ⟨areaIndex (3,4,8),true,(20847/200000)⟩, ⟨areaIndex (2,7,8),false,(243761/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(148863/1000000)⟩, ⟨areaIndex (2,5,7),false,(438509/1000000)⟩, ⟨areaIndex (1,5,7),false,(18263/25000)⟩,
   ⟨areaIndex (0,2,7),false,(228597/500000)⟩, ⟨areaIndex (2,8,9),false,(14071/25000)⟩, ⟨areaIndex (2,4,8),false,(107047/200000)⟩,
   ⟨areaIndex (4,5,7),true,(3009/10000)⟩, ⟨areaIndex (2,3,4),false,(14213/50000)⟩, ⟨areaIndex (1,2,5),true,(377589/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[145, 9, 167, 168, 154, 190, 12],⟨areaIndex (0,3,7),false,(44827/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[146, 10, 168, 169, 154, 21],⟨areaIndex (0,4,7),false,(3921/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[147, 11, 169, 170, 18, 13],⟨areaIndex (1,2,7),true,(87557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 160, 167, 169, 14, 18],⟨areaIndex (1,5,8),true,(149339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 161, 168, 170, 169, 31],⟨areaIndex (5,8,9),true,(185943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[12, 161, 42, 169, 177, 6, 165],⟨areaIndex (3,4,7),true,(101263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[13, 162, 43, 170, 50, 30, 39],⟨areaIndex (4,5,7),true,(157177/500000)⟩⟩, .regular ⟨.polynomial 55,[30, 164],⟨areaIndex (2,3,5),true,(706657/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[30, 165],⟨areaIndex (2,4,5),true,(718571/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 188, 48],⟨areaIndex (1,2,3),true,(383983/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 36, 178],⟨areaIndex (1,2,4),true,(214087/500000)⟩⟩, .regular ⟨.polynomial 35,[7, 185, 168],⟨areaIndex (1,5,7),true,(335339/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(335339/1000000)⟩, ⟨areaIndex (1,2,4),true,(214087/500000)⟩, ⟨areaIndex (1,2,3),true,(383983/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(718571/1000000)⟩, ⟨areaIndex (2,3,5),true,(706657/1000000)⟩, ⟨areaIndex (4,5,7),true,(157177/500000)⟩,
   ⟨areaIndex (3,4,7),true,(101263/1000000)⟩, ⟨areaIndex (5,8,9),true,(185943/1000000)⟩, ⟨areaIndex (1,5,8),true,(149339/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(87557/500000)⟩, ⟨areaIndex (0,4,7),false,(3921/8000)⟩, ⟨areaIndex (0,3,7),false,(44827/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[1, 179, 23, 180, 157],⟨areaIndex (1,2,7),true,(88579/500000)⟩⟩, .regular ⟨.polynomial 5,[185, 180, 5, 181, 158],⟨areaIndex (2,3,7),true,(116079/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[186, 179, 184, 5, 128],⟨areaIndex (2,4,9),true,(85607/500000)⟩⟩, .regular ⟨.polynomial 7,[183, 180, 0, 182, 160],⟨areaIndex (2,7,9),true,(64359/500000)⟩⟩,
   .regular ⟨.polynomial 37,[208, 176, 206, 186, 26],⟨areaIndex (0,3,9),true,(66607/250000)⟩⟩, .regular ⟨.polynomial 38,[7, 177, 197, 187, 27],⟨areaIndex (1,3,9),true,(17593/100000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 178, 188, 180, 28],⟨areaIndex (3,5,9),true,(261619/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 179, 4, 181, 29],⟨areaIndex (4,5,9),true,(145553/500000)⟩⟩,
   .regular ⟨.polynomial 56,[213, 187, 38, 31, 25],⟨areaIndex (0,2,5),true,(47457/250000)⟩⟩, .regular ⟨.polynomial 42,[32, 178, 9, 187, 25],⟨areaIndex (1,5,8),true,(151199/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[50, 179, 203, 188, 24],⟨areaIndex (0,5,8),true,(2943/25000)⟩⟩, .regular ⟨.polynomial 45,[195, 0, 185, 51, 14, 210, 137],⟨areaIndex (0,4,8),true,(4493/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(4493/40000)⟩, ⟨areaIndex (0,5,8),true,(2943/25000)⟩, ⟨areaIndex (1,5,8),true,(151199/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(47457/250000)⟩, ⟨areaIndex (4,5,9),true,(145553/500000)⟩, ⟨areaIndex (3,5,9),true,(261619/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(17593/100000)⟩, ⟨areaIndex (0,3,9),true,(66607/250000)⟩, ⟨areaIndex (2,7,9),true,(64359/500000)⟩,
   ⟨areaIndex (2,4,9),true,(85607/500000)⟩, ⟨areaIndex (2,3,7),true,(116079/1000000)⟩, ⟨areaIndex (1,2,7),true,(88579/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 16,[15, 205, 191, 0, 192, 1, 165],⟨areaIndex (0,2,8),true,(54499/250000)⟩⟩, .regular ⟨.polynomial 46,[182, 10, 181, 16, 20, 193, 33],⟨areaIndex (5,7,9),true,(186913/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[206, 193, 20, 37, 205, 17, 140],⟨areaIndex (1,4,7),true,(40783/250000)⟩⟩, .regular ⟨.polynomial 48,[205, 192, 30, 38, 9, 193, 141],⟨areaIndex (1,8,9),true,(151171/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[220, 185, 14, 5, 49, 194, 34],⟨areaIndex (3,5,8),true,(230619/1000000)⟩⟩, .regular ⟨.polynomial 49,[220, 186, 197, 6, 48, 195, 35],⟨areaIndex (4,5,8),true,(230683/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[22, 186, 11, 194, 200, 187, 174],⟨areaIndex (3,7,8),true,(54211/500000)⟩⟩, .regular ⟨.polynomial 18,[22, 187, 11, 195, 16, 188, 175],⟨areaIndex (4,7,8),true,(60321/500000)⟩⟩,
   .regular ⟨.polynomial 51,[219, 213, 1],⟨areaIndex (0,3,7),true,(147211/500000)⟩⟩, .regular ⟨.polynomial 58,[31, 51, 26],⟨areaIndex (0,4,5),true,(122771/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 215, 2],⟨areaIndex (0,4,7),true,(325967/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 216, 192],⟨areaIndex (0,5,7),true,(7593/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(7593/25000)⟩, ⟨areaIndex (0,4,7),true,(325967/1000000)⟩, ⟨areaIndex (0,4,5),true,(122771/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(147211/500000)⟩, ⟨areaIndex (4,7,8),true,(60321/500000)⟩, ⟨areaIndex (3,7,8),true,(54211/500000)⟩,
   ⟨areaIndex (4,5,8),true,(230683/1000000)⟩, ⟨areaIndex (3,5,8),true,(230619/1000000)⟩, ⟨areaIndex (1,8,9),true,(151171/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(40783/250000)⟩, ⟨areaIndex (5,7,9),true,(186913/1000000)⟩, ⟨areaIndex (0,2,8),true,(54499/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 21,[23, 215, 22],⟨areaIndex (1,2,3),true,(386237/1000000)⟩⟩, .regular ⟨.polynomial 22,[24, 10, 205],⟨areaIndex (1,2,4),true,(43329/100000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 212, 195],⟨areaIndex (1,5,7),true,(337199/1000000)⟩⟩, .regular ⟨.polynomial 23,[25, 203, 8],⟨areaIndex (2,3,8),true,(317501/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[208, 204, 8],⟨areaIndex (2,4,8),true,(153321/500000)⟩⟩, .support 26 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [5, 40] ⟨areaIndex (0,3,5),true,(21329/125000)⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(386237/1000000)⟩⟩, .regular ⟨.polynomial 29,[34],⟨areaIndex (2,3,4),false,(281429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[198, 4, 231, 19, 197, 216],⟨areaIndex (2,4,8),false,(26623/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[199, 5, 232, 20, 197, 191],⟨areaIndex (2,8,9),false,(112437/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[199, 214, 11, 46, 199],⟨areaIndex (0,2,7),false,(453563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,5, false⟩,[200, 215, 12, 47, 240, 197, 196],⟨areaIndex (1,5,7),false,(4563/6250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(4563/6250)⟩, ⟨areaIndex (0,2,7),false,(453563/1000000)⟩, ⟨areaIndex (2,8,9),false,(112437/200000)⟩,
   ⟨areaIndex (2,4,8),false,(26623/50000)⟩, ⟨areaIndex (2,3,4),false,(281429/1000000)⟩, ⟨areaIndex (1,2,5),true,(386237/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(21329/125000)⟩, ⟨areaIndex (2,4,8),true,(153321/500000)⟩, ⟨areaIndex (2,3,8),true,(317501/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(337199/1000000)⟩, ⟨areaIndex (1,2,4),true,(43329/100000)⟩, ⟨areaIndex (1,2,3),true,(386237/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[201, 216, 13, 48, 27, 193],⟨areaIndex (2,5,7),false,(43333/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[202, 8, 25, 24, 32, 219, 209],⟨areaIndex (3,8,9),true,(153949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[198, 45, 22, 28, 230, 212, 210],⟨areaIndex (3,4,8),true,(104593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[196, 44, 218, 219, 242, 30],⟨areaIndex (0,2,7),true,(121073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[197, 45, 219, 220, 206, 242, 10],⟨areaIndex (0,3,7),false,(447939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[198, 46, 220, 221, 206, 19],⟨areaIndex (0,4,7),false,(97489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[199, 47, 221, 222, 16, 11],⟨areaIndex (1,2,7),true,(44929/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[6, 212, 219, 221, 12, 16],⟨areaIndex (1,5,8),true,(155261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[7, 213, 220, 222, 224, 197],⟨areaIndex (4,7,8),false,(265727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 214, 221, 223, 222, 31],⟨areaIndex (5,8,9),true,(94529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[12, 214, 42, 222, 230, 7, 218],⟨areaIndex (3,4,7),true,(25339/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[13, 215, 43, 223, 51, 30, 40],⟨areaIndex (3,5,7),true,(4914/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(4914/15625)⟩, ⟨areaIndex (3,4,7),true,(25339/250000)⟩, ⟨areaIndex (5,8,9),true,(94529/500000)⟩,
   ⟨areaIndex (4,7,8),false,(265727/1000000)⟩, ⟨areaIndex (1,5,8),true,(155261/1000000)⟩, ⟨areaIndex (1,2,7),true,(44929/250000)⟩,
   ⟨areaIndex (0,4,7),false,(97489/200000)⟩, ⟨areaIndex (0,3,7),false,(447939/1000000)⟩, ⟨areaIndex (0,2,7),true,(121073/500000)⟩,
   ⟨areaIndex (3,4,8),true,(104593/1000000)⟩, ⟨areaIndex (3,8,9),true,(153949/1000000)⟩, ⟨areaIndex (2,5,7),false,(43333/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[14, 216, 44, 224, 51, 30, 40],⟨areaIndex (4,5,7),true,(321387/1000000)⟩⟩, .regular ⟨.polynomial 30,[29, 218],⟨areaIndex (2,4,5),true,(180123/250000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 241, 48],⟨areaIndex (1,2,3),true,(77759/200000)⟩⟩, .regular ⟨.polynomial 34,[8, 36, 231],⟨areaIndex (1,2,4),true,(54481/125000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 238, 221],⟨areaIndex (1,5,7),true,(341261/1000000)⟩⟩, .regular ⟨.polynomial 59,[51, 232, 5],⟨areaIndex (2,3,5),true,(28383/40000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 233, 23, 234, 211],⟨areaIndex (1,2,7),true,(90267/500000)⟩⟩, .regular ⟨.polynomial 5,[239, 234, 1, 235, 212],⟨areaIndex (2,3,7),true,(11639/100000)⟩⟩,
   .regular ⟨.polynomial 6,[240, 233, 238, 6, 182],⟨areaIndex (2,4,9),true,(171411/1000000)⟩⟩, .regular ⟨.polynomial 7,[237, 234, 0, 236, 214],⟨areaIndex (2,7,9),true,(128781/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[262, 230, 260, 240, 26],⟨areaIndex (0,3,9),true,(269109/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 231, 251, 241, 27],⟨areaIndex (1,3,9),true,(17929/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(17929/100000)⟩, ⟨areaIndex (0,3,9),true,(269109/1000000)⟩, ⟨areaIndex (2,7,9),true,(128781/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(171411/1000000)⟩, ⟨areaIndex (2,3,7),true,(11639/100000)⟩, ⟨areaIndex (1,2,7),true,(90267/500000)⟩,
   ⟨areaIndex (2,3,5),true,(28383/40000)⟩, ⟨areaIndex (1,5,7),true,(341261/1000000)⟩, ⟨areaIndex (1,2,4),true,(54481/125000)⟩,
   ⟨areaIndex (1,2,3),true,(77759/200000)⟩, ⟨areaIndex (2,4,5),true,(180123/250000)⟩, ⟨areaIndex (4,5,7),true,(321387/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[6, 232, 242, 234, 28],⟨areaIndex (3,5,9),true,(4144/15625)⟩⟩, .regular ⟨.polynomial 41,[11, 233, 4, 235, 29],⟨areaIndex (4,5,9),true,(58947/200000)⟩⟩,
   .regular ⟨.polynomial 56,[267, 241, 38, 31, 26],⟨areaIndex (0,2,5),true,(98109/500000)⟩⟩, .regular ⟨.polynomial 42,[32, 232, 10, 241, 26],⟨areaIndex (1,5,8),true,(156133/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[52, 233, 257, 46, 19],⟨areaIndex (0,5,8),true,(120047/1000000)⟩⟩, .regular ⟨.polynomial 45,[249, 0, 239, 52, 15, 264, 191],⟨areaIndex (0,4,8),true,(1131/10000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 259, 245, 0, 246, 1, 219],⟨areaIndex (0,2,8),true,(219217/1000000)⟩⟩, .regular ⟨.polynomial 46,[236, 10, 235, 17, 21, 247, 34],⟨areaIndex (5,7,9),true,(188801/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[260, 247, 21, 37, 259, 18, 194],⟨areaIndex (1,4,7),true,(82167/500000)⟩⟩, .regular ⟨.polynomial 48,[259, 246, 31, 38, 9, 247, 195],⟨areaIndex (1,8,9),true,(155101/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[274, 239, 14, 5, 49, 248, 35],⟨areaIndex (3,5,8),true,(116737/500000)⟩⟩, .regular ⟨.polynomial 49,[274, 240, 251, 6, 48, 249, 36],⟨areaIndex (4,5,8),true,(29219/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(29219/125000)⟩, ⟨areaIndex (3,5,8),true,(116737/500000)⟩, ⟨areaIndex (1,8,9),true,(155101/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(82167/500000)⟩, ⟨areaIndex (5,7,9),true,(188801/1000000)⟩, ⟨areaIndex (0,2,8),true,(219217/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(1131/10000)⟩, ⟨areaIndex (0,5,8),true,(120047/1000000)⟩, ⟨areaIndex (1,5,8),true,(156133/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(98109/500000)⟩, ⟨areaIndex (4,5,9),true,(58947/200000)⟩, ⟨areaIndex (3,5,9),true,(4144/15625)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 50,[18, 240, 11, 248, 254, 241, 228],⟨areaIndex (3,7,8),true,(3409/31250)⟩⟩, .regular ⟨.polynomial 18,[23, 241, 11, 249, 16, 242, 229],⟨areaIndex (4,7,8),true,(121229/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[273, 267, 1],⟨areaIndex (0,3,7),true,(18443/62500)⟩⟩, .regular ⟨.polynomial 58,[33, 51, 26],⟨areaIndex (0,4,5),true,(68831/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 269, 2],⟨areaIndex (0,4,7),true,(327329/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 270, 246],⟨areaIndex (0,5,7),true,(306047/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[23, 269, 22],⟨areaIndex (1,2,3),true,(97481/250000)⟩⟩, .regular ⟨.polynomial 22,[24, 10, 259],⟨areaIndex (1,2,4),true,(109467/250000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 266, 249],⟨areaIndex (1,5,7),true,(342133/1000000)⟩⟩, .regular ⟨.polynomial 61,[25, 260, 33],⟨areaIndex (2,3,5),true,(354943/500000)⟩⟩,
   .regular ⟨.polynomial 23,[26, 258, 9],⟨areaIndex (2,3,8),true,(159239/500000)⟩⟩, .regular ⟨.polynomial 54,[263, 259, 9],⟨areaIndex (2,4,8),true,(307229/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(307229/1000000)⟩, ⟨areaIndex (2,3,8),true,(159239/500000)⟩, ⟨areaIndex (2,3,5),true,(354943/500000)⟩,
   ⟨areaIndex (1,5,7),true,(342133/1000000)⟩, ⟨areaIndex (1,2,4),true,(109467/250000)⟩, ⟨areaIndex (1,2,3),true,(97481/250000)⟩,
   ⟨areaIndex (0,5,7),true,(306047/1000000)⟩, ⟨areaIndex (0,4,7),true,(327329/1000000)⟩, ⟨areaIndex (0,4,5),true,(68831/500000)⟩,
   ⟨areaIndex (0,3,7),true,(18443/62500)⟩, ⟨areaIndex (4,7,8),true,(121229/1000000)⟩, ⟨areaIndex (3,7,8),true,(3409/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.support 26 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [6, 43] ⟨areaIndex (0,3,5),true,(86019/500000)⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (1,2,5),true,(97481/250000)⟩⟩,
   .regular ⟨.polynomial 29,[36],⟨areaIndex (2,3,4),false,(69877/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[253, 4, 286, 20, 252, 271],⟨areaIndex (2,4,8),false,(8298/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[254, 5, 287, 21, 252, 246],⟨areaIndex (2,8,9),false,(280929/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[254, 269, 12, 49, 254],⟨areaIndex (0,2,7),false,(452201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,5, false⟩,[255, 270, 13, 50, 295, 252, 251],⟨areaIndex (1,5,7),false,(364957/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[256, 271, 14, 51, 28, 248],⟨areaIndex (2,5,7),false,(431287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[257, 8, 26, 25, 33, 274, 264],⟨areaIndex (3,8,9),true,(15501/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,7, false⟩,[52, 20, 286, 292, 51, 46],⟨areaIndex (4,7,8),false,(131999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[254, 48, 24, 30, 286, 268, 266],⟨areaIndex (3,4,8),true,(104787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[252, 46, 274, 275, 298, 32],⟨areaIndex (0,2,7),true,(242827/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(242827/1000000)⟩, ⟨areaIndex (3,4,8),true,(104787/1000000)⟩, ⟨areaIndex (4,7,8),false,(131999/500000)⟩,
   ⟨areaIndex (3,8,9),true,(15501/100000)⟩, ⟨areaIndex (2,5,7),false,(431287/1000000)⟩, ⟨areaIndex (1,5,7),false,(364957/500000)⟩,
   ⟨areaIndex (0,2,7),false,(452201/1000000)⟩, ⟨areaIndex (2,8,9),false,(280929/500000)⟩, ⟨areaIndex (2,4,8),false,(8298/15625)⟩,
   ⟨areaIndex (2,3,4),false,(69877/250000)⟩, ⟨areaIndex (1,2,5),true,(97481/250000)⟩, ⟨areaIndex (0,3,5),true,(86019/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[253, 47, 275, 276, 262, 298, 11],⟨areaIndex (0,3,7),false,(44779/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[254, 48, 276, 277, 262, 21],⟨areaIndex (0,4,7),false,(242929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[255, 49, 277, 278, 18, 12],⟨areaIndex (1,2,7),true,(181573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[256, 50, 278, 279, 283, 17],⟨areaIndex (2,3,7),true,(14553/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[8, 269, 276, 278, 14, 19],⟨areaIndex (1,5,8),true,(4933/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[9, 270, 277, 279, 278, 33],⟨areaIndex (5,8,9),true,(190361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[13, 270, 44, 278, 286, 7, 274],⟨areaIndex (3,4,7),true,(101407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[14, 271, 45, 279, 21, 32, 42],⟨areaIndex (3,5,7),true,(19849/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[15, 272, 46, 280, 54, 32, 42],⟨areaIndex (4,5,7),true,(81103/250000)⟩⟩, .regular ⟨.polynomial 30,[31, 274],⟨areaIndex (2,4,5),true,(721079/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 297, 6],⟨areaIndex (1,2,3),true,(390997/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 38, 287],⟨areaIndex (1,2,4),true,(438907/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(438907/1000000)⟩, ⟨areaIndex (1,2,3),true,(390997/1000000)⟩, ⟨areaIndex (2,4,5),true,(721079/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(81103/250000)⟩, ⟨areaIndex (3,5,7),true,(19849/62500)⟩, ⟨areaIndex (3,4,7),true,(101407/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(190361/1000000)⟩, ⟨areaIndex (1,5,8),true,(4933/31250)⟩, ⟨areaIndex (2,3,7),true,(14553/125000)⟩,
   ⟨areaIndex (1,2,7),true,(181573/1000000)⟩, ⟨areaIndex (0,4,7),false,(242929/500000)⟩, ⟨areaIndex (0,3,7),false,(44779/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 35,[7, 294, 277],⟨areaIndex (1,5,7),true,(21491/62500)⟩⟩, .regular ⟨.polynomial 59,[9, 288, 5],⟨areaIndex (2,3,5),true,(44563/62500)⟩⟩,
   .regular ⟨.polynomial 36,[2, 289, 24, 290, 267],⟨areaIndex (1,2,7),true,(36381/200000)⟩⟩, .regular ⟨.polynomial 5,[295, 290, 1, 291, 268],⟨areaIndex (2,3,7),true,(29189/250000)⟩⟩,
   .regular ⟨.polynomial 6,[296, 289, 294, 6, 238],⟨areaIndex (2,4,9),true,(171471/1000000)⟩⟩, .regular ⟨.polynomial 7,[293, 290, 0, 292, 270],⟨areaIndex (2,7,9),true,(161/1250)⟩⟩,
   .regular ⟨.polynomial 37,[318, 286, 316, 296, 27],⟨areaIndex (0,3,9),true,(135479/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 287, 307, 297, 28],⟨areaIndex (1,3,9),true,(36251/200000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 288, 298, 290, 29],⟨areaIndex (3,5,9),true,(268181/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 289, 4, 291, 30],⟨areaIndex (4,5,9),true,(11879/40000)⟩⟩,
   .regular ⟨.polynomial 56,[323, 297, 40, 32, 27],⟨areaIndex (0,2,5),true,(199039/1000000)⟩⟩, .regular ⟨.polynomial 42,[33, 288, 10, 297, 27],⟨areaIndex (1,5,8),true,(158227/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(158227/1000000)⟩, ⟨areaIndex (0,2,5),true,(199039/1000000)⟩, ⟨areaIndex (4,5,9),true,(11879/40000)⟩,
   ⟨areaIndex (3,5,9),true,(268181/1000000)⟩, ⟨areaIndex (1,3,9),true,(36251/200000)⟩, ⟨areaIndex (0,3,9),true,(135479/500000)⟩,
   ⟨areaIndex (2,7,9),true,(161/1250)⟩, ⟨areaIndex (2,4,9),true,(171471/1000000)⟩, ⟨areaIndex (2,3,7),true,(29189/250000)⟩,
   ⟨areaIndex (1,2,7),true,(36381/200000)⟩, ⟨areaIndex (2,3,5),true,(44563/62500)⟩, ⟨areaIndex (1,5,7),true,(21491/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 60,[54, 289, 313, 48, 26],⟨areaIndex (0,5,8),true,(122187/1000000)⟩⟩, .regular ⟨.polynomial 45,[305, 0, 295, 54, 15, 320, 247],⟨areaIndex (0,4,8),true,(56793/500000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 315, 301, 0, 302, 1, 275],⟨areaIndex (0,2,8),true,(43999/200000)⟩⟩, .regular ⟨.polynomial 46,[292, 10, 291, 17, 21, 303, 35],⟨areaIndex (5,7,9),true,(47409/250000)⟩⟩,
   .regular ⟨.polynomial 47,[316, 303, 21, 38, 315, 18, 250],⟨areaIndex (1,4,7),true,(164829/1000000)⟩⟩, .regular ⟨.polynomial 48,[315, 302, 32, 39, 9, 303, 251],⟨areaIndex (1,8,9),true,(4887/31250)⟩⟩,
   .regular ⟨.polynomial 17,[330, 295, 14, 5, 51, 304, 36],⟨areaIndex (3,5,8),true,(58741/250000)⟩⟩, .regular ⟨.polynomial 49,[330, 296, 307, 6, 50, 305, 37],⟨areaIndex (4,5,8),true,(29397/125000)⟩⟩,
   .regular ⟨.polynomial 50,[18, 296, 11, 304, 310, 297, 284],⟨areaIndex (3,7,8),true,(109741/1000000)⟩⟩, .regular ⟨.polynomial 18,[23, 297, 11, 305, 16, 298, 285],⟨areaIndex (4,7,8),true,(30381/250000)⟩⟩,
   .regular ⟨.polynomial 62,[33, 52, 26],⟨areaIndex (0,3,5),true,(175841/1000000)⟩⟩, .regular ⟨.polynomial 51,[330, 324, 2],⟨areaIndex (0,3,7),true,(295741/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(295741/1000000)⟩, ⟨areaIndex (0,3,5),true,(175841/1000000)⟩, ⟨areaIndex (4,7,8),true,(30381/250000)⟩,
   ⟨areaIndex (3,7,8),true,(109741/1000000)⟩, ⟨areaIndex (4,5,8),true,(29397/125000)⟩, ⟨areaIndex (3,5,8),true,(58741/250000)⟩,
   ⟨areaIndex (1,8,9),true,(4887/31250)⟩, ⟨areaIndex (1,4,7),true,(164829/1000000)⟩, ⟨areaIndex (5,7,9),true,(47409/250000)⟩,
   ⟨areaIndex (0,2,8),true,(43999/200000)⟩, ⟨areaIndex (0,4,8),true,(56793/500000)⟩, ⟨areaIndex (0,5,8),true,(122187/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 58,[34, 54, 27],⟨areaIndex (0,4,5),true,(144601/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 326, 3],⟨areaIndex (0,4,7),true,(32811/100000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 327, 303],⟨areaIndex (0,5,7),true,(308187/1000000)⟩⟩, .regular ⟨.polynomial 21,[24, 326, 23],⟨areaIndex (1,2,3),true,(391661/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 11, 316],⟨areaIndex (1,2,4),true,(219867/500000)⟩⟩, .regular ⟨.polynomial 53,[17, 323, 306],⟨areaIndex (1,5,7),true,(344227/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[26, 317, 34],⟨areaIndex (2,3,5),true,(35667/50000)⟩⟩, .regular ⟨.polynomial 23,[27, 315, 10],⟨areaIndex (2,3,8),true,(319497/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[320, 316, 10],⟨areaIndex (2,4,8),true,(76881/250000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(391661/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[36],⟨areaIndex (2,3,4),false,(278921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[309, 3, 342, 20, 308, 327],⟨areaIndex (2,4,8),false,(530187/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(530187/1000000)⟩, ⟨areaIndex (2,3,4),false,(278921/1000000)⟩, ⟨areaIndex (1,2,5),true,(391661/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(76881/250000)⟩, ⟨areaIndex (2,3,8),true,(319497/1000000)⟩, ⟨areaIndex (2,3,5),true,(35667/50000)⟩,
   ⟨areaIndex (1,5,7),true,(344227/1000000)⟩, ⟨areaIndex (1,2,4),true,(219867/500000)⟩, ⟨areaIndex (1,2,3),true,(391661/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(308187/1000000)⟩, ⟨areaIndex (0,4,7),true,(32811/100000)⟩, ⟨areaIndex (0,4,5),true,(144601/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[310, 4, 343, 21, 308, 302],⟨areaIndex (2,8,9),false,(561649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[310, 325, 11, 49, 310],⟨areaIndex (0,2,7),false,(22571/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,5, false⟩,[311, 326, 12, 50, 351, 308, 307],⟨areaIndex (1,5,7),false,(36491/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[312, 327, 13, 51, 28, 304],⟨areaIndex (2,5,7),false,(215103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[313, 7, 26, 25, 33, 330, 320],⟨areaIndex (3,8,9),true,(155721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,7, false⟩,[52, 20, 342, 348, 51, 46],⟨areaIndex (4,7,8),false,(52597/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[310, 48, 24, 30, 342, 324, 322],⟨areaIndex (3,4,8),true,(26217/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[308, 46, 330, 331, 354, 32],⟨areaIndex (0,2,7),true,(30391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[309, 47, 331, 332, 318, 354, 21],⟨areaIndex (0,3,7),false,(55923/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[310, 48, 332, 333, 318, 20],⟨areaIndex (0,4,7),false,(242559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[311, 49, 333, 334, 17, 12],⟨areaIndex (1,2,7),true,(36471/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[312, 50, 334, 335, 339, 16],⟨areaIndex (2,3,7),true,(14599/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(14599/125000)⟩, ⟨areaIndex (1,2,7),true,(36471/200000)⟩, ⟨areaIndex (0,4,7),false,(242559/500000)⟩,
   ⟨areaIndex (0,3,7),false,(55923/125000)⟩, ⟨areaIndex (0,2,7),true,(30391/125000)⟩, ⟨areaIndex (3,4,8),true,(26217/250000)⟩,
   ⟨areaIndex (4,7,8),false,(52597/200000)⟩, ⟨areaIndex (3,8,9),true,(155721/1000000)⟩, ⟨areaIndex (2,5,7),false,(215103/500000)⟩,
   ⟨areaIndex (1,5,7),false,(36491/50000)⟩, ⟨areaIndex (0,2,7),false,(22571/50000)⟩, ⟨areaIndex (2,8,9),false,(561649/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[8, 325, 332, 334, 14, 18],⟨areaIndex (1,5,8),true,(3977/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[9, 326, 333, 335, 334, 33],⟨areaIndex (5,8,9),true,(9551/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[13, 326, 44, 334, 342, 7, 330],⟨areaIndex (3,4,7),true,(101429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[14, 327, 45, 335, 20, 32, 42],⟨areaIndex (3,5,7),true,(12787/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[15, 328, 46, 336, 54, 32, 42],⟨areaIndex (4,5,7),true,(162933/500000)⟩⟩, .regular ⟨.polynomial 30,[31, 330],⟨areaIndex (2,4,5),true,(360687/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 353, 6],⟨areaIndex (1,2,3),true,(392147/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 38, 343],⟨areaIndex (1,2,4),true,(55023/125000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 350, 333],⟨areaIndex (1,5,7),true,(8627/25000)⟩⟩, .regular ⟨.polynomial 59,[9, 344, 5],⟨areaIndex (2,3,5),true,(715467/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 345, 24, 346, 323],⟨areaIndex (1,2,7),true,(91249/500000)⟩⟩, .regular ⟨.polynomial 5,[351, 346, 1, 347, 324],⟨areaIndex (2,3,7),true,(58509/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(58509/500000)⟩, ⟨areaIndex (1,2,7),true,(91249/500000)⟩, ⟨areaIndex (2,3,5),true,(715467/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(8627/25000)⟩, ⟨areaIndex (1,2,4),true,(55023/125000)⟩, ⟨areaIndex (1,2,3),true,(392147/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(360687/500000)⟩, ⟨areaIndex (4,5,7),true,(162933/500000)⟩, ⟨areaIndex (3,5,7),true,(12787/40000)⟩,
   ⟨areaIndex (3,4,7),true,(101429/1000000)⟩, ⟨areaIndex (5,8,9),true,(9551/50000)⟩, ⟨areaIndex (1,5,8),true,(3977/25000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 6,[352, 345, 350, 6, 294],⟨areaIndex (2,4,9),true,(171501/1000000)⟩⟩, .regular ⟨.polynomial 7,[349, 346, 0, 348, 326],⟨areaIndex (2,7,9),true,(12881/100000)⟩⟩,
   .regular ⟨.polynomial 37,[374, 342, 372, 352, 27],⟨areaIndex (0,3,9),true,(33941/125000)⟩⟩, .regular ⟨.polynomial 38,[8, 343, 363, 353, 28],⟨areaIndex (1,3,9),true,(9101/50000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 344, 354, 346, 29],⟨areaIndex (3,5,9),true,(53913/200000)⟩⟩, .regular ⟨.polynomial 41,[11, 345, 4, 347, 30],⟨areaIndex (4,5,9),true,(297709/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[379, 353, 39, 32, 27],⟨areaIndex (0,2,5),true,(100471/500000)⟩⟩, .regular ⟨.polynomial 42,[33, 344, 10, 353, 27],⟨areaIndex (1,5,8),true,(31853/200000)⟩⟩,
   .regular ⟨.polynomial 60,[54, 345, 369, 48, 26],⟨areaIndex (0,5,8),true,(123333/1000000)⟩⟩, .regular ⟨.polynomial 45,[361, 0, 351, 54, 15, 376, 303],⟨areaIndex (0,4,8),true,(113857/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 371, 357, 0, 358, 1, 331],⟨areaIndex (0,2,8),true,(110207/500000)⟩⟩, .regular ⟨.polynomial 46,[348, 10, 347, 17, 21, 359, 35],⟨areaIndex (5,7,9),true,(1521/8000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(1521/8000)⟩, ⟨areaIndex (0,2,8),true,(110207/500000)⟩, ⟨areaIndex (0,4,8),true,(113857/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(123333/1000000)⟩, ⟨areaIndex (1,5,8),true,(31853/200000)⟩, ⟨areaIndex (0,2,5),true,(100471/500000)⟩,
   ⟨areaIndex (4,5,9),true,(297709/1000000)⟩, ⟨areaIndex (3,5,9),true,(53913/200000)⟩, ⟨areaIndex (1,3,9),true,(9101/50000)⟩,
   ⟨areaIndex (0,3,9),true,(33941/125000)⟩, ⟨areaIndex (2,7,9),true,(12881/100000)⟩, ⟨areaIndex (2,4,9),true,(171501/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 47,[372, 359, 21, 38, 371, 18, 306],⟨areaIndex (1,4,7),true,(165063/1000000)⟩⟩, .regular ⟨.polynomial 48,[371, 358, 32, 39, 9, 359, 307],⟨areaIndex (1,8,9),true,(78533/500000)⟩⟩,
   .regular ⟨.polynomial 17,[386, 351, 14, 5, 50, 360, 36],⟨areaIndex (3,5,8),true,(235873/1000000)⟩⟩, .regular ⟨.polynomial 49,[386, 352, 363, 6, 49, 361, 37],⟨areaIndex (4,5,8),true,(11799/50000)⟩⟩,
   .regular ⟨.polynomial 50,[18, 352, 11, 360, 366, 353, 340],⟨areaIndex (3,7,8),true,(55067/500000)⟩⟩, .regular ⟨.polynomial 18,[23, 353, 11, 361, 16, 354, 341],⟨areaIndex (4,7,8),true,(3801/31250)⟩⟩,
   .regular ⟨.polynomial 62,[33, 51, 26],⟨areaIndex (0,3,5),true,(90239/500000)⟩⟩, .regular ⟨.polynomial 51,[386, 380, 2],⟨areaIndex (0,3,7),true,(148067/500000)⟩⟩,
   .regular ⟨.polynomial 58,[34, 53, 27],⟨areaIndex (0,4,5),true,(29787/200000)⟩⟩, .regular ⟨.polynomial 20,[11, 382, 3],⟨areaIndex (0,4,7),true,(328489/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 383, 359],⟨areaIndex (0,5,7),true,(309333/1000000)⟩⟩, .regular ⟨.polynomial 21,[24, 382, 23],⟨areaIndex (1,2,3),true,(98129/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(98129/250000)⟩, ⟨areaIndex (0,5,7),true,(309333/1000000)⟩, ⟨areaIndex (0,4,7),true,(328489/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(29787/200000)⟩, ⟨areaIndex (0,3,7),true,(148067/500000)⟩, ⟨areaIndex (0,3,5),true,(90239/500000)⟩,
   ⟨areaIndex (4,7,8),true,(3801/31250)⟩, ⟨areaIndex (3,7,8),true,(55067/500000)⟩, ⟨areaIndex (4,5,8),true,(11799/50000)⟩,
   ⟨areaIndex (3,5,8),true,(235873/1000000)⟩, ⟨areaIndex (1,8,9),true,(78533/500000)⟩, ⟨areaIndex (1,4,7),true,(165063/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 22,[25, 11, 372],⟨areaIndex (1,2,4),true,(440561/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 379, 362],⟨areaIndex (1,5,7),true,(69053/200000)⟩⟩,
   .regular ⟨.polynomial 61,[26, 373, 34],⟨areaIndex (2,3,5),true,(715693/1000000)⟩⟩, .regular ⟨.polynomial 23,[27, 371, 10],⟨areaIndex (2,3,8),true,(40019/125000)⟩⟩,
   .regular ⟨.polynomial 54,[376, 372, 10],⟨areaIndex (2,4,8),true,(19227/62500)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(98129/250000)⟩⟩,
   .regular ⟨.polynomial 29,[36],⟨areaIndex (2,3,4),false,(139313/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[365, 3, 398, 20, 364, 383],⟨areaIndex (2,4,8),false,(529711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[366, 4, 399, 21, 364, 358],⟨areaIndex (2,8,9),false,(561537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[366, 381, 11, 49, 366],⟨areaIndex (0,2,7),false,(451041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,5, false⟩,[367, 382, 12, 50, 407, 364, 363],⟨areaIndex (1,5,7),false,(364887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[368, 383, 13, 51, 28, 360],⟨areaIndex (2,5,7),false,(53703/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(53703/125000)⟩, ⟨areaIndex (1,5,7),false,(364887/500000)⟩, ⟨areaIndex (0,2,7),false,(451041/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(561537/1000000)⟩, ⟨areaIndex (2,4,8),false,(529711/1000000)⟩, ⟨areaIndex (2,3,4),false,(139313/500000)⟩,
   ⟨areaIndex (1,2,5),true,(98129/250000)⟩, ⟨areaIndex (2,4,8),true,(19227/62500)⟩, ⟨areaIndex (2,3,8),true,(40019/125000)⟩,
   ⟨areaIndex (2,3,5),true,(715693/1000000)⟩, ⟨areaIndex (1,5,7),true,(69053/200000)⟩, ⟨areaIndex (1,2,4),true,(440561/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[369, 7, 26, 25, 33, 386, 376],⟨areaIndex (3,8,9),true,(19493/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,7, false⟩,[52, 20, 398, 404, 51, 46],⟨areaIndex (4,7,8),false,(131173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[366, 48, 24, 30, 398, 380, 378],⟨areaIndex (3,4,8),true,(104909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[364, 46, 386, 387, 410, 32],⟨areaIndex (0,2,7),true,(243331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[365, 47, 387, 388, 374, 410, 21],⟨areaIndex (0,3,7),false,(44689/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[366, 48, 388, 389, 374, 20],⟨areaIndex (0,4,7),false,(30291/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[367, 49, 389, 390, 17, 12],⟨areaIndex (1,2,7),true,(18271/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[368, 50, 390, 391, 395, 16],⟨areaIndex (2,3,7),true,(117043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[8, 381, 388, 390, 14, 18],⟨areaIndex (1,5,8),true,(79853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[9, 382, 389, 391, 390, 33],⟨areaIndex (5,8,9),true,(38277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[13, 382, 44, 390, 398, 7, 386],⟨areaIndex (3,4,7),true,(317/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[14, 383, 45, 391, 20, 32, 42],⟨areaIndex (3,5,7),true,(320919/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(320919/1000000)⟩, ⟨areaIndex (3,4,7),true,(317/3125)⟩, ⟨areaIndex (5,8,9),true,(38277/200000)⟩,
   ⟨areaIndex (1,5,8),true,(79853/500000)⟩, ⟨areaIndex (2,3,7),true,(117043/1000000)⟩, ⟨areaIndex (1,2,7),true,(18271/100000)⟩,
   ⟨areaIndex (0,4,7),false,(30291/62500)⟩, ⟨areaIndex (0,3,7),false,(44689/100000)⟩, ⟨areaIndex (0,2,7),true,(243331/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(104909/1000000)⟩, ⟨areaIndex (4,7,8),false,(131173/500000)⟩, ⟨areaIndex (3,8,9),true,(19493/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[15, 384, 46, 392, 54, 32, 42],⟨areaIndex (4,5,7),true,(5103/15625)⟩⟩, .regular ⟨.polynomial 30,[31, 386],⟨areaIndex (2,4,5),true,(360741/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 409, 6],⟨areaIndex (1,2,3),true,(392753/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 38, 399],⟨areaIndex (1,2,4),true,(440773/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 406, 389],⟨areaIndex (1,5,7),true,(172853/500000)⟩⟩, .regular ⟨.polynomial 59,[9, 400, 5],⟨areaIndex (2,3,5),true,(358481/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 401, 24, 402, 379],⟨areaIndex (1,2,7),true,(91389/500000)⟩⟩, .regular ⟨.polynomial 5,[407, 402, 1, 403, 380],⟨areaIndex (2,3,7),true,(58589/500000)⟩⟩,
   .regular ⟨.polynomial 6,[408, 401, 406, 6, 350],⟨areaIndex (2,4,9),true,(21439/125000)⟩⟩, .regular ⟨.polynomial 7,[405, 402, 0, 404, 382],⟨areaIndex (2,7,9),true,(128813/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[430, 398, 428, 408, 27],⟨areaIndex (0,3,9),true,(33977/125000)⟩⟩, .regular ⟨.polynomial 38,[8, 399, 419, 409, 28],⟨areaIndex (1,3,9),true,(36483/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(36483/200000)⟩, ⟨areaIndex (0,3,9),true,(33977/125000)⟩, ⟨areaIndex (2,7,9),true,(128813/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(21439/125000)⟩, ⟨areaIndex (2,3,7),true,(58589/500000)⟩, ⟨areaIndex (1,2,7),true,(91389/500000)⟩,
   ⟨areaIndex (2,3,5),true,(358481/500000)⟩, ⟨areaIndex (1,5,7),true,(172853/500000)⟩, ⟨areaIndex (1,2,4),true,(440773/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(392753/1000000)⟩, ⟨areaIndex (2,4,5),true,(360741/500000)⟩, ⟨areaIndex (4,5,7),true,(5103/15625)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 39,[6, 400, 410, 402, 29],⟨areaIndex (3,5,9),true,(270349/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 401, 4, 403, 30],⟨areaIndex (4,5,9),true,(18629/62500)⟩⟩,
   .regular ⟨.polynomial 56,[435, 409, 39, 32, 27],⟨areaIndex (0,2,5),true,(50483/250000)⟩⟩, .regular ⟨.polynomial 42,[33, 400, 10, 409, 27],⟨areaIndex (1,5,8),true,(159801/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[54, 401, 425, 48, 26],⟨areaIndex (0,5,8),true,(24803/200000)⟩⟩, .regular ⟨.polynomial 45,[417, 0, 407, 54, 15, 432, 359],⟨areaIndex (0,4,8),true,(114007/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 427, 413, 0, 414, 1, 387],⟨areaIndex (0,2,8),true,(55161/250000)⟩⟩, .regular ⟨.polynomial 46,[404, 10, 403, 17, 21, 415, 35],⟨areaIndex (5,7,9),true,(190381/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[428, 415, 21, 38, 427, 18, 362],⟨areaIndex (1,4,7),true,(82587/500000)⟩⟩, .regular ⟨.polynomial 48,[427, 414, 32, 39, 9, 415, 363],⟨areaIndex (1,8,9),true,(3147/20000)⟩⟩,
   .regular ⟨.polynomial 17,[442, 407, 14, 5, 50, 416, 36],⟨areaIndex (3,5,8),true,(236373/1000000)⟩⟩, .regular ⟨.polynomial 49,[442, 408, 419, 6, 49, 417, 37],⟨areaIndex (4,5,8),true,(236397/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(236397/1000000)⟩, ⟨areaIndex (3,5,8),true,(236373/1000000)⟩, ⟨areaIndex (1,8,9),true,(3147/20000)⟩,
   ⟨areaIndex (1,4,7),true,(82587/500000)⟩, ⟨areaIndex (5,7,9),true,(190381/1000000)⟩, ⟨areaIndex (0,2,8),true,(55161/250000)⟩,
   ⟨areaIndex (0,4,8),true,(114007/1000000)⟩, ⟨areaIndex (0,5,8),true,(24803/200000)⟩, ⟨areaIndex (1,5,8),true,(159801/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(50483/250000)⟩, ⟨areaIndex (4,5,9),true,(18629/62500)⟩, ⟨areaIndex (3,5,9),true,(270349/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 50,[18, 408, 11, 416, 422, 409, 396],⟨areaIndex (3,7,8),true,(110367/1000000)⟩⟩, .regular ⟨.polynomial 18,[23, 409, 11, 417, 16, 410, 397],⟨areaIndex (4,7,8),true,(121681/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[33, 51, 26],⟨areaIndex (0,3,5),true,(91681/500000)⟩⟩, .regular ⟨.polynomial 51,[442, 436, 2],⟨areaIndex (0,3,7),true,(296367/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[34, 53, 27],⟨areaIndex (0,4,5),true,(151269/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 438, 3],⟨areaIndex (0,4,7),true,(20543/62500)⟩⟩,
   .regular ⟨.polynomial 52,[13, 439, 415],⟨areaIndex (0,5,7),true,(62003/200000)⟩⟩, .regular ⟨.polynomial 21,[24, 438, 23],⟨areaIndex (1,2,3),true,(98239/250000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 11, 428],⟨areaIndex (1,2,4),true,(55119/125000)⟩⟩, .regular ⟨.polynomial 53,[17, 435, 418],⟨areaIndex (1,5,7),true,(345801/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[26, 429, 34],⟨areaIndex (2,3,5),true,(717097/1000000)⟩⟩, .regular ⟨.polynomial 23,[27, 427, 10],⟨areaIndex (2,3,8),true,(64109/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(64109/200000)⟩, ⟨areaIndex (2,3,5),true,(717097/1000000)⟩, ⟨areaIndex (1,5,7),true,(345801/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(55119/125000)⟩, ⟨areaIndex (1,2,3),true,(98239/250000)⟩, ⟨areaIndex (0,5,7),true,(62003/200000)⟩,
   ⟨areaIndex (0,4,7),true,(20543/62500)⟩, ⟨areaIndex (0,4,5),true,(151269/1000000)⟩, ⟨areaIndex (0,3,7),true,(296367/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(91681/500000)⟩, ⟨areaIndex (4,7,8),true,(121681/1000000)⟩, ⟨areaIndex (3,7,8),true,(110367/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 54,[432, 428, 10],⟨areaIndex (2,4,8),true,(307681/1000000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(98239/250000)⟩⟩,
   .regular ⟨.polynomial 29,[36],⟨areaIndex (2,3,4),false,(139259/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[421, 3, 454, 20, 419, 413],⟨areaIndex (2,8,9),false,(22459/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[421, 436, 10, 48, 421],⟨areaIndex (0,2,7),false,(225421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,5, false⟩,[422, 437, 11, 49, 462, 419, 418],⟨areaIndex (1,5,7),false,(2919/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[423, 438, 12, 50, 27, 415],⟨areaIndex (2,5,7),false,(429319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[424, 6, 25, 24, 32, 441, 431],⟨areaIndex (3,8,9),true,(19507/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,7, false⟩,[51, 19, 453, 459, 50, 45],⟨areaIndex (4,7,8),false,(65457/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[421, 47, 23, 29, 453, 435, 433],⟨areaIndex (3,4,8),true,(26233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[419, 45, 441, 442, 465, 31],⟨areaIndex (0,2,7),true,(60859/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[420, 46, 442, 443, 429, 465, 20],⟨areaIndex (0,3,7),false,(446583/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(446583/1000000)⟩, ⟨areaIndex (0,2,7),true,(60859/250000)⟩, ⟨areaIndex (3,4,8),true,(26233/250000)⟩,
   ⟨areaIndex (4,7,8),false,(65457/250000)⟩, ⟨areaIndex (3,8,9),true,(19507/125000)⟩, ⟨areaIndex (2,5,7),false,(429319/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(2919/4000)⟩, ⟨areaIndex (0,2,7),false,(225421/500000)⟩, ⟨areaIndex (2,8,9),false,(22459/40000)⟩,
   ⟨areaIndex (2,3,4),false,(139259/500000)⟩, ⟨areaIndex (1,2,5),true,(98239/250000)⟩, ⟨areaIndex (2,4,8),true,(307681/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[421, 47, 443, 444, 429, 19],⟨areaIndex (0,4,7),false,(484407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[422, 48, 444, 445, 16, 11],⟨areaIndex (1,2,7),true,(91441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[423, 49, 445, 446, 450, 15],⟨areaIndex (2,3,7),true,(14649/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[8, 436, 443, 445, 13, 17],⟨areaIndex (1,5,8),true,(160031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[9, 437, 444, 446, 445, 32],⟨areaIndex (5,8,9),true,(23947/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[13, 437, 43, 445, 453, 7, 441],⟨areaIndex (3,4,7),true,(50723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[14, 438, 44, 446, 19, 31, 41],⟨areaIndex (3,5,7),true,(2573/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[15, 439, 45, 447, 53, 31, 41],⟨areaIndex (4,5,7),true,(163479/500000)⟩⟩,
   .regular ⟨.polynomial 30,[30, 441],⟨areaIndex (2,4,5),true,(721531/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 464, 6],⟨areaIndex (1,2,3),true,(196537/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 37, 454],⟨areaIndex (1,2,4),true,(13783/31250)⟩⟩, .regular ⟨.polynomial 35,[7, 461, 444],⟨areaIndex (1,5,7),true,(346031/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(346031/1000000)⟩, ⟨areaIndex (1,2,4),true,(13783/31250)⟩, ⟨areaIndex (1,2,3),true,(196537/500000)⟩,
   ⟨areaIndex (2,4,5),true,(721531/1000000)⟩, ⟨areaIndex (4,5,7),true,(163479/500000)⟩, ⟨areaIndex (3,5,7),true,(2573/8000)⟩,
   ⟨areaIndex (3,4,7),true,(50723/500000)⟩, ⟨areaIndex (5,8,9),true,(23947/125000)⟩, ⟨areaIndex (1,5,8),true,(160031/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(14649/125000)⟩, ⟨areaIndex (1,2,7),true,(91441/500000)⟩, ⟨areaIndex (0,4,7),false,(484407/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 59,[9, 455, 5],⟨areaIndex (2,3,5),true,(717817/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 456, 23, 457, 434],⟨areaIndex (1,2,7),true,(36583/200000)⟩⟩,
   .regular ⟨.polynomial 5,[462, 457, 1, 458, 435],⟨areaIndex (2,3,7),true,(117269/1000000)⟩⟩, .regular ⟨.polynomial 6,[463, 456, 461, 6, 405],⟨areaIndex (2,4,9),true,(171517/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[460, 457, 0, 459, 437],⟨areaIndex (2,7,9),true,(25763/200000)⟩⟩, .regular ⟨.polynomial 38,[7, 453, 473, 463, 26],⟨areaIndex (1,3,9),true,(2853/15625)⟩⟩,
   .regular ⟨.polynomial 39,[5, 454, 464, 456, 27],⟨areaIndex (3,5,9),true,(13537/50000)⟩⟩, .regular ⟨.polynomial 41,[10, 455, 3, 457, 28],⟨areaIndex (4,5,9),true,(298197/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[489, 463, 37, 30, 26],⟨areaIndex (0,2,5),true,(50623/250000)⟩⟩, .regular ⟨.polynomial 42,[31, 454, 9, 463, 26],⟨areaIndex (1,5,8),true,(2001/12500)⟩⟩,
   .regular ⟨.polynomial 60,[52, 455, 479, 46, 25],⟨areaIndex (0,5,8),true,(124461/1000000)⟩⟩, .regular ⟨.polynomial 45,[471, 0, 461, 52, 14, 486, 413],⟨areaIndex (0,4,8),true,(57049/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(57049/500000)⟩, ⟨areaIndex (0,5,8),true,(124461/1000000)⟩, ⟨areaIndex (1,5,8),true,(2001/12500)⟩,
   ⟨areaIndex (0,2,5),true,(50623/250000)⟩, ⟨areaIndex (4,5,9),true,(298197/1000000)⟩, ⟨areaIndex (3,5,9),true,(13537/50000)⟩,
   ⟨areaIndex (1,3,9),true,(2853/15625)⟩, ⟨areaIndex (2,7,9),true,(25763/200000)⟩, ⟨areaIndex (2,4,9),true,(171517/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(117269/1000000)⟩, ⟨areaIndex (1,2,7),true,(36583/200000)⟩, ⟨areaIndex (2,3,5),true,(717817/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 16,[15, 481, 467, 0, 468, 1, 441],⟨areaIndex (0,2,8),true,(220787/1000000)⟩⟩, .regular ⟨.polynomial 47,[481, 468, 19, 35, 480, 16, 415],⟨areaIndex (1,4,7),true,(165231/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[480, 467, 30, 36, 8, 468, 416],⟨areaIndex (1,8,9),true,(157493/1000000)⟩⟩, .regular ⟨.polynomial 17,[495, 460, 12, 4, 47, 469, 34],⟨areaIndex (3,5,8),true,(236667/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[495, 461, 472, 5, 46, 470, 35],⟨areaIndex (4,5,8),true,(118317/500000)⟩⟩, .regular ⟨.polynomial 50,[16, 461, 10, 469, 475, 462, 449],⟨areaIndex (3,7,8),true,(55247/500000)⟩⟩,
   .regular ⟨.polynomial 18,[21, 462, 10, 470, 14, 463, 450],⟨areaIndex (4,7,8),true,(1217/10000)⟩⟩, .regular ⟨.polynomial 58,[30, 48, 23],⟨areaIndex (0,4,5),true,(76283/500000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 489, 1],⟨areaIndex (0,4,7),true,(164399/500000)⟩⟩, .regular ⟨.polynomial 52,[10, 490, 466],⟨areaIndex (0,5,7),true,(310461/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 489, 19],⟨areaIndex (1,2,3),true,(12287/31250)⟩⟩, .regular ⟨.polynomial 63,[462, 45, 26],⟨areaIndex (1,4,5),true,(347791/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(347791/1000000)⟩, ⟨areaIndex (1,2,3),true,(12287/31250)⟩, ⟨areaIndex (0,5,7),true,(310461/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(164399/500000)⟩, ⟨areaIndex (0,4,5),true,(76283/500000)⟩, ⟨areaIndex (4,7,8),true,(1217/10000)⟩,
   ⟨areaIndex (3,7,8),true,(55247/500000)⟩, ⟨areaIndex (4,5,8),true,(118317/500000)⟩, ⟨areaIndex (3,5,8),true,(236667/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(157493/1000000)⟩, ⟨areaIndex (1,4,7),true,(165231/1000000)⟩, ⟨areaIndex (0,2,8),true,(220787/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 22,[22, 10, 480],⟨areaIndex (1,2,4),true,(220573/500000)⟩⟩, .regular ⟨.polynomial 53,[15, 487, 470],⟨areaIndex (1,5,7),true,(2163/6250)⟩⟩,
   .regular ⟨.polynomial 61,[23, 481, 31],⟨areaIndex (2,3,5),true,(358947/500000)⟩⟩, .regular ⟨.polynomial 23,[24, 479, 9],⟨areaIndex (2,3,8),true,(320763/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[480, 23, 472],⟨areaIndex (2,8,9),true,(62963/200000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (1,2,5),true,(12287/31250)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (3,4,5),false,(141053/500000)⟩⟩, .regular ⟨.polynomial 29,[34],⟨areaIndex (2,3,4),false,(278469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[474, 4, 507, 19, 472, 466],⟨areaIndex (2,8,9),false,(561437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[474, 489, 12, 46, 474],⟨areaIndex (0,2,7),false,(112683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,5, false⟩,[475, 490, 13, 47, 515, 472, 471],⟨areaIndex (1,5,7),false,(91217/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[476, 491, 14, 48, 26, 468],⟨areaIndex (2,5,7),false,(8583/20000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(8583/20000)⟩, ⟨areaIndex (1,5,7),false,(91217/125000)⟩, ⟨areaIndex (0,2,7),false,(112683/250000)⟩,
   ⟨areaIndex (2,8,9),false,(561437/1000000)⟩, ⟨areaIndex (2,3,4),false,(278469/1000000)⟩, ⟨areaIndex (3,4,5),false,(141053/500000)⟩,
   ⟨areaIndex (1,2,5),true,(12287/31250)⟩, ⟨areaIndex (2,8,9),true,(62963/200000)⟩, ⟨areaIndex (2,3,8),true,(320763/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(358947/500000)⟩, ⟨areaIndex (1,5,7),true,(2163/6250)⟩, ⟨areaIndex (1,2,4),true,(220573/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,7, false⟩,[48, 18, 505, 511, 47, 42],⟨areaIndex (4,7,8),false,(32691/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[473, 44, 22, 27, 505, 487, 485],⟨areaIndex (3,4,8),true,(6559/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[471, 42, 493, 494, 517, 29],⟨areaIndex (0,2,7),true,(30437/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[472, 43, 494, 495, 480, 19],⟨areaIndex (0,4,7),false,(484269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[473, 44, 495, 496, 15, 10],⟨areaIndex (1,2,7),true,(22871/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[474, 45, 496, 497, 480, 17],⟨areaIndex (1,4,7),false,(402749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[475, 46, 497, 498, 502, 15],⟨areaIndex (2,3,7),true,(117277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[476, 47, 498, 499, 11, 12],⟨areaIndex (3,4,7),false,(190537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[8, 489, 496, 498, 14, 18],⟨areaIndex (1,5,8),true,(40051/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[12, 489, 40, 497, 505, 7, 493],⟨areaIndex (3,4,7),true,(2029/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[13, 490, 41, 498, 19, 30, 39],⟨areaIndex (3,5,7),true,(40253/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[14, 491, 42, 499, 50, 30, 39],⟨areaIndex (4,5,7),true,(327153/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(327153/1000000)⟩, ⟨areaIndex (3,5,7),true,(40253/125000)⟩, ⟨areaIndex (3,4,7),true,(2029/20000)⟩,
   ⟨areaIndex (1,5,8),true,(40051/250000)⟩, ⟨areaIndex (3,4,7),false,(190537/1000000)⟩, ⟨areaIndex (2,3,7),true,(117277/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(402749/1000000)⟩, ⟨areaIndex (1,2,7),true,(22871/125000)⟩, ⟨areaIndex (0,4,7),false,(484269/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(30437/125000)⟩, ⟨areaIndex (3,4,8),true,(6559/62500)⟩, ⟨areaIndex (4,7,8),false,(32691/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 30,[29, 493],⟨areaIndex (2,4,5),true,(14431/20000)⟩⟩, .regular ⟨.polynomial 34,[8, 35, 505],⟨areaIndex (1,2,4),true,(441199/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 512, 495],⟨areaIndex (1,5,7),true,(86551/250000)⟩⟩, .regular ⟨.polynomial 59,[8, 506, 4],⟨areaIndex (2,3,5),true,(718301/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 507, 22, 508, 485],⟨areaIndex (1,2,7),true,(36597/200000)⟩⟩, .regular ⟨.polynomial 5,[513, 508, 1, 509, 486],⟨areaIndex (2,3,7),true,(117321/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[514, 507, 512, 5, 456],⟨areaIndex (2,4,9),true,(171519/1000000)⟩⟩, .regular ⟨.polynomial 37,[535, 503, 533, 513, 23],⟨areaIndex (0,3,9),true,(271969/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 504, 514, 506, 24],⟨areaIndex (3,5,9),true,(270949/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 505, 2, 507, 25],⟨areaIndex (4,5,9),true,(298257/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[539, 513, 36, 28, 23],⟨areaIndex (0,2,5),true,(101417/500000)⟩⟩, .regular ⟨.polynomial 42,[29, 504, 8, 513, 23],⟨areaIndex (1,5,8),true,(16023/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(16023/100000)⟩, ⟨areaIndex (0,2,5),true,(101417/500000)⟩, ⟨areaIndex (4,5,9),true,(298257/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(270949/1000000)⟩, ⟨areaIndex (0,3,9),true,(271969/1000000)⟩, ⟨areaIndex (2,4,9),true,(171519/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(117321/1000000)⟩, ⟨areaIndex (1,2,7),true,(36597/200000)⟩, ⟨areaIndex (2,3,5),true,(718301/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(86551/250000)⟩, ⟨areaIndex (1,2,4),true,(441199/1000000)⟩, ⟨areaIndex (2,4,5),true,(14431/20000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 60,[48, 505, 529, 43, 23],⟨areaIndex (0,5,8),true,(124721/1000000)⟩⟩, .regular ⟨.polynomial 45,[521, 0, 511, 48, 12, 536, 463],⟨areaIndex (0,4,8),true,(114151/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 531, 517, 0, 518, 1, 491],⟨areaIndex (0,2,8),true,(55217/250000)⟩⟩, .regular ⟨.polynomial 47,[531, 518, 17, 33, 530, 14, 465],⟨areaIndex (1,4,7),true,(8263/50000)⟩⟩,
   .regular ⟨.polynomial 49,[543, 509, 520, 3, 43, 518, 30],⟨areaIndex (4,5,8),true,(7399/31250)⟩⟩, .regular ⟨.polynomial 50,[13, 509, 8, 517, 523, 510, 497],⟨areaIndex (3,7,8),true,(22113/200000)⟩⟩,
   .regular ⟨.polynomial 18,[17, 510, 8, 518, 11, 511, 498],⟨areaIndex (4,7,8),true,(30427/250000)⟩⟩, .regular ⟨.polynomial 51,[542, 536, 1],⟨areaIndex (0,3,7),true,(59313/200000)⟩⟩,
   .regular ⟨.polynomial 58,[28, 46, 20],⟨areaIndex (0,4,5),true,(30669/200000)⟩⟩, .regular ⟨.polynomial 20,[7, 538, 2],⟨areaIndex (0,4,7),true,(328859/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 539, 515],⟨areaIndex (0,5,7),true,(310721/1000000)⟩⟩, .regular ⟨.polynomial 21,[18, 538, 17],⟨areaIndex (1,2,3),true,(196653/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(196653/500000)⟩, ⟨areaIndex (0,5,7),true,(310721/1000000)⟩, ⟨areaIndex (0,4,7),true,(328859/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(30669/200000)⟩, ⟨areaIndex (0,3,7),true,(59313/200000)⟩, ⟨areaIndex (4,7,8),true,(30427/250000)⟩,
   ⟨areaIndex (3,7,8),true,(22113/200000)⟩, ⟨areaIndex (4,5,8),true,(7399/31250)⟩, ⟨areaIndex (1,4,7),true,(8263/50000)⟩,
   ⟨areaIndex (0,2,8),true,(55217/250000)⟩, ⟨areaIndex (0,4,8),true,(114151/1000000)⟩, ⟨areaIndex (0,5,8),true,(124721/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 22,[19, 8, 528],⟨areaIndex (1,2,4),true,(88249/200000)⟩⟩, .regular ⟨.polynomial 65,[540, 31, 29],⟨areaIndex (1,3,4),false,(250143/500000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 536, 519],⟨areaIndex (1,5,7),true,(34623/100000)⟩⟩, .regular ⟨.polynomial 61,[21, 530, 28],⟨areaIndex (2,3,5),true,(143669/200000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 528, 10],⟨areaIndex (2,3,8),true,(160443/500000)⟩⟩, .regular ⟨.polynomial 54,[533, 529, 10],⟨areaIndex (2,4,8),true,(76927/250000)⟩⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (1,2,5),true,(196653/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (3,4,5),false,(56331/200000)⟩⟩,
   .regular ⟨.polynomial 29,[31],⟨areaIndex (2,3,4),false,(5569/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[523, 4, 556, 18, 521, 515],⟨areaIndex (2,8,9),false,(112283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[523, 538, 12, 43, 23, 515],⟨areaIndex (2,5,7),false,(107263/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[524, 539, 13, 44, 27, 541, 531],⟨areaIndex (3,7,9),true,(4483/40000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(4483/40000)⟩, ⟨areaIndex (2,5,7),false,(107263/250000)⟩, ⟨areaIndex (2,8,9),false,(112283/200000)⟩,
   ⟨areaIndex (2,3,4),false,(5569/20000)⟩, ⟨areaIndex (3,4,5),false,(56331/200000)⟩, ⟨areaIndex (1,2,5),true,(196653/500000)⟩,
   ⟨areaIndex (2,4,8),true,(76927/250000)⟩, ⟨areaIndex (2,3,8),true,(160443/500000)⟩, ⟨areaIndex (2,3,5),true,(143669/200000)⟩,
   ⟨areaIndex (1,5,7),true,(34623/100000)⟩, ⟨areaIndex (1,3,4),false,(250143/500000)⟩, ⟨areaIndex (1,2,4),true,(88249/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[525, 6, 22, 21, 28, 542, 532],⟨areaIndex (3,8,9),true,(31223/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[518, 37, 540, 541, 12, 6],⟨areaIndex (1,2,7),true,(183013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[519, 38, 541, 542, 5, 6],⟨areaIndex (3,4,7),false,(23799/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[520, 22, 541, 9, 14, 8],⟨areaIndex (1,2,8),true,(92867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[5, 533, 540, 542, 9, 13],⟨areaIndex (1,5,8),true,(160299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[7, 533, 84, 541, 40, 24, 31],⟨areaIndex (4,5,7),true,(327259/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(327259/1000000)⟩, ⟨areaIndex (1,5,8),true,(160299/1000000)⟩, ⟨areaIndex (1,2,8),true,(92867/500000)⟩,
   ⟨areaIndex (3,4,7),false,(23799/125000)⟩, ⟨areaIndex (1,2,7),true,(183013/1000000)⟩, ⟨areaIndex (3,8,9),true,(31223/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,2,8),true,(55217/250000)⟩, ⟨areaIndex (0,3,7),true,(59313/200000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(271969/1000000)⟩, ⟨areaIndex (0,4,5),true,(30669/200000)⟩, ⟨areaIndex (0,5,7),true,(310721/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(124721/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(196653/500000)⟩,
   ⟨areaIndex (1,2,4),true,(88249/200000)⟩, ⟨areaIndex (1,2,5),true,(196653/500000)⟩, ⟨areaIndex (1,2,7),true,(183013/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(92867/500000)⟩, ⟨areaIndex (1,3,4),false,(250143/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(160299/1000000)⟩, ⟨areaIndex (2,3,4),false,(5569/20000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,8),true,(160443/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(14431/20000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(76927/250000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,8,9),true,(62963/200000)⟩,
   ⟨areaIndex (3,4,7),false,(23799/125000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(4483/40000)⟩,
   ⟨areaIndex (3,8,9),true,(31223/200000)⟩, ⟨areaIndex (4,5,7),true,(327259/1000000)⟩, ⟨areaIndex (4,5,8),true,(7399/31250)⟩,
   ⟨areaIndex (4,7,8),true,(30427/250000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmppStage0
