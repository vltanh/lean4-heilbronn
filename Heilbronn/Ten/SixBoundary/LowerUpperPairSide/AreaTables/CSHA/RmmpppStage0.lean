module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmpppStage0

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,5),false,(87253/100000)⟩, ⟨areaIndex (2,3,9),false,(114544217/250000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩, ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(87253/100000)⟩, ⟨areaIndex (0,2,3),false,(87964404571/100000000000)⟩,
   ⟨areaIndex (0,1,9),false,(114865754018243/157000000000000)⟩, ⟨areaIndex (0,1,5),false,(518307935757/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(785577806489/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(12747/100000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(153758589/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(12035595429/100000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495078719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (114865754018243/157000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (518307935757/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (153758589/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (12035595429/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 8 2 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 0 2 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 3 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 0 1 3 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 8 0 1 2 3

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 8 0 1 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 1 2 3

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 2 4 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,5,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,4,5,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,9) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,4,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 0 8 1 3 5 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 0 8 2 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 1 7 2 3 5 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 4 5 7 8 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 5 8 0 2 4 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 7 8 2 3 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,3,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,4,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((1),[(0,5,7),(0,3,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,3,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation49 : Relation := .fan (1,3,5) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,3,5) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,1,3,5)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,3,5,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,5,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,5,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,3,5,7)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 8 2 3 5 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,1,5,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,5,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,1,3,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def terms63 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 1 3 5 7 8 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 5 7 2 3 4 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,1,2,7)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 0 1 2 3 4 5

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 7 8 0 3 5 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,1,7,9)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (1,3,7,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (2,4,7,8)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (2,7,8,9)

def clause78 : Clause := [(relation78.index facts false).getD []]

def terms79 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   clause63_holds S hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   clause79_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 38],⟨areaIndex (1,7,8),false,(219131/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 45, 33],⟨areaIndex (0,1,7),false,(446981/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 25, 24],⟨areaIndex (4,5,7),false,(50053/100000)⟩⟩, .regular ⟨.polynomial 3,[53, 45, 51, 49, 14],⟨areaIndex (0,2,5),true,(5823/62500)⟩⟩,
   .regular ⟨.polynomial 4,[53, 46, 52, 49, 15],⟨areaIndex (0,3,5),true,(48203/500000)⟩⟩, .regular ⟨.polynomial 5,[55, 30, 52, 40, 11],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 26, 2, 41, 12],⟨areaIndex (1,2,5),true,(21097/200000)⟩⟩, .regular ⟨.polynomial 7,[34, 27, 32, 31, 10],⟨areaIndex (2,4,9),true,(158489/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 28, 0, 30, 9],⟨areaIndex (2,7,9),true,(124649/1000000)⟩⟩, .regular ⟨.polynomial 9,[56, 41, 53, 3, 21],⟨areaIndex (2,3,7),true,(22947/200000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 42, 54, 43, 22],⟨areaIndex (3,5,7),true,(24737/100000)⟩⟩, .regular ⟨.polynomial 11,[53, 0, 51, 29, 8],⟨areaIndex (0,3,5),true,(97801/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(97801/1000000)⟩, ⟨areaIndex (3,5,7),true,(24737/100000)⟩, ⟨areaIndex (2,3,7),true,(22947/200000)⟩,
   ⟨areaIndex (2,7,9),true,(124649/1000000)⟩, ⟨areaIndex (2,4,9),true,(158489/1000000)⟩, ⟨areaIndex (1,2,5),true,(21097/200000)⟩,
   ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,3,5),true,(48203/500000)⟩, ⟨areaIndex (0,2,5),true,(5823/62500)⟩,
   ⟨areaIndex (4,5,7),false,(50053/100000)⟩, ⟨areaIndex (0,1,7),false,(446981/1000000)⟩, ⟨areaIndex (1,7,8),false,(219131/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[36, 28, 32, 30, 15],⟨areaIndex (4,5,9),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 13,[43, 26, 41, 27, 12],⟨areaIndex (5,7,9),true,(78939/500000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 28, 43, 29, 13],⟨areaIndex (3,5,8),true,(78939/500000)⟩⟩, .regular ⟨.polynomial 15,[39, 59, 37, 60, 38, 3, 23],⟨areaIndex (4,5,7),true,(33579/125000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 54, 38, 57, 39, 55, 13],⟨areaIndex (0,2,8),true,(99033/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 49, 39, 66, 57, 11, 22],⟨areaIndex (0,2,7),true,(234017/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 41, 58, 45, 62, 42, 25],⟨areaIndex (3,5,7),true,(273097/1000000)⟩⟩, .regular ⟨.polynomial 19,[68, 41, 51, 15, 63, 12, 22],⟨areaIndex (0,1,7),true,(30003/125000)⟩⟩,
   .regular ⟨.polynomial 20,[70, 5, 14, 59, 69, 41, 28],⟨areaIndex (1,5,8),true,(50607/500000)⟩⟩, .regular ⟨.polynomial 21,[70, 35, 53, 60, 65, 0, 19],⟨areaIndex (3,5,8),true,(226921/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[72, 37, 16, 60, 71, 41, 30],⟨areaIndex (1,7,8),true,(18871/200000)⟩⟩, .regular ⟨.polynomial 23,[47, 36, 10, 42, 15, 37, 23],⟨areaIndex (4,7,8),true,(6297/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(6297/62500)⟩, ⟨areaIndex (1,7,8),true,(18871/200000)⟩, ⟨areaIndex (3,5,8),true,(226921/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(50607/500000)⟩, ⟨areaIndex (0,1,7),true,(30003/125000)⟩, ⟨areaIndex (3,5,7),true,(273097/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(234017/1000000)⟩, ⟨areaIndex (0,2,8),true,(99033/500000)⟩, ⟨areaIndex (4,5,7),true,(33579/125000)⟩,
   ⟨areaIndex (3,5,8),true,(78939/500000)⟩, ⟨areaIndex (5,7,9),true,(78939/500000)⟩, ⟨areaIndex (4,5,9),true,(133709/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6, 61, 15],⟨areaIndex (0,2,9),true,(225833/500000)⟩⟩, .regular ⟨.polynomial 25,[4, 2, 39],⟨areaIndex (1,5,7),true,(288569/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 45, 41],⟨areaIndex (2,3,8),true,(60147/200000)⟩⟩, .regular ⟨.polynomial 27,[28, 50, 11],⟨areaIndex (2,5,7),false,(255449/500000)⟩⟩,
   .support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [68, 0] ⟨areaIndex (0,2,5),true,(8729/62500)⟩, .regular ⟨.polynomial 29,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 30,[54],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[43, 63, 75, 11, 81, 39],⟨areaIndex (0,2,7),false,(56051/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[44, 64, 76, 12, 3, 25, 2],⟨areaIndex (2,5,7),false,(17729/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[45, 65, 77, 13, 8, 68, 58],⟨areaIndex (2,7,9),true,(4179/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[42, 24, 78, 16, 76, 58, 52],⟨areaIndex (4,5,7),true,(283621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,4, true⟩,[43, 8, 78, 18, 81, 80],⟨areaIndex (0,4,8),true,(12559/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(12559/125000)⟩, ⟨areaIndex (4,5,7),true,(283621/1000000)⟩, ⟨areaIndex (2,7,9),true,(4179/31250)⟩,
   ⟨areaIndex (2,5,7),false,(17729/40000)⟩, ⟨areaIndex (0,2,7),false,(56051/125000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(8729/62500)⟩, ⟨areaIndex (2,5,7),false,(255449/500000)⟩,
   ⟨areaIndex (2,3,8),true,(60147/200000)⟩, ⟨areaIndex (1,5,7),true,(288569/1000000)⟩, ⟨areaIndex (0,2,9),true,(225833/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[44, 9, 79, 19, 42, 38],⟨areaIndex (2,8,9),false,(70941/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,9, true⟩,[43, 3, 74, 19, 46, 72],⟨areaIndex (1,7,9),false,(374419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[43, 19, 12, 70, 73, 63, 58],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 20, 61, 29, 89, 88, 87],⟨areaIndex (0,1,7),true,(17367/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[10, 18, 61, 13, 67, 41],⟨areaIndex (2,4,8),false,(275849/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[42, 6, 63, 64, 48, 83],⟨areaIndex (0,4,7),false,(245309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[43, 7, 64, 65, 12, 60],⟨areaIndex (3,5,7),false,(490567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[10, 57, 62, 64, 78, 47, 5],⟨areaIndex (1,8,9),false,(62459/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 58, 63, 65, 64, 30],⟨areaIndex (5,8,9),true,(35749/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[8, 58, 6, 64, 65, 0],⟨areaIndex (5,7,9),true,(160793/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[84, 23],⟨areaIndex (0,1,3),true,(138841/200000)⟩⟩, .regular ⟨.polynomial 31,[23, 61],⟨areaIndex (2,4,5),true,(350301/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(350301/500000)⟩, ⟨areaIndex (0,1,3),true,(138841/200000)⟩, ⟨areaIndex (5,7,9),true,(160793/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(35749/200000)⟩, ⟨areaIndex (1,8,9),false,(62459/100000)⟩, ⟨areaIndex (3,5,7),false,(490567/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(245309/500000)⟩, ⟨areaIndex (2,4,8),false,(275849/500000)⟩, ⟨areaIndex (0,1,7),true,(17367/62500)⟩,
   ⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (1,7,9),false,(374419/1000000)⟩, ⟨areaIndex (2,8,9),false,(70941/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[60, 8, 80],⟨areaIndex (0,3,7),false,(448109/1000000)⟩⟩, .regular ⟨.polynomial 32,[58, 9, 86],⟨areaIndex (1,7,9),false,(180379/500000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 88, 26],⟨areaIndex (0,4,7),true,(18389/62500)⟩⟩, .regular ⟨.polynomial 34,[4, 89, 11, 94, 2],⟨areaIndex (0,1,8),true,(201743/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[102, 72, 23, 87, 58],⟨areaIndex (1,2,5),true,(22343/200000)⟩⟩, .regular ⟨.polynomial 7,[80, 73, 78, 5, 23],⟨areaIndex (2,4,9),true,(169371/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[80, 71, 79, 72, 23],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 36,[7, 72, 1, 73, 24],⟨areaIndex (4,5,9),true,(264403/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[77, 10, 76, 70, 23],⟨areaIndex (5,8,9),true,(179357/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 71, 95, 36, 56],⟨areaIndex (0,5,8),true,(2009/15625)⟩⟩,
   .regular ⟨.polynomial 39,[91, 96, 32, 101, 90, 0, 15],⟨areaIndex (0,1,8),true,(210647/1000000)⟩⟩, .regular ⟨.polynomial 40,[86, 1, 77, 42, 11, 102, 29],⟨areaIndex (0,4,8),true,(22043/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(22043/200000)⟩, ⟨areaIndex (0,1,8),true,(210647/1000000)⟩, ⟨areaIndex (0,5,8),true,(2009/15625)⟩,
   ⟨areaIndex (5,8,9),true,(179357/1000000)⟩, ⟨areaIndex (4,5,9),true,(264403/1000000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩,
   ⟨areaIndex (2,4,9),true,(169371/1000000)⟩, ⟨areaIndex (1,2,5),true,(22343/200000)⟩, ⟨areaIndex (0,1,8),true,(201743/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(18389/62500)⟩, ⟨areaIndex (1,7,9),false,(180379/500000)⟩, ⟨areaIndex (0,3,7),false,(448109/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[12, 98, 82, 0, 83, 2, 57],⟨areaIndex (0,2,8),true,(107749/500000)⟩⟩, .regular ⟨.polynomial 17,[32, 93, 83, 14, 101, 55, 66],⟨areaIndex (0,2,7),true,(119221/500000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 98, 82, 94, 87, 36, 32],⟨areaIndex (1,7,9),true,(125273/1000000)⟩⟩, .regular ⟨.polynomial 42,[77, 9, 76, 15, 6, 86, 22],⟨areaIndex (5,7,9),true,(88443/500000)⟩⟩,
   .regular ⟨.polynomial 20,[114, 42, 58, 6, 17, 85, 72],⟨areaIndex (1,5,8),true,(141/1250)⟩⟩, .regular ⟨.polynomial 21,[18, 79, 97, 7, 109, 0, 63],⟨areaIndex (3,5,8),true,(120799/500000)⟩⟩,
   .regular ⟨.polynomial 43,[112, 80, 89, 8, 15, 87, 34],⟨areaIndex (4,5,8),true,(28953/125000)⟩⟩, .regular ⟨.polynomial 22,[117, 82, 61, 105, 20, 86, 75],⟨areaIndex (1,7,8),true,(11797/125000)⟩⟩,
   .regular ⟨.polynomial 44,[94, 81, 13, 87, 93, 82, 68],⟨areaIndex (3,7,8),true,(104837/1000000)⟩⟩, .regular ⟨.polynomial 23,[21, 82, 13, 88, 15, 83, 69],⟨areaIndex (4,7,8),true,(11589/100000)⟩⟩,
   .regular ⟨.polynomial 45,[113, 108, 1],⟨areaIndex (0,3,7),true,(290837/1000000)⟩⟩, .regular ⟨.polynomial 46,[11, 109, 1],⟨areaIndex (0,4,7),true,(63821/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(63821/200000)⟩, ⟨areaIndex (0,3,7),true,(290837/1000000)⟩, ⟨areaIndex (4,7,8),true,(11589/100000)⟩,
   ⟨areaIndex (3,7,8),true,(104837/1000000)⟩, ⟨areaIndex (1,7,8),true,(11797/125000)⟩, ⟨areaIndex (4,5,8),true,(28953/125000)⟩,
   ⟨areaIndex (3,5,8),true,(120799/500000)⟩, ⟨areaIndex (1,5,8),true,(141/1250)⟩, ⟨areaIndex (5,7,9),true,(88443/500000)⟩,
   ⟨areaIndex (1,7,9),true,(125273/1000000)⟩, ⟨areaIndex (0,2,7),true,(119221/500000)⟩, ⟨areaIndex (0,2,8),true,(107749/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[14, 110, 86],⟨areaIndex (0,5,7),true,(19661/62500)⟩⟩, .regular ⟨.polynomial 25,[8, 5, 87],⟨areaIndex (1,5,7),true,(18761/62500)⟩⟩,
   .regular ⟨.polynomial 26,[64, 93, 5],⟨areaIndex (2,3,8),true,(78143/250000)⟩⟩, .support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [2, 42] ⟨areaIndex (0,2,5),true,(89141/500000)⟩,
   .support 48 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [3, 27] ⟨areaIndex (0,3,5),true,(8839/50000)⟩, .regular ⟨.polynomial 30,[29],⟨areaIndex (2,3,4),false,(149699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[90, 110, 7, 38, 90],⟨areaIndex (0,1,7),false,(54393/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[91, 111, 8, 39, 129, 87],⟨areaIndex (0,2,7),false,(8687/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[92, 112, 9, 40, 127, 74],⟨areaIndex (2,3,7),true,(116259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[93, 113, 10, 41, 5, 28, 51],⟨areaIndex (2,5,7),false,(210997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[91, 19, 119, 42, 127, 116, 99],⟨areaIndex (3,4,7),true,(105407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[91, 2, 12, 21, 125, 35, 101],⟨areaIndex (4,5,7),true,(293891/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(293891/1000000)⟩, ⟨areaIndex (3,4,7),true,(105407/1000000)⟩, ⟨areaIndex (2,5,7),false,(210997/500000)⟩,
   ⟨areaIndex (2,3,7),true,(116259/1000000)⟩, ⟨areaIndex (0,2,7),false,(8687/20000)⟩, ⟨areaIndex (0,1,7),false,(54393/125000)⟩,
   ⟨areaIndex (2,3,4),false,(149699/500000)⟩, ⟨areaIndex (0,3,5),true,(8839/50000)⟩, ⟨areaIndex (0,2,5),true,(89141/500000)⟩,
   ⟨areaIndex (2,3,8),true,(78143/250000)⟩, ⟨areaIndex (1,5,7),true,(18761/62500)⟩, ⟨areaIndex (0,5,7),true,(19661/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[92, 9, 127, 23, 91, 111],⟨areaIndex (2,4,8),false,(535299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[93, 10, 128, 24, 91, 87],⟨areaIndex (2,8,9),false,(112571/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[42, 99, 23, 18, 119, 20, 31],⟨areaIndex (3,5,7),true,(30739/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[57, 0, 109, 6, 137, 40, 135],⟨areaIndex (0,1,7),true,(55587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[89, 4, 110, 111, 96, 133, 11],⟨areaIndex (0,3,7),false,(111821/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[7, 103, 108, 110, 124, 93, 39],⟨areaIndex (1,8,9),false,(75497/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 104, 109, 111, 110, 26],⟨areaIndex (5,8,9),true,(191927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[5, 104, 52, 110, 117, 25, 36],⟨areaIndex (3,5,7),true,(157487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[6, 105, 53, 111, 44, 25, 36],⟨areaIndex (4,5,7),true,(9829/31250)⟩⟩, .regular ⟨.polynomial 0,[131, 25],⟨areaIndex (0,1,3),true,(347113/500000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 108],⟨areaIndex (2,4,5),true,(35787/50000)⟩⟩, .regular ⟨.polynomial 32,[104, 7, 132],⟨areaIndex (1,7,9),false,(72139/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(72139/200000)⟩, ⟨areaIndex (2,4,5),true,(35787/50000)⟩, ⟨areaIndex (0,1,3),true,(347113/500000)⟩,
   ⟨areaIndex (4,5,7),true,(9829/31250)⟩, ⟨areaIndex (3,5,7),true,(157487/500000)⟩, ⟨areaIndex (5,8,9),true,(191927/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(75497/125000)⟩, ⟨areaIndex (0,3,7),false,(111821/250000)⟩, ⟨areaIndex (0,1,7),true,(55587/200000)⟩,
   ⟨areaIndex (3,5,7),true,(30739/100000)⟩, ⟨areaIndex (2,8,9),false,(112571/200000)⟩, ⟨areaIndex (2,4,8),false,(535299/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 49,[128, 22, 4],⟨areaIndex (1,3,5),true,(14163/20000)⟩⟩, .regular ⟨.polynomial 50,[16, 119, 5],⟨areaIndex (2,3,5),true,(710233/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[148, 118, 22, 133, 104],⟨areaIndex (1,2,5),true,(11689/100000)⟩⟩, .regular ⟨.polynomial 7,[126, 119, 124, 4, 69],⟨areaIndex (2,4,9),true,(170923/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 117, 125, 118, 22],⟨areaIndex (3,5,9),true,(124751/500000)⟩⟩, .regular ⟨.polynomial 36,[6, 118, 1, 119, 23],⟨areaIndex (4,5,9),true,(137709/500000)⟩⟩,
   .regular ⟨.polynomial 51,[125, 10, 124, 19, 99],⟨areaIndex (2,3,7),true,(117277/1000000)⟩⟩, .regular ⟨.polynomial 38,[44, 117, 141, 38, 102],⟨areaIndex (0,5,8),true,(17159/125000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 142, 30, 147, 136, 0, 61],⟨areaIndex (0,1,8),true,(108589/500000)⟩⟩, .regular ⟨.polynomial 40,[132, 1, 123, 44, 10, 148, 75],⟨areaIndex (0,4,8),true,(114777/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 144, 128, 0, 129, 2, 103],⟨areaIndex (0,2,8),true,(222469/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 143, 127, 139, 132, 33, 77],⟨areaIndex (1,7,9),true,(127521/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(127521/1000000)⟩, ⟨areaIndex (0,2,8),true,(222469/1000000)⟩, ⟨areaIndex (0,4,8),true,(114777/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(108589/500000)⟩, ⟨areaIndex (0,5,8),true,(17159/125000)⟩, ⟨areaIndex (2,3,7),true,(117277/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(137709/500000)⟩, ⟨areaIndex (3,5,9),true,(124751/500000)⟩, ⟨areaIndex (2,4,9),true,(170923/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(11689/100000)⟩, ⟨areaIndex (2,3,5),true,(710233/1000000)⟩, ⟨areaIndex (1,3,5),true,(14163/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[122, 8, 121, 13, 17, 131, 23],⟨areaIndex (5,7,9),true,(46847/250000)⟩⟩, .regular ⟨.polynomial 20,[159, 43, 103, 5, 15, 130, 117],⟨areaIndex (1,5,8),true,(115397/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 124, 142, 6, 39, 0, 31],⟨areaIndex (3,5,8),true,(254837/1000000)⟩⟩, .regular ⟨.polynomial 43,[157, 125, 134, 7, 39, 132, 31],⟨areaIndex (4,5,8),true,(24631/100000)⟩⟩,
   .regular ⟨.polynomial 22,[162, 43, 106, 150, 18, 131, 120],⟨areaIndex (1,7,8),true,(9563/100000)⟩⟩, .regular ⟨.polynomial 44,[15, 126, 12, 132, 138, 127, 113],⟨areaIndex (3,7,8),true,(107549/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 127, 12, 133, 14, 128, 114],⟨areaIndex (4,7,8),true,(118721/1000000)⟩⟩, .regular ⟨.polynomial 52,[21, 125, 120],⟨areaIndex (0,3,5),false,(5089/6250)⟩⟩,
   .regular ⟨.polynomial 53,[27, 43, 24],⟨areaIndex (0,3,5),true,(91133/500000)⟩⟩, .regular ⟨.polynomial 45,[160, 155, 3],⟨areaIndex (0,3,7),true,(293549/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[76, 45, 25],⟨areaIndex (0,4,5),true,(69243/500000)⟩⟩, .regular ⟨.polynomial 46,[13, 157, 4],⟨areaIndex (0,4,7),true,(163249/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(163249/500000)⟩, ⟨areaIndex (0,4,5),true,(69243/500000)⟩, ⟨areaIndex (0,3,7),true,(293549/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(91133/500000)⟩, ⟨areaIndex (0,3,5),false,(5089/6250)⟩, ⟨areaIndex (4,7,8),true,(118721/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(107549/1000000)⟩, ⟨areaIndex (1,7,8),true,(9563/100000)⟩, ⟨areaIndex (4,5,8),true,(24631/100000)⟩,
   ⟨areaIndex (3,5,8),true,(254837/1000000)⟩, ⟨areaIndex (1,5,8),true,(115397/1000000)⟩, ⟨areaIndex (5,7,9),true,(46847/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[16, 158, 134],⟨areaIndex (0,5,7),true,(40409/125000)⟩⟩, .regular ⟨.polynomial 25,[11, 8, 135],⟨areaIndex (1,5,7),true,(304027/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 144, 30],⟨areaIndex (2,3,5),true,(711251/1000000)⟩⟩, .regular ⟨.polynomial 26,[20, 142, 9],⟨areaIndex (2,3,8),true,(158913/500000)⟩⟩,
   .support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 42] ⟨areaIndex (0,2,5),true,(1187/6250)⟩, .regular ⟨.polynomial 30,[30],⟨areaIndex (2,3,4),false,(14213/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[138, 158, 8, 38, 138],⟨areaIndex (0,1,7),false,(27027/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[139, 159, 9, 39, 177, 135],⟨areaIndex (0,2,7),false,(431129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[140, 160, 10, 40, 138, 12],⟨areaIndex (0,5,7),false,(615707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[141, 161, 11, 41, 4, 30, 99],⟨areaIndex (2,5,7),false,(103861/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[139, 22, 167, 42, 175, 164, 147],⟨areaIndex (3,4,7),true,(105491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[139, 7, 174, 24, 137, 133],⟨areaIndex (2,8,9),false,(280493/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(280493/500000)⟩, ⟨areaIndex (3,4,7),true,(105491/1000000)⟩, ⟨areaIndex (2,5,7),false,(103861/250000)⟩,
   ⟨areaIndex (0,5,7),false,(615707/1000000)⟩, ⟨areaIndex (0,2,7),false,(431129/1000000)⟩, ⟨areaIndex (0,1,7),false,(27027/62500)⟩,
   ⟨areaIndex (2,3,4),false,(14213/50000)⟩, ⟨areaIndex (0,2,5),true,(1187/6250)⟩, ⟨areaIndex (2,3,8),true,(158913/500000)⟩,
   ⟨areaIndex (2,3,5),true,(711251/1000000)⟩, ⟨areaIndex (1,5,7),true,(304027/1000000)⟩, ⟨areaIndex (0,5,7),true,(40409/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[42, 145, 24, 19, 35, 21, 31],⟨areaIndex (3,5,7),true,(257/800)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[103, 0, 155, 30, 183, 39, 181],⟨areaIndex (0,1,7),true,(277941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[104, 23, 155, 10, 161, 135],⟨areaIndex (2,4,8),false,(524843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[136, 42, 157, 158, 143, 180, 18],⟨areaIndex (0,3,7),false,(446699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[137, 43, 158, 159, 143, 17],⟨areaIndex (0,4,7),false,(48577/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[7, 151, 156, 158, 172, 141, 41],⟨areaIndex (1,8,9),false,(14953/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 152, 157, 159, 158, 29],⟨areaIndex (5,8,9),true,(24663/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[7, 152, 100, 158, 16, 28, 38],⟨areaIndex (3,5,7),true,(327471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[8, 153, 101, 159, 45, 28, 38],⟨areaIndex (4,5,7),true,(328957/1000000)⟩⟩, .regular ⟨.polynomial 0,[179, 28],⟨areaIndex (0,1,3),true,(17387/25000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 156],⟨areaIndex (2,4,5),true,(718571/1000000)⟩⟩, .regular ⟨.polynomial 49,[175, 21, 3],⟨areaIndex (1,3,5),true,(362249/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(362249/500000)⟩, ⟨areaIndex (2,4,5),true,(718571/1000000)⟩, ⟨areaIndex (0,1,3),true,(17387/25000)⟩,
   ⟨areaIndex (4,5,7),true,(328957/1000000)⟩, ⟨areaIndex (3,5,7),true,(327471/1000000)⟩, ⟨areaIndex (5,8,9),true,(24663/125000)⟩,
   ⟨areaIndex (1,8,9),false,(14953/25000)⟩, ⟨areaIndex (0,4,7),false,(48577/100000)⟩, ⟨areaIndex (0,3,7),false,(446699/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(524843/1000000)⟩, ⟨areaIndex (0,1,7),true,(277941/1000000)⟩, ⟨areaIndex (3,5,7),true,(257/800)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 50,[41, 166, 4],⟨areaIndex (2,3,5),true,(180937/250000)⟩⟩, .regular ⟨.polynomial 6,[195, 165, 20, 180, 151],⟨areaIndex (1,2,5),true,(2369/20000)⟩⟩,
   .regular ⟨.polynomial 7,[173, 166, 171, 3, 116],⟨areaIndex (2,4,9),true,(85607/500000)⟩⟩, .regular ⟨.polynomial 35,[2, 164, 172, 165, 21],⟨areaIndex (3,5,9),true,(267211/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 165, 1, 166, 22],⟨areaIndex (4,5,9),true,(145553/500000)⟩⟩, .regular ⟨.polynomial 51,[172, 9, 171, 18, 146],⟨areaIndex (2,3,7),true,(59823/500000)⟩⟩,
   .regular ⟨.polynomial 38,[45, 164, 188, 40, 149],⟨areaIndex (0,5,8),true,(70573/500000)⟩⟩, .regular ⟨.polynomial 39,[7, 189, 29, 194, 183, 0, 108],⟨areaIndex (0,1,8),true,(110871/500000)⟩⟩,
   .regular ⟨.polynomial 40,[179, 1, 170, 45, 9, 195, 122],⟨areaIndex (0,4,8),true,(116327/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 191, 175, 0, 176, 2, 150],⟨areaIndex (0,2,8),true,(224579/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[29, 186, 176, 12, 33, 148, 159],⟨areaIndex (0,2,7),true,(248237/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 191, 175, 187, 180, 33, 125],⟨areaIndex (1,7,9),true,(32433/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(32433/250000)⟩, ⟨areaIndex (0,2,7),true,(248237/1000000)⟩, ⟨areaIndex (0,2,8),true,(224579/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(116327/1000000)⟩, ⟨areaIndex (0,1,8),true,(110871/500000)⟩, ⟨areaIndex (0,5,8),true,(70573/500000)⟩,
   ⟨areaIndex (2,3,7),true,(59823/500000)⟩, ⟨areaIndex (4,5,9),true,(145553/500000)⟩, ⟨areaIndex (3,5,9),true,(267211/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(85607/500000)⟩, ⟨areaIndex (1,2,5),true,(2369/20000)⟩, ⟨areaIndex (2,3,5),true,(180937/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 42,[170, 9, 169, 13, 17, 179, 21],⟨areaIndex (5,7,9),true,(192627/1000000)⟩⟩, .regular ⟨.polynomial 20,[207, 46, 151, 6, 15, 178, 165],⟨areaIndex (1,5,8),true,(58697/500000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 172, 190, 7, 40, 0, 31],⟨areaIndex (3,5,8),true,(259617/1000000)⟩⟩, .regular ⟨.polynomial 43,[205, 173, 182, 8, 39, 180, 31],⟨areaIndex (4,5,8),true,(250581/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[210, 46, 154, 198, 18, 179, 168],⟨areaIndex (1,7,8),true,(96049/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 174, 13, 180, 186, 175, 161],⟨areaIndex (3,7,8),true,(110739/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 175, 13, 181, 15, 176, 162],⟨areaIndex (4,7,8),true,(60321/500000)⟩⟩, .regular ⟨.polynomial 53,[27, 42, 23],⟨areaIndex (0,3,5),true,(51011/250000)⟩⟩,
   .regular ⟨.polynomial 56,[46, 35, 121],⟨areaIndex (0,3,5),false,(32509/40000)⟩⟩, .regular ⟨.polynomial 45,[208, 203, 3],⟨areaIndex (0,3,7),true,(296739/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[29, 45, 25],⟨areaIndex (0,4,5),true,(166459/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 205, 4],⟨areaIndex (0,4,7),true,(329969/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(329969/1000000)⟩, ⟨areaIndex (0,4,5),true,(166459/1000000)⟩, ⟨areaIndex (0,3,7),true,(296739/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(32509/40000)⟩, ⟨areaIndex (0,3,5),true,(51011/250000)⟩, ⟨areaIndex (4,7,8),true,(60321/500000)⟩,
   ⟨areaIndex (3,7,8),true,(110739/1000000)⟩, ⟨areaIndex (1,7,8),true,(96049/1000000)⟩, ⟨areaIndex (4,5,8),true,(250581/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(259617/1000000)⟩, ⟨areaIndex (1,5,8),true,(58697/500000)⟩, ⟨areaIndex (5,7,9),true,(192627/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[17, 206, 182],⟨areaIndex (0,5,7),true,(163573/500000)⟩⟩, .regular ⟨.polynomial 25,[11, 8, 183],⟨areaIndex (1,5,7),true,(306443/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 192, 30],⟨areaIndex (2,3,5),true,(726117/1000000)⟩⟩, .regular ⟨.polynomial 26,[21, 190, 9],⟨areaIndex (2,3,8),true,(64677/200000)⟩⟩,
   .support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 42] ⟨areaIndex (0,2,5),true,(19429/100000)⟩, .regular ⟨.polynomial 30,[30],⟨areaIndex (2,3,4),false,(281429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[186, 206, 8, 40, 186],⟨areaIndex (0,1,7),false,(214621/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[187, 207, 9, 41, 225, 183],⟨areaIndex (0,2,7),false,(21367/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[188, 208, 10, 42, 186, 11],⟨areaIndex (0,5,7),false,(1918/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[189, 209, 11, 43, 225, 182],⟨areaIndex (1,5,7),false,(254199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[190, 210, 12, 44, 5, 32, 148],⟨areaIndex (2,5,7),false,(205197/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[188, 23, 216, 45, 224, 213, 196],⟨areaIndex (3,4,7),true,(105573/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(105573/1000000)⟩, ⟨areaIndex (2,5,7),false,(205197/500000)⟩, ⟨areaIndex (1,5,7),false,(254199/500000)⟩,
   ⟨areaIndex (0,5,7),false,(1918/3125)⟩, ⟨areaIndex (0,2,7),false,(21367/50000)⟩, ⟨areaIndex (0,1,7),false,(214621/500000)⟩,
   ⟨areaIndex (2,3,4),false,(281429/1000000)⟩, ⟨areaIndex (0,2,5),true,(19429/100000)⟩, ⟨areaIndex (2,3,8),true,(64677/200000)⟩,
   ⟨areaIndex (2,3,5),true,(726117/1000000)⟩, ⟨areaIndex (1,5,7),true,(306443/1000000)⟩, ⟨areaIndex (0,5,7),true,(163573/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[188, 8, 223, 26, 186, 182],⟨areaIndex (2,8,9),false,(28021/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,9, true⟩,[187, 142, 218, 26, 190, 216],⟨areaIndex (1,7,9),false,(89857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[44, 195, 26, 21, 38, 23, 34],⟨areaIndex (3,5,7),true,(333119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[153, 0, 205, 33, 233, 41, 231],⟨areaIndex (0,1,7),true,(278327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[154, 1, 206, 34, 184, 36],⟨areaIndex (5,7,9),false,(26751/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[155, 26, 206, 13, 212, 186],⟨areaIndex (2,4,8),false,(130061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[187, 45, 208, 209, 194, 231, 22],⟨areaIndex (0,3,7),false,(222189/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[188, 46, 209, 210, 194, 20],⟨areaIndex (0,4,7),false,(120697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[9, 202, 207, 209, 223, 192, 6],⟨areaIndex (1,8,9),false,(296601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 203, 208, 210, 209, 32],⟨areaIndex (5,8,9),true,(200919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[9, 203, 151, 209, 19, 31, 42],⟨areaIndex (3,5,7),true,(338291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[10, 204, 152, 210, 48, 31, 42],⟨areaIndex (4,5,7),true,(334967/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(334967/1000000)⟩, ⟨areaIndex (3,5,7),true,(338291/1000000)⟩, ⟨areaIndex (5,8,9),true,(200919/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(296601/500000)⟩, ⟨areaIndex (0,4,7),false,(120697/250000)⟩, ⟨areaIndex (0,3,7),false,(222189/500000)⟩,
   ⟨areaIndex (2,4,8),false,(130061/250000)⟩, ⟨areaIndex (5,7,9),false,(26751/62500)⟩, ⟨areaIndex (0,1,7),true,(278327/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(333119/1000000)⟩, ⟨areaIndex (1,7,9),false,(89857/250000)⟩, ⟨areaIndex (2,8,9),false,(28021/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 0,[230, 31],⟨areaIndex (0,1,3),true,(695899/1000000)⟩⟩, .regular ⟨.polynomial 31,[30, 207],⟨areaIndex (2,4,5),true,(180123/250000)⟩⟩,
   .regular ⟨.polynomial 49,[226, 24, 3],⟨areaIndex (1,3,5),true,(368867/500000)⟩⟩, .regular ⟨.polynomial 50,[45, 217, 4],⟨areaIndex (2,3,5),true,(736937/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[246, 216, 23, 231, 202],⟨areaIndex (1,2,5),true,(23807/200000)⟩⟩, .regular ⟨.polynomial 7,[224, 217, 222, 3, 167],⟨areaIndex (2,4,9),true,(171411/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 215, 223, 216, 24],⟨areaIndex (3,5,9),true,(274257/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 216, 1, 217, 25],⟨areaIndex (4,5,9),true,(58947/200000)⟩⟩,
   .regular ⟨.polynomial 51,[223, 9, 222, 20, 197],⟨areaIndex (2,3,7),true,(60851/500000)⟩⟩, .regular ⟨.polynomial 57,[223, 214, 162, 215, 16],⟨areaIndex (2,7,8),true,(93093/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[50, 216, 240, 44, 201],⟨areaIndex (0,5,8),true,(14393/100000)⟩⟩, .regular ⟨.polynomial 39,[8, 241, 33, 246, 235, 0, 160],⟨areaIndex (0,1,8),true,(225237/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(225237/1000000)⟩, ⟨areaIndex (0,5,8),true,(14393/100000)⟩, ⟨areaIndex (2,7,8),true,(93093/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(60851/500000)⟩, ⟨areaIndex (4,5,9),true,(58947/200000)⟩, ⟨areaIndex (3,5,9),true,(274257/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(171411/1000000)⟩, ⟨areaIndex (1,2,5),true,(23807/200000)⟩, ⟨areaIndex (2,3,5),true,(736937/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(368867/500000)⟩, ⟨areaIndex (2,4,5),true,(180123/250000)⟩, ⟨areaIndex (0,1,3),true,(695899/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 40,[231, 1, 222, 50, 10, 247, 174],⟨areaIndex (0,4,8),true,(117131/1000000)⟩⟩, .regular ⟨.polynomial 58,[9, 243, 227, 248, 4, 2, 162],⟨areaIndex (0,2,8),true,(14269/62500)⟩⟩,
   .regular ⟨.polynomial 17,[33, 238, 228, 13, 37, 200, 211],⟨areaIndex (0,2,7),true,(124589/500000)⟩⟩, .regular ⟨.polynomial 41,[8, 243, 227, 239, 232, 37, 177],⟨areaIndex (1,7,9),true,(65351/500000)⟩⟩,
   .regular ⟨.polynomial 42,[222, 10, 221, 14, 18, 231, 22],⟨areaIndex (5,7,9),true,(39071/200000)⟩⟩, .regular ⟨.polynomial 20,[259, 50, 203, 6, 16, 230, 217],⟨areaIndex (1,5,8),true,(118277/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 224, 242, 7, 44, 0, 35],⟨areaIndex (3,5,8),true,(65931/250000)⟩⟩, .regular ⟨.polynomial 43,[257, 225, 234, 8, 43, 232, 35],⟨areaIndex (4,5,8),true,(63541/250000)⟩⟩,
   .regular ⟨.polynomial 22,[262, 50, 206, 250, 19, 10, 220],⟨areaIndex (1,7,8),true,(12063/125000)⟩⟩, .regular ⟨.polynomial 44,[17, 226, 14, 11, 238, 227, 213],⟨areaIndex (3,7,8),true,(22567/200000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 227, 14, 12, 16, 228, 214],⟨areaIndex (4,7,8),true,(121259/1000000)⟩⟩, .regular ⟨.polynomial 59,[31, 46, 37],⟨areaIndex (0,1,5),true,(3883/40000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(3883/40000)⟩, ⟨areaIndex (4,7,8),true,(121259/1000000)⟩, ⟨areaIndex (3,7,8),true,(22567/200000)⟩,
   ⟨areaIndex (1,7,8),true,(12063/125000)⟩, ⟨areaIndex (4,5,8),true,(63541/250000)⟩, ⟨areaIndex (3,5,8),true,(65931/250000)⟩,
   ⟨areaIndex (1,5,8),true,(118277/1000000)⟩, ⟨areaIndex (5,7,9),true,(39071/200000)⟩, ⟨areaIndex (1,7,9),true,(65351/500000)⟩,
   ⟨areaIndex (0,2,7),true,(124589/500000)⟩, ⟨areaIndex (0,2,8),true,(14269/62500)⟩, ⟨areaIndex (0,4,8),true,(117131/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[29, 47, 25],⟨areaIndex (0,3,5),true,(221059/1000000)⟩⟩, .regular ⟨.polynomial 56,[51, 40, 174],⟨areaIndex (0,3,5),false,(201897/250000)⟩⟩,
   .regular ⟨.polynomial 45,[261, 256, 4],⟨areaIndex (0,3,7),true,(59767/200000)⟩⟩, .regular ⟨.polynomial 54,[31, 50, 27],⟨areaIndex (0,4,5),true,(7173/40000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 258, 5],⟨areaIndex (0,4,7),true,(33139/100000)⟩⟩, .regular ⟨.polynomial 47,[18, 259, 235],⟨areaIndex (0,5,7),true,(32993/100000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 9, 236],⟨areaIndex (1,5,7),true,(307781/1000000)⟩⟩, .regular ⟨.polynomial 55,[22, 245, 32],⟨areaIndex (2,3,5),true,(738993/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 22, 10],⟨areaIndex (2,3,8),true,(32763/100000)⟩⟩, .regular ⟨.polynomial 60,[246, 23, 239],⟨areaIndex (2,5,7),true,(279093/1000000)⟩⟩,
   .support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [4, 47] ⟨areaIndex (0,2,5),true,(49393/250000)⟩, .regular ⟨.polynomial 30,[33],⟨areaIndex (2,3,4),false,(69877/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(69877/250000)⟩, ⟨areaIndex (0,2,5),true,(49393/250000)⟩, ⟨areaIndex (2,5,7),true,(279093/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(32763/100000)⟩, ⟨areaIndex (2,3,5),true,(738993/1000000)⟩, ⟨areaIndex (1,5,7),true,(307781/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(32993/100000)⟩, ⟨areaIndex (0,4,7),true,(33139/100000)⟩, ⟨areaIndex (0,4,5),true,(7173/40000)⟩,
   ⟨areaIndex (0,3,7),true,(59767/200000)⟩, ⟨areaIndex (0,3,5),false,(201897/250000)⟩, ⟨areaIndex (0,3,5),true,(221059/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[240, 260, 9, 44, 240],⟨areaIndex (0,1,7),false,(213573/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[241, 261, 10, 45, 279, 237],⟨areaIndex (0,2,7),false,(424851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[242, 262, 11, 46, 240, 12],⟨areaIndex (0,5,7),false,(76291/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[243, 263, 12, 47, 15, 236],⟨areaIndex (1,5,7),false,(505401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[244, 264, 13, 48, 5, 35, 202],⟨areaIndex (2,5,7),false,(407183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[242, 25, 270, 49, 278, 267, 250],⟨areaIndex (3,4,7),true,(10561/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[242, 9, 277, 28, 240, 236],⟨areaIndex (2,8,9),false,(279711/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,9, true⟩,[241, 196, 272, 28, 244, 270],⟨areaIndex (1,7,9),false,(89609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 250, 23, 26, 270, 254, 2],⟨areaIndex (3,4,8),true,(107131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[48, 250, 29, 24, 271, 0, 254],⟨areaIndex (3,4,7),true,(105639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[49, 251, 30, 25, 43, 27, 39],⟨areaIndex (3,5,7),true,(339751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[209, 0, 13, 38, 289, 46, 23],⟨areaIndex (0,1,7),true,(34883/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(34883/125000)⟩, ⟨areaIndex (3,5,7),true,(339751/1000000)⟩, ⟨areaIndex (3,4,7),true,(105639/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(107131/1000000)⟩, ⟨areaIndex (1,7,9),false,(89609/250000)⟩, ⟨areaIndex (2,8,9),false,(279711/500000)⟩,
   ⟨areaIndex (3,4,7),true,(10561/100000)⟩, ⟨areaIndex (2,5,7),false,(407183/1000000)⟩, ⟨areaIndex (1,5,7),false,(505401/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(76291/125000)⟩, ⟨areaIndex (0,2,7),false,(424851/1000000)⟩, ⟨areaIndex (0,1,7),false,(213573/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[210, 1, 14, 39, 240, 41],⟨areaIndex (5,7,9),false,(26479/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[211, 30, 262, 16, 268, 242],⟨areaIndex (2,4,8),false,(516293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[243, 50, 16, 265, 250, 287, 25],⟨areaIndex (0,3,7),false,(221229/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[244, 51, 17, 266, 250, 23],⟨areaIndex (0,4,7),false,(120331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[245, 52, 18, 267, 214, 262],⟨areaIndex (3,5,7),false,(24523/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[246, 53, 19, 268, 246],⟨areaIndex (4,5,7),false,(500437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[13, 260, 44, 267, 281, 250, 10],⟨areaIndex (1,8,9),false,(589969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[14, 261, 45, 268, 267, 38],⟨areaIndex (5,8,9),true,(203127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[13, 261, 209, 46, 24, 37, 49],⟨areaIndex (3,5,7),true,(172243/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[14, 262, 210, 47, 55, 37, 49],⟨areaIndex (4,5,7),true,(338439/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[288, 37],⟨areaIndex (0,1,3),true,(348177/500000)⟩⟩, .regular ⟨.polynomial 31,[36, 265],⟨areaIndex (2,4,5),true,(721109/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(721109/1000000)⟩, ⟨areaIndex (0,1,3),true,(348177/500000)⟩, ⟨areaIndex (4,5,7),true,(338439/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(172243/500000)⟩, ⟨areaIndex (5,8,9),true,(203127/1000000)⟩, ⟨areaIndex (1,8,9),false,(589969/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(500437/1000000)⟩, ⟨areaIndex (3,5,7),false,(24523/50000)⟩, ⟨areaIndex (0,4,7),false,(120331/250000)⟩,
   ⟨areaIndex (0,3,7),false,(221229/500000)⟩, ⟨areaIndex (2,4,8),false,(516293/1000000)⟩, ⟨areaIndex (5,7,9),false,(26479/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 49,[284, 29, 3],⟨areaIndex (1,3,5),true,(745267/1000000)⟩⟩, .regular ⟨.polynomial 50,[52, 27, 4],⟨areaIndex (2,3,5),true,(745281/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[304, 274, 27, 289, 260],⟨areaIndex (1,2,5),true,(4779/40000)⟩⟩, .regular ⟨.polynomial 7,[282, 275, 280, 3, 225],⟨areaIndex (2,4,9),true,(85737/500000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 273, 281, 274, 28],⟨areaIndex (3,5,9),true,(278919/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 274, 1, 275, 29],⟨areaIndex (4,5,9),true,(148493/500000)⟩⟩,
   .regular ⟨.polynomial 61,[39, 32, 36, 57, 13],⟨areaIndex (0,2,7),true,(125959/500000)⟩⟩, .regular ⟨.polynomial 51,[282, 10, 33, 21, 13],⟨areaIndex (2,3,7),true,(122933/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[34, 273, 221, 274, 19],⟨areaIndex (2,7,8),true,(9407/100000)⟩⟩, .regular ⟨.polynomial 38,[57, 275, 299, 51, 260],⟨areaIndex (0,5,8),true,(36447/250000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 300, 39, 305, 294, 0, 17],⟨areaIndex (0,1,8),true,(5683/25000)⟩⟩, .regular ⟨.polynomial 40,[290, 1, 281, 57, 11, 306, 233],⟨areaIndex (0,4,8),true,(117837/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(117837/1000000)⟩, ⟨areaIndex (0,1,8),true,(5683/25000)⟩, ⟨areaIndex (0,5,8),true,(36447/250000)⟩,
   ⟨areaIndex (2,7,8),true,(9407/100000)⟩, ⟨areaIndex (2,3,7),true,(122933/1000000)⟩, ⟨areaIndex (0,2,7),true,(125959/500000)⟩,
   ⟨areaIndex (4,5,9),true,(148493/500000)⟩, ⟨areaIndex (3,5,9),true,(278919/1000000)⟩, ⟨areaIndex (2,4,9),true,(85737/500000)⟩,
   ⟨areaIndex (1,2,5),true,(4779/40000)⟩, ⟨areaIndex (2,3,5),true,(745281/1000000)⟩, ⟨areaIndex (1,3,5),true,(745267/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 58,[10, 302, 38, 307, 4, 2, 19],⟨areaIndex (0,2,8),true,(230781/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 301, 285, 297, 290, 42, 235],⟨areaIndex (1,7,9),true,(131317/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[280, 10, 279, 14, 18, 289, 24],⟨areaIndex (5,7,9),true,(19737/100000)⟩⟩, .regular ⟨.polynomial 20,[317, 56, 261, 5, 16, 288, 275],⟨areaIndex (1,5,8),true,(59491/500000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 282, 300, 6, 49, 0, 39],⟨areaIndex (3,5,8),true,(53319/200000)⟩⟩, .regular ⟨.polynomial 43,[315, 283, 292, 7, 48, 290, 39],⟨areaIndex (4,5,8),true,(256371/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[320, 56, 264, 308, 19, 9, 278],⟨areaIndex (1,7,8),true,(24387/250000)⟩⟩, .regular ⟨.polynomial 44,[17, 284, 14, 10, 296, 285, 271],⟨areaIndex (3,7,8),true,(114463/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 285, 14, 11, 16, 286, 272],⟨areaIndex (4,7,8),true,(60939/500000)⟩⟩, .regular ⟨.polynomial 59,[33, 51, 41],⟨areaIndex (0,1,5),true,(103593/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[31, 52, 25],⟨areaIndex (0,3,5),true,(115979/500000)⟩⟩, .regular ⟨.polynomial 56,[56, 44, 30],⟨areaIndex (0,3,5),false,(801953/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(801953/1000000)⟩, ⟨areaIndex (0,3,5),true,(115979/500000)⟩, ⟨areaIndex (0,1,5),true,(103593/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(60939/500000)⟩, ⟨areaIndex (3,7,8),true,(114463/1000000)⟩, ⟨areaIndex (1,7,8),true,(24387/250000)⟩,
   ⟨areaIndex (4,5,8),true,(256371/1000000)⟩, ⟨areaIndex (3,5,8),true,(53319/200000)⟩, ⟨areaIndex (1,5,8),true,(59491/500000)⟩,
   ⟨areaIndex (5,7,9),true,(19737/100000)⟩, ⟨areaIndex (1,7,9),true,(131317/1000000)⟩, ⟨areaIndex (0,2,8),true,(230781/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 45,[319, 314, 4],⟨areaIndex (0,3,7),true,(300463/1000000)⟩⟩, .regular ⟨.polynomial 54,[33, 55, 27],⟨areaIndex (0,4,5),true,(37409/200000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 316, 5],⟨areaIndex (0,4,7),true,(66543/200000)⟩⟩, .regular ⟨.polynomial 47,[17, 317, 293],⟨areaIndex (0,5,7),true,(82947/250000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 9, 294],⟨areaIndex (1,5,7),true,(30953/100000)⟩⟩, .regular ⟨.polynomial 55,[21, 55, 32],⟨areaIndex (2,3,5),true,(46657/62500)⟩⟩,
   .regular ⟨.polynomial 26,[22, 21, 10],⟨areaIndex (2,3,8),true,(165733/500000)⟩⟩, .regular ⟨.polynomial 60,[304, 22, 297],⟨areaIndex (2,5,7),true,(28007/100000)⟩⟩,
   .support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [4, 51] ⟨areaIndex (0,2,5),true,(99863/500000)⟩, .regular ⟨.polynomial 30,[33],⟨areaIndex (2,3,4),false,(278891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[298, 318, 9, 46, 298],⟨areaIndex (0,1,7),false,(212759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[299, 319, 10, 47, 337, 295],⟨areaIndex (0,2,7),false,(211459/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(211459/500000)⟩, ⟨areaIndex (0,1,7),false,(212759/500000)⟩, ⟨areaIndex (2,3,4),false,(278891/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(99863/500000)⟩, ⟨areaIndex (2,5,7),true,(28007/100000)⟩, ⟨areaIndex (2,3,8),true,(165733/500000)⟩,
   ⟨areaIndex (2,3,5),true,(46657/62500)⟩, ⟨areaIndex (1,5,7),true,(30953/100000)⟩, ⟨areaIndex (0,5,7),true,(82947/250000)⟩,
   ⟨areaIndex (0,4,7),true,(66543/200000)⟩, ⟨areaIndex (0,4,5),true,(37409/200000)⟩, ⟨areaIndex (0,3,7),true,(300463/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[300, 320, 11, 48, 298, 12],⟨areaIndex (0,5,7),false,(24273/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[301, 321, 12, 49, 15, 294],⟨areaIndex (1,5,7),false,(502693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[302, 322, 13, 50, 5, 35, 260],⟨areaIndex (2,5,7),false,(202369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[299, 8, 334, 26, 297, 293],⟨areaIndex (2,8,9),false,(279379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,9, true⟩,[298, 253, 329, 33, 301, 327],⟨areaIndex (1,7,9),false,(355547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 307, 22, 25, 327, 311, 55],⟨areaIndex (3,4,8),true,(3351/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[47, 307, 28, 23, 328, 0, 311],⟨areaIndex (3,4,7),true,(21149/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[265, 46, 11, 35, 345, 44, 21],⟨areaIndex (0,1,7),true,(280743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[266, 47, 12, 36, 296, 39],⟨areaIndex (5,7,9),false,(419713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[267, 28, 318, 14, 324, 298],⟨areaIndex (2,4,8),false,(513531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[299, 48, 14, 321, 306, 343, 23],⟨areaIndex (0,3,7),false,(440177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[300, 49, 15, 322, 306, 21],⟨areaIndex (0,4,7),false,(119881/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(119881/250000)⟩, ⟨areaIndex (0,3,7),false,(440177/1000000)⟩, ⟨areaIndex (2,4,8),false,(513531/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(419713/1000000)⟩, ⟨areaIndex (0,1,7),true,(280743/1000000)⟩, ⟨areaIndex (3,4,7),true,(21149/200000)⟩,
   ⟨areaIndex (3,4,8),true,(3351/31250)⟩, ⟨areaIndex (1,7,9),false,(355547/1000000)⟩, ⟨areaIndex (2,8,9),false,(279379/500000)⟩,
   ⟨areaIndex (2,5,7),false,(202369/500000)⟩, ⟨areaIndex (1,5,7),false,(502693/1000000)⟩, ⟨areaIndex (0,5,7),false,(24273/40000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[301, 50, 16, 323, 270, 318],⟨areaIndex (3,5,7),false,(24467/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[302, 51, 17, 324, 302],⟨areaIndex (4,5,7),false,(24973/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[11, 316, 41, 323, 337, 306, 9],⟨areaIndex (1,8,9),false,(293491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 317, 42, 324, 323, 36],⟨areaIndex (5,8,9),true,(204817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[12, 317, 265, 43, 22, 35, 47],⟨areaIndex (3,5,7),true,(348547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[13, 318, 266, 44, 53, 35, 47],⟨areaIndex (4,5,7),true,(4257/12500)⟩⟩,
   .regular ⟨.polynomial 0,[344, 35],⟨areaIndex (0,1,3),true,(348699/500000)⟩⟩, .regular ⟨.polynomial 31,[34, 321],⟨areaIndex (2,4,5),true,(11277/15625)⟩⟩,
   .regular ⟨.polynomial 49,[340, 27, 3],⟨areaIndex (1,3,5),true,(751077/1000000)⟩⟩, .regular ⟨.polynomial 50,[49, 25, 4],⟨areaIndex (2,3,5),true,(15031/20000)⟩⟩,
   .regular ⟨.polynomial 6,[360, 330, 25, 345, 316],⟨areaIndex (1,2,5),true,(29941/250000)⟩⟩, .regular ⟨.polynomial 7,[338, 331, 336, 3, 281],⟨areaIndex (2,4,9),true,(171537/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(171537/1000000)⟩, ⟨areaIndex (1,2,5),true,(29941/250000)⟩, ⟨areaIndex (2,3,5),true,(15031/20000)⟩,
   ⟨areaIndex (1,3,5),true,(751077/1000000)⟩, ⟨areaIndex (2,4,5),true,(11277/15625)⟩, ⟨areaIndex (0,1,3),true,(348699/500000)⟩,
   ⟨areaIndex (4,5,7),true,(4257/12500)⟩, ⟨areaIndex (3,5,7),true,(348547/1000000)⟩, ⟨areaIndex (5,8,9),true,(204817/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(293491/500000)⟩, ⟨areaIndex (4,5,7),false,(24973/50000)⟩, ⟨areaIndex (3,5,7),false,(24467/50000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 35,[2, 329, 337, 330, 26],⟨areaIndex (3,5,9),true,(140813/500000)⟩⟩, .regular ⟨.polynomial 36,[5, 330, 1, 331, 27],⟨areaIndex (4,5,9),true,(297871/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[37, 30, 34, 54, 13],⟨areaIndex (0,2,7),true,(6383/25000)⟩⟩, .regular ⟨.polynomial 51,[338, 10, 31, 20, 13],⟨areaIndex (2,3,7),true,(24839/200000)⟩⟩,
   .regular ⟨.polynomial 57,[32, 329, 277, 330, 19],⟨areaIndex (2,7,8),true,(23793/250000)⟩⟩, .regular ⟨.polynomial 38,[54, 331, 355, 49, 316],⟨areaIndex (0,5,8),true,(146971/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 356, 37, 361, 350, 0, 17],⟨areaIndex (0,1,8),true,(114751/500000)⟩⟩, .regular ⟨.polynomial 40,[346, 1, 337, 54, 11, 362, 289],⟨areaIndex (0,4,8),true,(118321/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 358, 36, 363, 4, 2, 19],⟨areaIndex (0,2,8),true,(116681/500000)⟩⟩, .regular ⟨.polynomial 41,[8, 357, 341, 353, 346, 40, 291],⟨areaIndex (1,7,9),true,(65887/500000)⟩⟩,
   .regular ⟨.polynomial 42,[336, 10, 335, 14, 18, 345, 24],⟨areaIndex (5,7,9),true,(198861/1000000)⟩⟩, .regular ⟨.polynomial 20,[373, 54, 317, 5, 16, 344, 331],⟨areaIndex (1,5,8),true,(59769/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(59769/500000)⟩, ⟨areaIndex (5,7,9),true,(198861/1000000)⟩, ⟨areaIndex (1,7,9),true,(65887/500000)⟩,
   ⟨areaIndex (0,2,8),true,(116681/500000)⟩, ⟨areaIndex (0,4,8),true,(118321/1000000)⟩, ⟨areaIndex (0,1,8),true,(114751/500000)⟩,
   ⟨areaIndex (0,5,8),true,(146971/1000000)⟩, ⟨areaIndex (2,7,8),true,(23793/250000)⟩, ⟨areaIndex (2,3,7),true,(24839/200000)⟩,
   ⟨areaIndex (0,2,7),true,(6383/25000)⟩, ⟨areaIndex (4,5,9),true,(297871/1000000)⟩, ⟨areaIndex (3,5,9),true,(140813/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 21,[17, 338, 356, 6, 47, 0, 37],⟨areaIndex (3,5,8),true,(268949/1000000)⟩⟩, .regular ⟨.polynomial 43,[371, 339, 348, 7, 46, 346, 37],⟨areaIndex (4,5,8),true,(129047/500000)⟩⟩,
   .regular ⟨.polynomial 22,[376, 54, 320, 364, 19, 9, 334],⟨areaIndex (1,7,8),true,(19741/200000)⟩⟩, .regular ⟨.polynomial 44,[17, 340, 14, 10, 352, 341, 327],⟨areaIndex (3,7,8),true,(28931/250000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 341, 14, 11, 16, 342, 328],⟨areaIndex (4,7,8),true,(153/1250)⟩⟩, .regular ⟨.polynomial 62,[341, 10, 372],⟨areaIndex (1,3,8),false,(496479/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[34, 50, 40],⟨areaIndex (0,1,5),true,(54919/500000)⟩⟩, .regular ⟨.polynomial 53,[32, 51, 26],⟨areaIndex (0,3,5),true,(120079/500000)⟩⟩,
   .regular ⟨.polynomial 56,[55, 43, 31],⟨areaIndex (0,3,5),false,(397851/500000)⟩⟩, .regular ⟨.polynomial 45,[376, 371, 5],⟨areaIndex (0,3,7),true,(75431/250000)⟩⟩,
   .regular ⟨.polynomial 54,[34, 54, 28],⟨areaIndex (0,4,5),true,(24103/125000)⟩⟩, .regular ⟨.polynomial 46,[15, 373, 6],⟨areaIndex (0,4,7),true,(333721/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(333721/1000000)⟩, ⟨areaIndex (0,4,5),true,(24103/125000)⟩, ⟨areaIndex (0,3,7),true,(75431/250000)⟩,
   ⟨areaIndex (0,3,5),false,(397851/500000)⟩, ⟨areaIndex (0,3,5),true,(120079/500000)⟩, ⟨areaIndex (0,1,5),true,(54919/500000)⟩,
   ⟨areaIndex (1,3,8),false,(496479/1000000)⟩, ⟨areaIndex (4,7,8),true,(153/1250)⟩, ⟨areaIndex (3,7,8),true,(28931/250000)⟩,
   ⟨areaIndex (1,7,8),true,(19741/200000)⟩, ⟨areaIndex (4,5,8),true,(129047/500000)⟩, ⟨areaIndex (3,5,8),true,(268949/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 47,[18, 374, 350],⟨areaIndex (0,5,7),true,(332971/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 10, 351],⟨areaIndex (1,5,7),true,(311243/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 54, 33],⟨areaIndex (2,3,5),true,(188203/250000)⟩⟩, .regular ⟨.polynomial 26,[23, 22, 11],⟨areaIndex (2,3,8),true,(335091/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[361, 23, 354],⟨areaIndex (2,5,7),true,(70293/250000)⟩⟩, .support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [4, 50] ⟨areaIndex (0,2,5),true,(100617/500000)⟩,
   .regular ⟨.polynomial 30,[34],⟨areaIndex (2,3,4),false,(4348/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[355, 375, 9, 47, 355],⟨areaIndex (0,1,7),false,(424257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[356, 376, 10, 48, 394, 352],⟨areaIndex (0,2,7),false,(21071/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[357, 377, 11, 49, 355, 12],⟨areaIndex (0,5,7),false,(12063/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[358, 378, 12, 50, 15, 351],⟨areaIndex (1,5,7),false,(500459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[359, 379, 13, 51, 5, 36, 317],⟨areaIndex (2,5,7),false,(1259/3125)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(1259/3125)⟩, ⟨areaIndex (1,5,7),false,(500459/1000000)⟩, ⟨areaIndex (0,5,7),false,(12063/20000)⟩,
   ⟨areaIndex (0,2,7),false,(21071/50000)⟩, ⟨areaIndex (0,1,7),false,(424257/1000000)⟩, ⟨areaIndex (2,3,4),false,(4348/15625)⟩,
   ⟨areaIndex (0,2,5),true,(100617/500000)⟩, ⟨areaIndex (2,5,7),true,(70293/250000)⟩, ⟨areaIndex (2,3,8),true,(335091/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(188203/250000)⟩, ⟨areaIndex (1,5,7),true,(311243/1000000)⟩, ⟨areaIndex (0,5,7),true,(332971/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[356, 8, 391, 27, 354, 350],⟨areaIndex (2,8,9),false,(279033/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,9, true⟩,[355, 310, 386, 34, 358, 384],⟨areaIndex (1,7,9),false,(351961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 364, 23, 26, 384, 368, 55],⟨areaIndex (3,4,8),true,(53667/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[48, 364, 29, 24, 385, 0, 368],⟨areaIndex (3,4,7),true,(26461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[322, 47, 11, 36, 402, 45, 21],⟨areaIndex (0,1,7),true,(28267/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[323, 48, 12, 37, 353, 40],⟨areaIndex (5,7,9),false,(208081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[355, 48, 13, 377, 362, 399, 22],⟨areaIndex (0,3,7),false,(10951/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[356, 49, 14, 378, 362, 20],⟨areaIndex (0,4,7),false,(238903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[357, 50, 15, 379, 326, 374],⟨areaIndex (3,5,7),false,(488077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[358, 51, 16, 380, 358],⟨areaIndex (4,5,7),false,(249179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[10, 372, 41, 379, 393, 362, 8],⟨areaIndex (1,8,9),false,(584367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 373, 42, 380, 379, 36],⟨areaIndex (5,8,9),true,(103053/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(103053/500000)⟩, ⟨areaIndex (1,8,9),false,(584367/1000000)⟩, ⟨areaIndex (4,5,7),false,(249179/500000)⟩,
   ⟨areaIndex (3,5,7),false,(488077/1000000)⟩, ⟨areaIndex (0,4,7),false,(238903/500000)⟩, ⟨areaIndex (0,3,7),false,(10951/25000)⟩,
   ⟨areaIndex (5,7,9),false,(208081/500000)⟩, ⟨areaIndex (0,1,7),true,(28267/100000)⟩, ⟨areaIndex (3,4,7),true,(26461/250000)⟩,
   ⟨areaIndex (3,4,8),true,(53667/500000)⟩, ⟨areaIndex (1,7,9),false,(351961/1000000)⟩, ⟨areaIndex (2,8,9),false,(279033/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[11, 373, 321, 43, 21, 35, 47],⟨areaIndex (3,5,7),true,(70349/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[12, 374, 322, 44, 53, 35, 47],⟨areaIndex (4,5,7),true,(17107/50000)⟩⟩,
   .regular ⟨.polynomial 0,[400, 35],⟨areaIndex (0,1,3),true,(139711/200000)⟩⟩, .regular ⟨.polynomial 63,[401, 46],⟨areaIndex (0,2,3),true,(347511/500000)⟩⟩,
   .regular ⟨.polynomial 64,[402, 47],⟨areaIndex (0,2,4),true,(347511/500000)⟩⟩, .regular ⟨.polynomial 31,[36, 379],⟨areaIndex (2,4,5),true,(2889/4000)⟩⟩,
   .regular ⟨.polynomial 49,[398, 28, 5],⟨areaIndex (1,3,5),true,(188997/250000)⟩⟩, .regular ⟨.polynomial 50,[51, 26, 6],⟨areaIndex (2,3,5),true,(94639/125000)⟩⟩,
   .regular ⟨.polynomial 5,[418, 393, 4, 403, 374],⟨areaIndex (1,2,3),true,(105599/1000000)⟩⟩, .regular ⟨.polynomial 6,[419, 389, 27, 404, 375],⟨areaIndex (1,2,5),true,(59983/500000)⟩⟩,
   .regular ⟨.polynomial 7,[397, 390, 395, 4, 340],⟨areaIndex (2,4,9),true,(171591/1000000)⟩⟩, .regular ⟨.polynomial 65,[2, 58, 4, 396, 341],⟨areaIndex (1,3,9),true,(3447/31250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(3447/31250)⟩, ⟨areaIndex (2,4,9),true,(171591/1000000)⟩, ⟨areaIndex (1,2,5),true,(59983/500000)⟩,
   ⟨areaIndex (1,2,3),true,(105599/1000000)⟩, ⟨areaIndex (2,3,5),true,(94639/125000)⟩, ⟨areaIndex (1,3,5),true,(188997/250000)⟩,
   ⟨areaIndex (2,4,5),true,(2889/4000)⟩, ⟨areaIndex (0,2,4),true,(347511/500000)⟩, ⟨areaIndex (0,2,3),true,(347511/500000)⟩,
   ⟨areaIndex (0,1,3),true,(139711/200000)⟩, ⟨areaIndex (4,5,7),true,(17107/50000)⟩, ⟨areaIndex (3,5,7),true,(70349/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 35,[4, 389, 397, 390, 29],⟨areaIndex (3,5,9),true,(17757/62500)⟩⟩, .regular ⟨.polynomial 36,[7, 390, 2, 391, 30],⟨areaIndex (4,5,9),true,(149363/500000)⟩⟩,
   .regular ⟨.polynomial 61,[40, 33, 37, 58, 17],⟨areaIndex (0,2,7),true,(16159/62500)⟩⟩, .regular ⟨.polynomial 51,[398, 14, 34, 23, 17],⟨areaIndex (2,3,7),true,(31339/250000)⟩⟩,
   .regular ⟨.polynomial 57,[35, 389, 337, 390, 22],⟨areaIndex (2,7,8),true,(9623/100000)⟩⟩, .regular ⟨.polynomial 38,[58, 391, 415, 53, 376],⟨areaIndex (0,5,8),true,(148133/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 416, 40, 421, 410, 0, 21],⟨areaIndex (0,1,8),true,(231579/1000000)⟩⟩, .regular ⟨.polynomial 40,[406, 1, 397, 58, 13, 422, 349],⟨areaIndex (0,4,8),true,(118803/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 418, 39, 423, 4, 2, 23],⟨areaIndex (0,2,8),true,(58971/250000)⟩⟩, .regular ⟨.polynomial 66,[395, 9, 394, 14, 21, 413, 51],⟨areaIndex (5,7,9),true,(2511/12500)⟩⟩,
   .regular ⟨.polynomial 41,[9, 418, 402, 414, 407, 44, 352],⟨areaIndex (1,7,9),true,(26441/200000)⟩⟩, .regular ⟨.polynomial 20,[433, 58, 14, 5, 20, 404, 391],⟨areaIndex (1,5,8),true,(120071/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(120071/1000000)⟩, ⟨areaIndex (1,7,9),true,(26441/200000)⟩, ⟨areaIndex (5,7,9),true,(2511/12500)⟩,
   ⟨areaIndex (0,2,8),true,(58971/250000)⟩, ⟨areaIndex (0,4,8),true,(118803/1000000)⟩, ⟨areaIndex (0,1,8),true,(231579/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(148133/1000000)⟩, ⟨areaIndex (2,7,8),true,(9623/100000)⟩, ⟨areaIndex (2,3,7),true,(31339/250000)⟩,
   ⟨areaIndex (0,2,7),true,(16159/62500)⟩, ⟨areaIndex (4,5,9),true,(149363/500000)⟩, ⟨areaIndex (3,5,9),true,(17757/62500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 21,[21, 398, 416, 6, 50, 0, 40],⟨areaIndex (3,5,8),true,(16937/62500)⟩⟩, .regular ⟨.polynomial 43,[20, 399, 408, 7, 49, 406, 40],⟨areaIndex (4,5,8),true,(51943/200000)⟩⟩,
   .regular ⟨.polynomial 22,[436, 58, 17, 424, 23, 9, 394],⟨areaIndex (1,7,8),true,(49909/500000)⟩⟩, .regular ⟨.polynomial 44,[19, 400, 14, 10, 412, 401, 387],⟨areaIndex (3,7,8),true,(116883/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 401, 14, 11, 17, 402, 388],⟨areaIndex (4,7,8),true,(24579/200000)⟩⟩, .regular ⟨.polynomial 62,[401, 10, 432],⟨areaIndex (1,3,8),false,(247201/500000)⟩⟩,
   .regular ⟨.polynomial 59,[37, 53, 43],⟨areaIndex (0,1,5),true,(57591/500000)⟩⟩, .regular ⟨.polynomial 53,[36, 54, 30],⟨areaIndex (0,3,5),true,(61669/250000)⟩⟩,
   .regular ⟨.polynomial 56,[58, 46, 35],⟨areaIndex (0,3,5),false,(789503/1000000)⟩⟩, .regular ⟨.polynomial 45,[436, 431, 5],⟨areaIndex (0,3,7),true,(302883/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[38, 57, 32],⟨areaIndex (0,4,5),true,(39461/200000)⟩⟩, .regular ⟨.polynomial 46,[15, 433, 6],⟨areaIndex (0,4,7),true,(167349/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(167349/500000)⟩, ⟨areaIndex (0,4,5),true,(39461/200000)⟩, ⟨areaIndex (0,3,7),true,(302883/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(789503/1000000)⟩, ⟨areaIndex (0,3,5),true,(61669/250000)⟩, ⟨areaIndex (0,1,5),true,(57591/500000)⟩,
   ⟨areaIndex (1,3,8),false,(247201/500000)⟩, ⟨areaIndex (4,7,8),true,(24579/200000)⟩, ⟨areaIndex (3,7,8),true,(116883/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(49909/500000)⟩, ⟨areaIndex (4,5,8),true,(51943/200000)⟩, ⟨areaIndex (3,5,8),true,(16937/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 47,[18, 434, 410],⟨areaIndex (0,5,7),true,(334133/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 10, 411],⟨areaIndex (1,5,7),true,(312889/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 57, 37],⟨areaIndex (2,3,5),true,(758273/1000000)⟩⟩, .regular ⟨.polynomial 26,[23, 22, 11],⟨areaIndex (2,3,8),true,(338469/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[421, 23, 414],⟨areaIndex (2,5,7),true,(28223/100000)⟩⟩, .support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [4, 53] ⟨areaIndex (0,2,5),true,(12659/62500)⟩,
   .regular ⟨.polynomial 30,[36],⟨areaIndex (2,3,4),false,(1111/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[415, 435, 9, 50, 415],⟨areaIndex (0,1,7),false,(211549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[416, 436, 10, 51, 454, 412],⟨areaIndex (0,2,7),false,(105011/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[417, 437, 11, 52, 415, 12],⟨areaIndex (0,5,7),false,(119911/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[418, 438, 12, 53, 15, 411],⟨areaIndex (1,5,7),false,(498451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[419, 439, 13, 54, 5, 37, 377],⟨areaIndex (2,5,7),false,(401203/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(401203/1000000)⟩, ⟨areaIndex (1,5,7),false,(498451/1000000)⟩, ⟨areaIndex (0,5,7),false,(119911/200000)⟩,
   ⟨areaIndex (0,2,7),false,(105011/250000)⟩, ⟨areaIndex (0,1,7),false,(211549/500000)⟩, ⟨areaIndex (2,3,4),false,(1111/4000)⟩,
   ⟨areaIndex (0,2,5),true,(12659/62500)⟩, ⟨areaIndex (2,5,7),true,(28223/100000)⟩, ⟨areaIndex (2,3,8),true,(338469/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(758273/1000000)⟩, ⟨areaIndex (1,5,7),true,(312889/1000000)⟩, ⟨areaIndex (0,5,7),true,(334133/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[416, 8, 451, 27, 414, 410],⟨areaIndex (2,8,9),false,(55739/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,9, true⟩,[415, 370, 446, 34, 418, 444],⟨areaIndex (1,7,9),false,(174281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 424, 23, 26, 444, 428, 58],⟨areaIndex (3,4,8),true,(10743/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[52, 424, 28, 24, 445, 0, 428],⟨areaIndex (3,4,7),true,(52967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[382, 51, 11, 36, 462, 49, 21],⟨areaIndex (0,1,7),true,(56899/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[383, 52, 12, 37, 413, 40],⟨areaIndex (5,7,9),false,(412833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[415, 52, 13, 437, 422, 459, 22],⟨areaIndex (0,3,7),false,(109033/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[416, 53, 14, 438, 422, 20],⟨areaIndex (0,4,7),false,(47627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[417, 54, 15, 439, 386, 434],⟨areaIndex (3,5,7),false,(97373/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[418, 55, 16, 440, 418],⟨areaIndex (4,5,7),false,(4973/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[10, 432, 41, 439, 453, 422, 8],⟨areaIndex (1,8,9),false,(145487/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 433, 42, 440, 439, 37],⟨areaIndex (5,8,9),true,(41487/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(41487/200000)⟩, ⟨areaIndex (1,8,9),false,(145487/250000)⟩, ⟨areaIndex (4,5,7),false,(4973/10000)⟩,
   ⟨areaIndex (3,5,7),false,(97373/200000)⟩, ⟨areaIndex (0,4,7),false,(47627/100000)⟩, ⟨areaIndex (0,3,7),false,(109033/250000)⟩,
   ⟨areaIndex (5,7,9),false,(412833/1000000)⟩, ⟨areaIndex (0,1,7),true,(56899/200000)⟩, ⟨areaIndex (3,4,7),true,(52967/500000)⟩,
   ⟨areaIndex (3,4,8),true,(10743/100000)⟩, ⟨areaIndex (1,7,9),false,(174281/500000)⟩, ⟨areaIndex (2,8,9),false,(55739/100000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[11, 433, 381, 43, 21, 35, 47],⟨areaIndex (3,5,7),true,(354559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[12, 434, 382, 44, 55, 35, 47],⟨areaIndex (4,5,7),true,(343623/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[460, 35],⟨areaIndex (0,1,3),true,(174917/250000)⟩⟩, .regular ⟨.polynomial 63,[461, 46],⟨areaIndex (0,2,3),true,(8701/12500)⟩⟩,
   .regular ⟨.polynomial 64,[462, 47],⟨areaIndex (0,2,4),true,(8701/12500)⟩⟩, .regular ⟨.polynomial 31,[36, 439],⟨areaIndex (2,4,5),true,(144549/200000)⟩⟩,
   .regular ⟨.polynomial 49,[458, 28, 5],⟨areaIndex (1,3,5),true,(11882/15625)⟩⟩, .regular ⟨.polynomial 50,[51, 26, 6],⟨areaIndex (2,3,5),true,(152429/200000)⟩⟩,
   .regular ⟨.polynomial 50,[398, 27, 7],⟨areaIndex (2,3,7),false,(270211/1000000)⟩⟩, .regular ⟨.polynomial 5,[479, 454, 5, 464, 435],⟨areaIndex (1,2,3),true,(105741/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[480, 450, 28, 465, 436],⟨areaIndex (1,2,5),true,(60071/500000)⟩⟩, .regular ⟨.polynomial 7,[458, 451, 456, 5, 401],⟨areaIndex (2,4,9),true,(85821/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(85821/500000)⟩, ⟨areaIndex (1,2,5),true,(60071/500000)⟩, ⟨areaIndex (1,2,3),true,(105741/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(270211/1000000)⟩, ⟨areaIndex (2,3,5),true,(152429/200000)⟩, ⟨areaIndex (1,3,5),true,(11882/15625)⟩,
   ⟨areaIndex (2,4,5),true,(144549/200000)⟩, ⟨areaIndex (0,2,4),true,(8701/12500)⟩, ⟨areaIndex (0,2,3),true,(8701/12500)⟩,
   ⟨areaIndex (0,1,3),true,(174917/250000)⟩, ⟨areaIndex (4,5,7),true,(343623/1000000)⟩, ⟨areaIndex (3,5,7),true,(354559/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 65,[2, 59, 5, 457, 402],⟨areaIndex (1,3,9),true,(22219/200000)⟩⟩, .regular ⟨.polynomial 35,[5, 450, 458, 451, 30],⟨areaIndex (3,5,9),true,(286331/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 451, 2, 452, 31],⟨areaIndex (4,5,9),true,(29947/100000)⟩⟩, .regular ⟨.polynomial 67,[31, 6, 60, 467, 41],⟨areaIndex (1,2,7),false,(298073/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[42, 35, 39, 60, 19],⟨areaIndex (0,2,7),true,(32701/125000)⟩⟩, .regular ⟨.polynomial 51,[460, 16, 36, 25, 19],⟨areaIndex (2,3,7),true,(63213/500000)⟩⟩,
   .regular ⟨.polynomial 57,[37, 451, 399, 452, 24],⟨areaIndex (2,7,8),true,(19449/200000)⟩⟩, .regular ⟨.polynomial 38,[60, 453, 477, 55, 438],⟨areaIndex (0,5,8),true,(149241/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 478, 42, 483, 472, 0, 23],⟨areaIndex (0,1,8),true,(116767/500000)⟩⟩, .regular ⟨.polynomial 40,[468, 1, 459, 60, 15, 484, 411],⟨areaIndex (0,4,8),true,(29817/250000)⟩⟩,
   .regular ⟨.polynomial 58,[14, 480, 41, 485, 4, 2, 25],⟨areaIndex (0,2,8),true,(29781/125000)⟩⟩, .regular ⟨.polynomial 66,[457, 10, 456, 16, 23, 475, 53],⟨areaIndex (5,7,9),true,(101481/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(101481/500000)⟩, ⟨areaIndex (0,2,8),true,(29781/125000)⟩, ⟨areaIndex (0,4,8),true,(29817/250000)⟩,
   ⟨areaIndex (0,1,8),true,(116767/500000)⟩, ⟨areaIndex (0,5,8),true,(149241/1000000)⟩, ⟨areaIndex (2,7,8),true,(19449/200000)⟩,
   ⟨areaIndex (2,3,7),true,(63213/500000)⟩, ⟨areaIndex (0,2,7),true,(32701/125000)⟩, ⟨areaIndex (1,2,7),false,(298073/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(29947/100000)⟩, ⟨areaIndex (3,5,9),true,(286331/1000000)⟩, ⟨areaIndex (1,3,9),true,(22219/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 41,[10, 480, 464, 476, 469, 46, 414],⟨areaIndex (1,7,9),true,(132601/1000000)⟩⟩, .regular ⟨.polynomial 68,[472, 1, 462, 44, 470, 23, 28],⟨areaIndex (2,4,9),true,(10793/62500)⟩⟩,
   .regular ⟨.polynomial 20,[496, 61, 16, 6, 23, 467, 454],⟨areaIndex (1,5,8),true,(60281/500000)⟩⟩, .regular ⟨.polynomial 21,[24, 461, 479, 7, 53, 0, 43],⟨areaIndex (3,5,8),true,(272903/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 462, 471, 8, 52, 469, 43],⟨areaIndex (4,5,8),true,(130631/500000)⟩⟩, .regular ⟨.polynomial 22,[499, 61, 19, 487, 26, 10, 457],⟨areaIndex (1,7,8),true,(20177/200000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 463, 16, 11, 475, 464, 450],⟨areaIndex (3,7,8),true,(117951/1000000)⟩⟩, .regular ⟨.polynomial 23,[25, 464, 16, 12, 5, 465, 451],⟨areaIndex (4,7,8),true,(12347/100000)⟩⟩,
   .regular ⟨.polynomial 69,[48, 15, 16],⟨areaIndex (0,1,2),false,(459563/1000000)⟩⟩, .regular ⟨.polynomial 62,[465, 12, 496],⟨areaIndex (1,3,8),false,(492447/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[41, 57, 47],⟨areaIndex (0,1,5),true,(120177/1000000)⟩⟩, .regular ⟨.polynomial 53,[40, 58, 34],⟨areaIndex (0,3,5),true,(3157/12500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(3157/12500)⟩, ⟨areaIndex (0,1,5),true,(120177/1000000)⟩, ⟨areaIndex (1,3,8),false,(492447/1000000)⟩,
   ⟨areaIndex (0,1,2),false,(459563/1000000)⟩, ⟨areaIndex (4,7,8),true,(12347/100000)⟩, ⟨areaIndex (3,7,8),true,(117951/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(20177/200000)⟩, ⟨areaIndex (4,5,8),true,(130631/500000)⟩, ⟨areaIndex (3,5,8),true,(272903/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(60281/500000)⟩, ⟨areaIndex (2,4,9),true,(10793/62500)⟩, ⟨areaIndex (1,7,9),true,(132601/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 56,[62, 50, 39],⟨areaIndex (0,3,5),false,(783537/1000000)⟩⟩, .regular ⟨.polynomial 45,[500, 495, 6],⟨areaIndex (0,3,7),true,(303951/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[42, 61, 36],⟨areaIndex (0,4,5),true,(100743/500000)⟩⟩, .regular ⟨.polynomial 46,[17, 497, 7],⟨areaIndex (0,4,7),true,(167869/500000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 498, 474],⟨areaIndex (0,5,7),true,(335241/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 11, 475],⟨areaIndex (1,5,7),true,(314447/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[24, 61, 41],⟨areaIndex (2,3,5),true,(152643/200000)⟩⟩, .regular ⟨.polynomial 26,[25, 24, 12],⟨areaIndex (2,3,8),true,(170811/500000)⟩⟩,
   .regular ⟨.polynomial 60,[485, 25, 478],⟨areaIndex (2,5,7),true,(56649/200000)⟩⟩, .support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [4, 57] ⟨areaIndex (0,2,5),true,(40753/200000)⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (3,4,5),false,(47357/200000)⟩⟩, .regular ⟨.polynomial 30,[41],⟨areaIndex (2,3,4),false,(55451/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(55451/200000)⟩, ⟨areaIndex (3,4,5),false,(47357/200000)⟩, ⟨areaIndex (0,2,5),true,(40753/200000)⟩,
   ⟨areaIndex (2,5,7),true,(56649/200000)⟩, ⟨areaIndex (2,3,8),true,(170811/500000)⟩, ⟨areaIndex (2,3,5),true,(152643/200000)⟩,
   ⟨areaIndex (1,5,7),true,(314447/1000000)⟩, ⟨areaIndex (0,5,7),true,(335241/1000000)⟩, ⟨areaIndex (0,4,7),true,(167869/500000)⟩,
   ⟨areaIndex (0,4,5),true,(100743/500000)⟩, ⟨areaIndex (0,3,7),true,(303951/1000000)⟩, ⟨areaIndex (0,3,5),false,(783537/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[480, 500, 10, 55, 518, 476],⟨areaIndex (0,2,7),false,(16751/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[481, 501, 11, 56, 479, 12],⟨areaIndex (0,5,7),false,(596127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[482, 502, 12, 57, 15, 475],⟨areaIndex (1,5,7),false,(31037/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[483, 503, 13, 58, 5, 40, 441],⟨areaIndex (2,5,7),false,(19983/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[480, 8, 515, 29, 478, 474],⟨areaIndex (2,8,9),false,(139189/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 487, 23, 26, 507, 491, 61],⟨areaIndex (3,4,8),true,(53759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[55, 487, 29, 24, 508, 0, 491],⟨areaIndex (3,4,7),true,(106017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[445, 54, 10, 37, 525, 52, 20],⟨areaIndex (0,1,7),true,(286243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[446, 55, 11, 38, 476, 42],⟨areaIndex (5,7,9),false,(409729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[478, 55, 12, 500, 484, 18],⟨areaIndex (0,4,7),false,(47481/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[479, 56, 13, 501, 10, 11],⟨areaIndex (3,4,7),false,(91469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[480, 57, 14, 502, 449, 497],⟨areaIndex (3,5,7),false,(242851/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(242851/500000)⟩, ⟨areaIndex (3,4,7),false,(91469/500000)⟩, ⟨areaIndex (0,4,7),false,(47481/100000)⟩,
   ⟨areaIndex (5,7,9),false,(409729/1000000)⟩, ⟨areaIndex (0,1,7),true,(286243/1000000)⟩, ⟨areaIndex (3,4,7),true,(106017/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(53759/500000)⟩, ⟨areaIndex (2,8,9),false,(139189/250000)⟩, ⟨areaIndex (2,5,7),false,(19983/50000)⟩,
   ⟨areaIndex (1,5,7),false,(31037/62500)⟩, ⟨areaIndex (0,5,7),false,(596127/1000000)⟩, ⟨areaIndex (0,2,7),false,(16751/40000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[481, 58, 15, 503, 481],⟨areaIndex (4,5,7),false,(99257/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[9, 495, 42, 502, 43, 1],⟨areaIndex (3,7,8),false,(1439/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 496, 43, 503, 502, 38],⟨areaIndex (5,8,9),true,(208721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[10, 496, 444, 44, 20, 35, 49],⟨areaIndex (3,5,7),true,(357149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[11, 497, 445, 45, 58, 35, 49],⟨areaIndex (4,5,7),true,(345021/1000000)⟩⟩, .regular ⟨.polynomial 0,[523, 35],⟨areaIndex (0,1,3),true,(140147/200000)⟩⟩,
   .regular ⟨.polynomial 63,[524, 47],⟨areaIndex (0,2,3),true,(139419/200000)⟩⟩, .regular ⟨.polynomial 64,[525, 48],⟨areaIndex (0,2,4),true,(139419/200000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 502],⟨areaIndex (2,4,5),true,(18083/25000)⟩⟩, .regular ⟨.polynomial 49,[521, 27, 5],⟨areaIndex (1,3,5),true,(191149/250000)⟩⟩,
   .regular ⟨.polynomial 50,[52, 25, 6],⟨areaIndex (2,3,5),true,(38341/50000)⟩⟩, .regular ⟨.polynomial 5,[541, 516, 4, 526, 497],⟨areaIndex (1,2,3),true,(105877/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(105877/1000000)⟩, ⟨areaIndex (2,3,5),true,(38341/50000)⟩, ⟨areaIndex (1,3,5),true,(191149/250000)⟩,
   ⟨areaIndex (2,4,5),true,(18083/25000)⟩, ⟨areaIndex (0,2,4),true,(139419/200000)⟩, ⟨areaIndex (0,2,3),true,(139419/200000)⟩,
   ⟨areaIndex (0,1,3),true,(140147/200000)⟩, ⟨areaIndex (4,5,7),true,(345021/1000000)⟩, ⟨areaIndex (3,5,7),true,(357149/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(208721/1000000)⟩, ⟨areaIndex (3,7,8),false,(1439/6250)⟩, ⟨areaIndex (4,5,7),false,(99257/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 70,[542, 46, 4, 527, 498],⟨areaIndex (1,2,4),true,(23311/200000)⟩⟩, .regular ⟨.polynomial 6,[543, 513, 27, 528, 499],⟨areaIndex (1,2,5),true,(24061/200000)⟩⟩,
   .regular ⟨.polynomial 71,[506, 15, 539, 526, 36],⟨areaIndex (1,3,4),false,(114023/250000)⟩⟩, .regular ⟨.polynomial 72,[8, 512, 540, 520, 27],⟨areaIndex (0,3,9),true,(137099/500000)⟩⟩,
   .regular ⟨.polynomial 65,[4, 62, 6, 521, 466],⟨areaIndex (1,3,9),true,(55911/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 514, 522, 515, 29],⟨areaIndex (3,5,9),true,(28841/100000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 0, 518, 516, 468],⟨areaIndex (4,5,9),true,(150581/500000)⟩⟩, .regular ⟨.polynomial 61,[41, 34, 38, 61, 19],⟨areaIndex (0,2,7),true,(52903/200000)⟩⟩,
   .regular ⟨.polynomial 51,[523, 16, 35, 25, 19],⟨areaIndex (2,3,7),true,(63717/500000)⟩⟩, .regular ⟨.polynomial 57,[36, 514, 462, 515, 24],⟨areaIndex (2,7,8),true,(24553/250000)⟩⟩,
   .regular ⟨.polynomial 38,[61, 516, 540, 55, 501],⟨areaIndex (0,5,8),true,(150279/1000000)⟩⟩, .regular ⟨.polynomial 73,[530, 48, 14, 17, 36, 50, 473],⟨areaIndex (0,1,4),true,(22787/50000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(22787/50000)⟩, ⟨areaIndex (0,5,8),true,(150279/1000000)⟩, ⟨areaIndex (2,7,8),true,(24553/250000)⟩,
   ⟨areaIndex (2,3,7),true,(63717/500000)⟩, ⟨areaIndex (0,2,7),true,(52903/200000)⟩, ⟨areaIndex (4,5,9),true,(150581/500000)⟩,
   ⟨areaIndex (3,5,9),true,(28841/100000)⟩, ⟨areaIndex (1,3,9),true,(55911/500000)⟩, ⟨areaIndex (0,3,9),true,(137099/500000)⟩,
   ⟨areaIndex (1,3,4),false,(114023/250000)⟩, ⟨areaIndex (1,2,5),true,(24061/200000)⟩, ⟨areaIndex (1,2,4),true,(23311/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 39,[14, 542, 42, 547, 536, 1, 24],⟨areaIndex (0,1,8),true,(29423/125000)⟩⟩, .regular ⟨.polynomial 40,[532, 2, 523, 62, 16, 548, 475],⟨areaIndex (0,4,8),true,(23943/200000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 544, 41, 549, 5, 3, 26],⟨areaIndex (0,2,8),true,(24049/100000)⟩⟩, .regular ⟨.polynomial 66,[521, 10, 520, 17, 24, 539, 53],⟨areaIndex (5,7,9),true,(204931/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 544, 528, 540, 533, 46, 478],⟨areaIndex (1,7,9),true,(66487/500000)⟩⟩, .regular ⟨.polynomial 68,[536, 1, 526, 44, 534, 24, 29],⟨areaIndex (2,4,9),true,(544/3125)⟩⟩,
   .regular ⟨.polynomial 43,[22, 524, 533, 7, 50, 531, 41],⟨areaIndex (4,5,8),true,(262741/1000000)⟩⟩, .regular ⟨.polynomial 22,[561, 60, 19, 549, 25, 9, 519],⟨areaIndex (1,7,8),true,(1019/10000)⟩⟩,
   .regular ⟨.polynomial 74,[56, 525, 14, 550, 16, 526, 30],⟨areaIndex (0,5,9),true,(329267/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 526, 15, 11, 538, 527, 513],⟨areaIndex (3,7,8),true,(118957/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 527, 15, 12, 4, 528, 514],⟨areaIndex (4,7,8),true,(31043/250000)⟩⟩, .regular ⟨.polynomial 59,[39, 54, 44],⟨areaIndex (0,1,5),true,(31223/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(31223/250000)⟩, ⟨areaIndex (4,7,8),true,(31043/250000)⟩, ⟨areaIndex (3,7,8),true,(118957/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(329267/1000000)⟩, ⟨areaIndex (1,7,8),true,(1019/10000)⟩, ⟨areaIndex (4,5,8),true,(262741/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(544/3125)⟩, ⟨areaIndex (1,7,9),true,(66487/500000)⟩, ⟨areaIndex (5,7,9),true,(204931/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(24049/100000)⟩, ⟨areaIndex (0,4,8),true,(23943/200000)⟩, ⟨areaIndex (0,1,8),true,(29423/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 75,[40, 553, 7],⟨areaIndex (0,1,9),true,(512217/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 554, 478],⟨areaIndex (0,2,9),true,(506963/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[60, 48, 38],⟨areaIndex (0,3,5),false,(388939/500000)⟩⟩, .regular ⟨.polynomial 45,[562, 557, 5],⟨areaIndex (0,3,7),true,(304957/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[42, 59, 35],⟨areaIndex (0,4,5),true,(51363/250000)⟩⟩, .regular ⟨.polynomial 47,[18, 559, 535],⟨areaIndex (0,5,7),true,(336279/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[554, 10, 8],⟨areaIndex (1,3,8),true,(313857/1000000)⟩⟩, .regular ⟨.polynomial 55,[22, 58, 39],⟨areaIndex (2,3,5),true,(191957/250000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 22, 10],⟨areaIndex (2,3,8),true,(344603/1000000)⟩⟩, .regular ⟨.polynomial 77,[548, 23, 10],⟨areaIndex (2,4,8),true,(39423/125000)⟩⟩,
   .regular ⟨.polynomial 60,[547, 24, 540],⟨areaIndex (2,5,7),true,(71053/250000)⟩⟩, .regular ⟨.polynomial 78,[25, 488, 540],⟨areaIndex (2,8,9),true,(17033/50000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(17033/50000)⟩, ⟨areaIndex (2,5,7),true,(71053/250000)⟩, ⟨areaIndex (2,4,8),true,(39423/125000)⟩,
   ⟨areaIndex (2,3,8),true,(344603/1000000)⟩, ⟨areaIndex (2,3,5),true,(191957/250000)⟩, ⟨areaIndex (1,3,8),true,(313857/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(336279/1000000)⟩, ⟨areaIndex (0,4,5),true,(51363/250000)⟩, ⟨areaIndex (0,3,7),true,(304957/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(388939/500000)⟩, ⟨areaIndex (0,2,9),true,(506963/1000000)⟩, ⟨areaIndex (0,1,9),true,(512217/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 79,[7],⟨areaIndex (0,2,5),true,(51363/250000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (3,4,5),false,(58043/250000)⟩⟩,
   .regular ⟨.polynomial 30,[41],⟨areaIndex (2,3,4),false,(6917/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[543, 563, 11, 55, 2, 37, 501],⟨areaIndex (2,5,7),false,(199073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[540, 7, 575, 25, 538, 534],⟨areaIndex (2,8,9),false,(111231/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[55, 18, 571, 27, 583, 40, 569],⟨areaIndex (1,2,8),true,(97613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[535, 49, 7, 557, 3, 4],⟨areaIndex (3,4,7),false,(181813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[536, 50, 8, 558, 505, 553],⟨areaIndex (3,5,7),false,(484593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[537, 51, 9, 559, 561, 553, 38],⟨areaIndex (3,7,9),true,(28457/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 551, 35, 558, 557, 29],⟨areaIndex (5,8,9),true,(104987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[5, 551, 499, 36, 49, 27, 39],⟨areaIndex (4,5,7),true,(346543/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(346543/1000000)⟩, ⟨areaIndex (5,8,9),true,(104987/500000)⟩, ⟨areaIndex (3,7,9),true,(28457/250000)⟩,
   ⟨areaIndex (3,5,7),false,(484593/1000000)⟩, ⟨areaIndex (3,4,7),false,(181813/1000000)⟩, ⟨areaIndex (1,2,8),true,(97613/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(111231/200000)⟩, ⟨areaIndex (2,5,7),false,(199073/500000)⟩, ⟨areaIndex (2,3,4),false,(6917/25000)⟩,
   ⟨areaIndex (3,4,5),false,(58043/250000)⟩, ⟨areaIndex (0,2,5),true,(51363/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(140147/200000)⟩, ⟨areaIndex (0,1,4),true,(22787/50000)⟩, ⟨areaIndex (0,1,5),true,(31223/250000)⟩,
   ⟨areaIndex (0,1,8),true,(29423/125000)⟩, ⟨areaIndex (0,1,9),true,(512217/1000000)⟩, ⟨areaIndex (0,2,4),true,(139419/200000)⟩,
   ⟨areaIndex (0,2,5),true,(51363/250000)⟩, ⟨areaIndex (0,2,8),true,(24049/100000)⟩, ⟨areaIndex (0,2,9),true,(506963/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(388939/500000)⟩, ⟨areaIndex (0,3,7),true,(304957/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(137099/500000)⟩, ⟨areaIndex (0,5,7),true,(336279/1000000)⟩, ⟨areaIndex (0,5,8),true,(150279/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(329267/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(97613/1000000)⟩, ⟨areaIndex (1,3,4),false,(114023/250000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(313857/1000000)⟩, ⟨areaIndex (1,7,9),true,(66487/500000)⟩,
   ⟨areaIndex (2,3,4),false,(6917/25000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(63717/500000)⟩,
   ⟨areaIndex (2,3,8),true,(344603/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(18083/25000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(39423/125000)⟩, ⟨areaIndex (2,5,7),true,(71053/250000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,7,9),true,(18681/125000)⟩,
   ⟨areaIndex (2,8,9),true,(17033/50000)⟩, ⟨areaIndex (3,4,7),false,(181813/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),false,(484593/1000000)⟩, ⟨areaIndex (3,7,9),true,(28457/250000)⟩, ⟨areaIndex (4,5,7),true,(346543/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(262741/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(104987/500000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmpppStage0
