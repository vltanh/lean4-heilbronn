module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmppStage0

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,5),false,(87253/100000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩, ⟨areaIndex (1,4,9),false,(447083/500000)⟩, ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩,
   ⟨areaIndex (0,5,9),false,(878701/1000000)⟩, ⟨areaIndex (0,4,9),false,(10909519949/12500000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(87253/100000)⟩, ⟨areaIndex (0,1,9),false,(114865754018243/157000000000000)⟩, ⟨areaIndex (0,1,4),false,(785577806489/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(12747/100000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(153758589/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (447083/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (114865754018243/157000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,5,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 8 2 4 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 1 3 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 8 0 2 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 2 4 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 8 9 2 3 5 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,4,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 0 8 2 3 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 7 2 3 5 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 4 5 7 8 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 4 7 2 3 5 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 8 2 3 5 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,5,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .six 0 8 3 4 7 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,4,5,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,3,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 7 0 3 4 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,5,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((-1),[(3,4,8),(4,7,8)]), ((-1023/1000),[(3,4,8)]), ((1023/1000),[(3,4,7)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .fan (2,3,5) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,5,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 8 2 3 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,4,8,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,5,8,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 43],⟨areaIndex (2,7,8),false,(6817/25000)⟩⟩, .regular ⟨.polynomial 1,[10, 48, 28],⟨areaIndex (0,2,7),false,(50053/100000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 48, 28],⟨areaIndex (0,2,8),false,(50053/100000)⟩⟩, .regular ⟨.polynomial 3,[4, 30, 28],⟨areaIndex (4,5,7),false,(50053/100000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 28, 17],⟨areaIndex (2,8,9),false,(144863/200000)⟩⟩, .regular ⟨.polynomial 5,[58, 53, 57, 56, 16],⟨areaIndex (0,2,5),true,(5823/62500)⟩⟩,
   .regular ⟨.polynomial 6,[59, 29, 0, 46, 14],⟨areaIndex (1,2,5),true,(21097/200000)⟩⟩, .regular ⟨.polynomial 7,[58, 32, 1, 34, 8],⟨areaIndex (0,2,7),true,(231843/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 33, 39, 35, 9],⟨areaIndex (2,3,7),true,(11473/100000)⟩⟩, .regular ⟨.polynomial 9,[41, 32, 38, 37, 11],⟨areaIndex (2,4,9),true,(158489/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 33, 0, 35, 11],⟨areaIndex (2,7,9),true,(124649/1000000)⟩⟩, .regular ⟨.polynomial 11,[59, 38, 58, 39, 20],⟨areaIndex (4,5,7),true,(9273/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(9273/40000)⟩, ⟨areaIndex (2,7,9),true,(124649/1000000)⟩, ⟨areaIndex (2,4,9),true,(158489/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(11473/100000)⟩, ⟨areaIndex (0,2,7),true,(231843/1000000)⟩, ⟨areaIndex (1,2,5),true,(21097/200000)⟩,
   ⟨areaIndex (0,2,5),true,(5823/62500)⟩, ⟨areaIndex (2,8,9),false,(144863/200000)⟩, ⟨areaIndex (4,5,7),false,(50053/100000)⟩,
   ⟨areaIndex (0,2,8),false,(50053/100000)⟩, ⟨areaIndex (0,2,7),false,(50053/100000)⟩, ⟨areaIndex (2,7,8),false,(6817/25000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 30, 35, 32, 14],⟨areaIndex (4,5,9),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 13,[38, 25, 2, 27, 12],⟨areaIndex (5,7,9),true,(34417/250000)⟩⟩,
   .regular ⟨.polynomial 14,[63, 40, 60, 44, 11],⟨areaIndex (3,4,8),true,(51839/500000)⟩⟩, .regular ⟨.polynomial 15,[45, 29, 39, 32, 14],⟨areaIndex (3,5,8),true,(126873/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 28, 37, 30, 15],⟨areaIndex (5,8,9),true,(126873/1000000)⟩⟩, .regular ⟨.polynomial 17,[45, 60, 42, 63, 44, 61, 13],⟨areaIndex (0,2,8),true,(99033/500000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 41, 34, 11, 54, 43, 20],⟨areaIndex (1,7,9),true,(103893/1000000)⟩⟩, .regular ⟨.polynomial 19,[70, 33, 46, 63, 66, 43, 17],⟨areaIndex (4,5,8),true,(99033/500000)⟩⟩,
   .regular ⟨.polynomial 20,[48, 32, 7, 42, 10, 34, 20],⟨areaIndex (4,7,8),true,(6297/62500)⟩⟩, .regular ⟨.polynomial 21,[52, 33, 46, 36, 12, 4, 16],⟨areaIndex (3,5,7),true,(72513/500000)⟩⟩,
   .regular ⟨.polynomial 22,[31, 4, 68],⟨areaIndex (2,4,8),false,(72683/125000)⟩⟩, .regular ⟨.polynomial 23,[72, 69, 8],⟨areaIndex (0,3,4),true,(144839/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(144839/500000)⟩, ⟨areaIndex (2,4,8),false,(72683/125000)⟩, ⟨areaIndex (3,5,7),true,(72513/500000)⟩,
   ⟨areaIndex (4,7,8),true,(6297/62500)⟩, ⟨areaIndex (4,5,8),true,(99033/500000)⟩, ⟨areaIndex (1,7,9),true,(103893/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(99033/500000)⟩, ⟨areaIndex (5,8,9),true,(126873/1000000)⟩, ⟨areaIndex (3,5,8),true,(126873/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(51839/500000)⟩, ⟨areaIndex (5,7,9),true,(34417/250000)⟩, ⟨areaIndex (4,5,9),true,(133709/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[70, 67, 3],⟨areaIndex (0,4,7),true,(8961/31250)⟩⟩, .regular ⟨.polynomial 25,[16, 47, 42],⟨areaIndex (2,3,8),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 26,[27, 53, 14],⟨areaIndex (2,5,7),false,(109541/200000)⟩⟩, .regular ⟨.polynomial 27,[54, 49, 6],⟨areaIndex (2,4,8),true,(8961/31250)⟩⟩,
   .regular ⟨.polynomial 28,[53, 28, 14],⟨areaIndex (2,7,9),false,(493647/1000000)⟩⟩, .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [74, 2] ⟨areaIndex (0,2,5),true,(1037/8000)⟩,
   .regular ⟨.polynomial 30,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[62],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 31,[60],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[42, 60, 8, 25, 42],⟨areaIndex (0,2,7),false,(246389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[43, 61, 9, 26, 4, 35],⟨areaIndex (2,5,7),false,(239481/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[44, 62, 10, 27, 83, 63],⟨areaIndex (4,5,7),true,(237991/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(237991/1000000)⟩, ⟨areaIndex (2,5,7),false,(239481/500000)⟩, ⟨areaIndex (0,2,7),false,(246389/500000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(1037/8000)⟩, ⟨areaIndex (2,7,9),false,(493647/1000000)⟩, ⟨areaIndex (2,4,8),true,(8961/31250)⟩,
   ⟨areaIndex (2,5,7),false,(109541/200000)⟩, ⟨areaIndex (2,3,8),true,(30073/100000)⟩, ⟨areaIndex (0,4,7),true,(8961/31250)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,1,9, true⟩,[45, 8, 82, 18, 46, 76, 40],⟨areaIndex (1,8,9),false,(735531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[43, 20, 79, 81, 13, 57, 56],⟨areaIndex (3,4,8),true,(121397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[43, 16, 73, 75, 78, 67, 61],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,1,9, true⟩,[2, 51, 20, 72, 2],⟨areaIndex (1,7,9),false,(549531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[3, 52, 21, 73, 79, 2, 59],⟨areaIndex (3,4,7),true,(104693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[4, 53, 22, 74, 79, 25, 59],⟨areaIndex (3,5,7),true,(86887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[43, 6, 67, 69, 93, 12],⟨areaIndex (0,2,7),true,(235729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[44, 23, 67, 15, 10, 11],⟨areaIndex (3,4,8),false,(54677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[9, 58, 66, 68, 84, 47, 4],⟨areaIndex (1,8,9),false,(684699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[10, 59, 67, 69, 45, 16],⟨areaIndex (2,8,9),false,(130531/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 60, 68, 70, 77, 4],⟨areaIndex (3,5,8),true,(33699/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 61, 69, 71, 70, 33],⟨areaIndex (5,8,9),true,(40371/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(40371/250000)⟩, ⟨areaIndex (3,5,8),true,(33699/200000)⟩, ⟨areaIndex (2,8,9),false,(130531/200000)⟩,
   ⟨areaIndex (1,8,9),false,(684699/1000000)⟩, ⟨areaIndex (3,4,8),false,(54677/200000)⟩, ⟨areaIndex (0,2,7),true,(235729/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(86887/500000)⟩, ⟨areaIndex (3,4,7),true,(104693/1000000)⟩, ⟨areaIndex (1,7,9),false,(549531/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (3,4,8),true,(121397/1000000)⟩, ⟨areaIndex (1,8,9),false,(735531/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,1,9, true⟩,[2, 60, 9, 70, 88, 3],⟨areaIndex (1,7,9),false,(95263/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[3, 61, 10, 71, 80, 2, 67],⟨areaIndex (3,5,7),true,(97963/500000)⟩⟩,
   .regular ⟨.polynomial 32,[29, 64],⟨areaIndex (2,4,5),true,(350301/500000)⟩⟩, .regular ⟨.polynomial 33,[100, 97, 13],⟨areaIndex (0,3,4),true,(307397/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[84, 75, 81, 1, 21],⟨areaIndex (2,4,9),true,(169371/1000000)⟩⟩, .regular ⟨.polynomial 34,[84, 72, 82, 73, 20],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 35,[105, 73, 2, 1, 61],⟨areaIndex (2,3,4),true,(26721/200000)⟩⟩, .regular ⟨.polynomial 35,[62, 22, 106, 74, 3],⟨areaIndex (2,4,9),false,(658833/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[104, 83, 31, 5, 65],⟨areaIndex (4,5,7),true,(240161/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 76, 4, 77, 24],⟨areaIndex (4,5,9),true,(264403/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[89, 72, 82, 8, 23],⟨areaIndex (3,5,8),true,(43199/250000)⟩⟩, .regular ⟨.polynomial 14,[108, 31, 105, 33, 15],⟨areaIndex (0,2,8),true,(199849/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(199849/1000000)⟩, ⟨areaIndex (3,5,8),true,(43199/250000)⟩, ⟨areaIndex (4,5,9),true,(264403/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(240161/1000000)⟩, ⟨areaIndex (2,4,9),false,(658833/1000000)⟩, ⟨areaIndex (2,3,4),true,(26721/200000)⟩,
   ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (2,4,9),true,(169371/1000000)⟩, ⟨areaIndex (0,3,4),true,(307397/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(350301/500000)⟩, ⟨areaIndex (3,5,7),true,(97963/500000)⟩, ⟨areaIndex (1,7,9),false,(95263/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[109, 40, 106, 1, 16],⟨areaIndex (0,5,8),true,(126159/1000000)⟩⟩, .regular ⟨.polynomial 39,[80, 1, 8, 110, 90, 107, 28],⟨areaIndex (0,8,9),true,(70239/500000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 105, 87, 108, 89, 1, 58],⟨areaIndex (0,2,8),true,(205453/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 104, 86, 100, 92, 98, 32],⟨areaIndex (1,7,9),true,(31073/250000)⟩⟩,
   .regular ⟨.polynomial 41,[78, 11, 76, 13, 16, 91, 41],⟨areaIndex (5,7,9),true,(41243/250000)⟩⟩, .regular ⟨.polynomial 42,[11, 92, 88, 24, 94, 8, 34],⟨areaIndex (4,7,9),true,(129257/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[117, 80, 93, 5, 41, 90, 32],⟨areaIndex (4,5,8),true,(104451/500000)⟩⟩, .regular ⟨.polynomial 43,[98, 79, 13, 89, 96, 81, 67],⟨areaIndex (3,7,8),true,(104837/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 80, 10, 90, 15, 82, 68],⟨areaIndex (4,7,8),true,(11589/100000)⟩⟩, .regular ⟨.polynomial 24,[115, 112, 0],⟨areaIndex (0,4,7),true,(30189/100000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 113, 84],⟨areaIndex (0,5,7),true,(312159/1000000)⟩⟩, .regular ⟨.polynomial 27,[98, 93, 2],⟨areaIndex (2,4,8),true,(30189/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(30189/100000)⟩, ⟨areaIndex (0,5,7),true,(312159/1000000)⟩, ⟨areaIndex (0,4,7),true,(30189/100000)⟩,
   ⟨areaIndex (4,7,8),true,(11589/100000)⟩, ⟨areaIndex (3,7,8),true,(104837/1000000)⟩, ⟨areaIndex (4,5,8),true,(104451/500000)⟩,
   ⟨areaIndex (4,7,9),true,(129257/1000000)⟩, ⟨areaIndex (5,7,9),true,(41243/250000)⟩, ⟨areaIndex (1,7,9),true,(31073/250000)⟩,
   ⟨areaIndex (0,2,8),true,(205453/1000000)⟩, ⟨areaIndex (0,8,9),true,(70239/500000)⟩, ⟨areaIndex (0,5,8),true,(126159/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 37] ⟨areaIndex (0,2,5),true,(20751/125000)⟩, .regular ⟨.polynomial 31,[18],⟨areaIndex (2,4,5),false,(173279/200000)⟩⟩,
   .regular ⟨.polynomial 31,[23],⟨areaIndex (2,3,4),false,(149699/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[84, 102, 5, 32, 84],⟨areaIndex (0,2,7),false,(11941/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[85, 103, 6, 33, 3, 2],⟨areaIndex (2,5,7),false,(114147/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[86, 104, 7, 34, 125, 26],⟨areaIndex (4,5,7),true,(63079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[87, 6, 124, 15, 86, 22],⟨areaIndex (2,8,9),false,(611749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[85, 31, 17, 18, 27, 99, 98],⟨areaIndex (3,4,8),true,(331/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[35, 92, 16, 113, 118, 21, 26],⟨areaIndex (3,5,7),true,(126303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[7, 3, 106, 108, 132, 8],⟨areaIndex (0,2,7),true,(30163/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[8, 4, 107, 109, 91, 130],⟨areaIndex (0,4,7),false,(243957/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 108, 110, 8, 51],⟨areaIndex (3,4,7),false,(102769/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(102769/500000)⟩, ⟨areaIndex (0,4,7),false,(243957/500000)⟩, ⟨areaIndex (0,2,7),true,(30163/125000)⟩,
   ⟨areaIndex (3,5,7),true,(126303/500000)⟩, ⟨areaIndex (3,4,8),true,(331/2500)⟩, ⟨areaIndex (2,8,9),false,(611749/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(63079/250000)⟩, ⟨areaIndex (2,5,7),false,(114147/250000)⟩, ⟨areaIndex (0,2,7),false,(11941/25000)⟩,
   ⟨areaIndex (2,3,4),false,(149699/500000)⟩, ⟨areaIndex (2,4,5),false,(173279/200000)⟩, ⟨areaIndex (0,2,5),true,(20751/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 6, 109, 111, 113, 103, 30],⟨areaIndex (3,7,9),true,(108691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 7, 110, 112, 11],⟨areaIndex (4,5,7),false,(98879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[12, 19, 110, 14, 12],⟨areaIndex (2,4,8),false,(564493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[13, 20, 111, 15, 12, 55],⟨areaIndex (3,4,8),false,(135781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[11, 102, 110, 112, 128, 91, 39],⟨areaIndex (1,8,9),false,(131117/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 103, 111, 113, 120, 8],⟨areaIndex (3,5,8),true,(192809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[13, 104, 112, 114, 113, 25],⟨areaIndex (5,8,9),true,(174959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[12, 103, 52, 113, 122, 1, 37],⟨areaIndex (3,5,7),true,(69013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[13, 104, 53, 114, 41, 25, 34],⟨areaIndex (4,5,7),true,(292089/1000000)⟩⟩, .regular ⟨.polynomial 45,[25, 107],⟨areaIndex (1,3,5),true,(704687/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 108],⟨areaIndex (2,3,5),true,(704687/1000000)⟩⟩, .regular ⟨.polynomial 32,[26, 109],⟨areaIndex (2,4,5),true,(35787/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(35787/50000)⟩, ⟨areaIndex (2,3,5),true,(704687/1000000)⟩, ⟨areaIndex (1,3,5),true,(704687/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(292089/1000000)⟩, ⟨areaIndex (3,5,7),true,(69013/250000)⟩, ⟨areaIndex (5,8,9),true,(174959/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(192809/1000000)⟩, ⟨areaIndex (1,8,9),false,(131117/200000)⟩, ⟨areaIndex (3,4,8),false,(135781/500000)⟩,
   ⟨areaIndex (2,4,8),false,(564493/1000000)⟩, ⟨areaIndex (4,5,7),false,(98879/200000)⟩, ⟨areaIndex (3,7,9),true,(108691/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[145, 142, 16],⟨areaIndex (0,3,4),true,(199/625)⟩⟩, .regular ⟨.polynomial 9,[42, 120, 126, 1, 66],⟨areaIndex (2,4,9),true,(87809/500000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 117, 127, 118, 23],⟨areaIndex (3,5,9),true,(12389/50000)⟩⟩, .regular ⟨.polynomial 35,[150, 118, 2, 1, 106],⟨areaIndex (2,3,4),true,(6901/50000)⟩⟩,
   .regular ⟨.polynomial 35,[107, 25, 151, 119, 3],⟨areaIndex (2,4,9),false,(617969/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 120, 3, 121, 26],⟨areaIndex (4,5,9),true,(69219/250000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 116, 126, 10, 25],⟨areaIndex (3,5,8),true,(199761/1000000)⟩⟩, .regular ⟨.polynomial 38,[152, 36, 149, 0, 15],⟨areaIndex (0,5,8),true,(8747/62500)⟩⟩,
   .regular ⟨.polynomial 17,[8, 147, 129, 150, 131, 0, 18],⟨areaIndex (0,2,8),true,(42689/200000)⟩⟩, .regular ⟨.polynomial 47,[39, 154, 20, 151, 124, 148, 21],⟨areaIndex (0,8,9),true,(9359/62500)⟩⟩,
   .regular ⟨.polynomial 40,[7, 147, 129, 143, 135, 141, 75],⟨areaIndex (1,7,9),true,(125173/1000000)⟩⟩, .regular ⟨.polynomial 41,[121, 9, 119, 11, 16, 134, 20],⟨areaIndex (5,7,9),true,(7027/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(7027/40000)⟩, ⟨areaIndex (1,7,9),true,(125173/1000000)⟩, ⟨areaIndex (0,8,9),true,(9359/62500)⟩,
   ⟨areaIndex (0,2,8),true,(42689/200000)⟩, ⟨areaIndex (0,5,8),true,(8747/62500)⟩, ⟨areaIndex (3,5,8),true,(199761/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(69219/250000)⟩, ⟨areaIndex (2,4,9),false,(617969/1000000)⟩, ⟨areaIndex (2,3,4),true,(6901/50000)⟩,
   ⟨areaIndex (3,5,9),true,(12389/50000)⟩, ⟨areaIndex (2,4,9),true,(87809/500000)⟩, ⟨areaIndex (0,3,4),true,(199/625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[159, 122, 135, 4, 38, 132, 32],⟨areaIndex (4,5,8),true,(55289/250000)⟩⟩, .regular ⟨.polynomial 43,[14, 121, 10, 131, 138, 123, 109],⟨areaIndex (3,7,8),true,(106807/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 122, 8, 132, 12, 124, 110],⟨areaIndex (4,7,8),true,(119349/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 40, 18],⟨areaIndex (0,4,5),true,(58167/500000)⟩⟩,
   .regular ⟨.polynomial 24,[158, 155, 1],⟨areaIndex (0,4,7),true,(305349/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 156, 127],⟨areaIndex (0,5,7),true,(5093/15625)⟩⟩,
   .regular ⟨.polynomial 27,[141, 136, 3],⟨areaIndex (2,4,8),true,(305349/1000000)⟩⟩, .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 38] ⟨areaIndex (0,2,5),true,(22559/125000)⟩,
   .regular ⟨.polynomial 30,[21],⟨areaIndex (3,4,5),false,(295313/1000000)⟩⟩, .regular ⟨.polynomial 31,[17],⟨areaIndex (2,4,5),false,(43099/50000)⟩⟩,
   .regular ⟨.polynomial 31,[22],⟨areaIndex (2,3,4),false,(14213/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[128, 146, 6, 37, 128],⟨areaIndex (0,2,7),false,(474181/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(474181/1000000)⟩, ⟨areaIndex (2,3,4),false,(14213/50000)⟩, ⟨areaIndex (2,4,5),false,(43099/50000)⟩,
   ⟨areaIndex (3,4,5),false,(295313/1000000)⟩, ⟨areaIndex (0,2,5),true,(22559/125000)⟩, ⟨areaIndex (2,4,8),true,(305349/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(5093/15625)⟩, ⟨areaIndex (0,4,7),true,(305349/1000000)⟩, ⟨areaIndex (0,4,5),true,(58167/500000)⟩,
   ⟨areaIndex (4,7,8),true,(119349/1000000)⟩, ⟨areaIndex (3,7,8),true,(106807/1000000)⟩, ⟨areaIndex (4,5,8),true,(55289/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[129, 147, 7, 38, 4, 2],⟨areaIndex (2,5,7),false,(112303/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[130, 6, 167, 16, 129, 20],⟨areaIndex (2,8,9),false,(60143/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[128, 31, 16, 18, 25, 142, 141],⟨areaIndex (3,4,8),true,(137879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[34, 135, 16, 156, 29, 20, 24],⟨areaIndex (3,5,7),true,(1391/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[6, 31, 149, 151, 175, 8],⟨areaIndex (0,2,7),true,(2441/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[7, 32, 150, 152, 134, 13],⟨areaIndex (0,4,7),false,(241713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 33, 151, 153, 26, 31],⟨areaIndex (2,3,7),true,(60351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[9, 34, 152, 154, 127, 25],⟨areaIndex (5,7,9),false,(213919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[10, 19, 152, 13, 10],⟨areaIndex (2,4,8),false,(34239/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[11, 20, 153, 14, 10, 12],⟨areaIndex (3,4,8),false,(32577/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 144, 152, 154, 35, 6],⟨areaIndex (3,5,8),true,(101743/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 145, 153, 155, 154, 23],⟨areaIndex (5,8,9),true,(11253/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(11253/62500)⟩, ⟨areaIndex (3,5,8),true,(101743/500000)⟩, ⟨areaIndex (3,4,8),false,(32577/125000)⟩,
   ⟨areaIndex (2,4,8),false,(34239/62500)⟩, ⟨areaIndex (5,7,9),false,(213919/500000)⟩, ⟨areaIndex (2,3,7),true,(60351/500000)⟩,
   ⟨areaIndex (0,4,7),false,(241713/500000)⟩, ⟨areaIndex (0,2,7),true,(2441/10000)⟩, ⟨areaIndex (3,5,7),true,(1391/5000)⟩,
   ⟨areaIndex (3,4,8),true,(137879/1000000)⟩, ⟨areaIndex (2,8,9),false,(60143/100000)⟩, ⟨areaIndex (2,5,7),false,(112303/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 144, 93, 154, 32, 9, 151],⟨areaIndex (3,4,7),true,(111113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[11, 145, 94, 155, 38, 2, 34],⟨areaIndex (3,5,7),true,(71959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[12, 146, 95, 156, 38, 25, 32],⟨areaIndex (4,5,7),true,(49/160)⟩⟩, .regular ⟨.polynomial 46,[25, 149],⟨areaIndex (2,3,5),true,(706657/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 150],⟨areaIndex (2,4,5),true,(719199/1000000)⟩⟩, .regular ⟨.polynomial 33,[186, 183, 14],⟨areaIndex (0,3,4),true,(323879/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 160, 28],⟨areaIndex (2,3,8),true,(320509/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 162, 168, 2, 108],⟨areaIndex (2,4,9),true,(179351/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 159, 169, 160, 21],⟨areaIndex (3,5,9),true,(261619/1000000)⟩⟩, .regular ⟨.polynomial 35,[192, 160, 3, 1, 148],⟨areaIndex (2,3,4),true,(35127/250000)⟩⟩,
   .regular ⟨.polynomial 35,[149, 23, 193, 161, 4],⟨areaIndex (2,4,9),false,(283361/500000)⟩⟩, .regular ⟨.polynomial 36,[6, 162, 3, 163, 24],⟨areaIndex (4,5,9),true,(146987/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(146987/500000)⟩, ⟨areaIndex (2,4,9),false,(283361/500000)⟩, ⟨areaIndex (2,3,4),true,(35127/250000)⟩,
   ⟨areaIndex (3,5,9),true,(261619/1000000)⟩, ⟨areaIndex (2,4,9),true,(179351/1000000)⟩, ⟨areaIndex (2,3,8),true,(320509/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(323879/1000000)⟩, ⟨areaIndex (2,4,5),true,(719199/1000000)⟩, ⟨areaIndex (2,3,5),true,(706657/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(49/160)⟩, ⟨areaIndex (3,5,7),true,(71959/250000)⟩, ⟨areaIndex (3,4,7),true,(111113/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 37,[8, 158, 168, 10, 23],⟨areaIndex (3,5,8),true,(205889/1000000)⟩⟩, .regular ⟨.polynomial 13,[170, 157, 106, 159, 17],⟨areaIndex (2,7,8),true,(23283/250000)⟩⟩,
   .regular ⟨.polynomial 14,[195, 31, 192, 7, 16],⟨areaIndex (0,2,8),true,(44667/200000)⟩⟩, .regular ⟨.polynomial 38,[196, 38, 193, 2, 17],⟨areaIndex (0,5,8),true,(152389/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[167, 1, 8, 197, 177, 194, 29],⟨areaIndex (0,8,9),true,(162171/1000000)⟩⟩, .regular ⟨.polynomial 41,[163, 9, 161, 12, 17, 176, 20],⟨areaIndex (5,7,9),true,(36621/200000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 177, 173, 17, 179, 15, 119],⟨areaIndex (4,7,9),true,(71623/500000)⟩⟩, .regular ⟨.polynomial 50,[13, 165, 197, 17, 200, 16, 21],⟨areaIndex (0,5,7),true,(81893/250000)⟩⟩,
   .regular ⟨.polynomial 19,[203, 166, 179, 4, 39, 176, 32],⟨areaIndex (4,5,8),true,(225887/1000000)⟩⟩, .regular ⟨.polynomial 43,[17, 165, 12, 7, 182, 167, 153],⟨areaIndex (3,7,8),true,(5423/50000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 166, 10, 8, 14, 168, 154],⟨areaIndex (4,7,8),true,(121873/1000000)⟩⟩, .regular ⟨.polynomial 48,[29, 3, 20],⟨areaIndex (0,4,5),true,(37599/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(37599/250000)⟩, ⟨areaIndex (4,7,8),true,(121873/1000000)⟩, ⟨areaIndex (3,7,8),true,(5423/50000)⟩,
   ⟨areaIndex (4,5,8),true,(225887/1000000)⟩, ⟨areaIndex (0,5,7),true,(81893/250000)⟩, ⟨areaIndex (4,7,9),true,(71623/500000)⟩,
   ⟨areaIndex (5,7,9),true,(36621/200000)⟩, ⟨areaIndex (0,8,9),true,(162171/1000000)⟩, ⟨areaIndex (0,5,8),true,(152389/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(44667/200000)⟩, ⟨areaIndex (2,7,8),true,(23283/250000)⟩, ⟨areaIndex (3,5,8),true,(205889/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 24,[202, 199, 1],⟨areaIndex (0,4,7),true,(307873/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 200, 171],⟨areaIndex (0,5,7),true,(338389/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[185, 12, 3],⟨areaIndex (2,4,8),true,(61601/200000)⟩⟩, .regular ⟨.polynomial 51,[183, 13, 173],⟨areaIndex (2,5,7),true,(69783/250000)⟩⟩,
   .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [2, 39] ⟨areaIndex (0,2,5),true,(94899/500000)⟩, .regular ⟨.polynomial 30,[25],⟨areaIndex (3,4,5),false,(293343/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[20],⟨areaIndex (2,4,5),false,(214873/250000)⟩⟩, .regular ⟨.polynomial 31,[26],⟨areaIndex (2,3,4),false,(280801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[173, 191, 7, 39, 173],⟨areaIndex (0,2,7),false,(471657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[174, 192, 8, 40, 4, 2],⟨areaIndex (2,5,7),false,(22219/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[175, 7, 212, 19, 174, 23],⟨areaIndex (2,8,9),false,(587451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[173, 35, 18, 19, 29, 187, 186],⟨areaIndex (3,4,8),true,(140307/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(140307/1000000)⟩, ⟨areaIndex (2,8,9),false,(587451/1000000)⟩, ⟨areaIndex (2,5,7),false,(22219/50000)⟩,
   ⟨areaIndex (0,2,7),false,(471657/1000000)⟩, ⟨areaIndex (2,3,4),false,(280801/1000000)⟩, ⟨areaIndex (2,4,5),false,(214873/250000)⟩,
   ⟨areaIndex (3,4,5),false,(293343/1000000)⟩, ⟨areaIndex (0,2,5),true,(94899/500000)⟩, ⟨areaIndex (2,5,7),true,(69783/250000)⟩,
   ⟨areaIndex (2,4,8),true,(61601/200000)⟩, ⟨areaIndex (0,5,7),true,(338389/1000000)⟩, ⟨areaIndex (0,4,7),true,(307873/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[5, 33, 8, 195, 219, 7],⟨areaIndex (0,2,7),true,(122961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[6, 34, 9, 196, 178, 13],⟨areaIndex (0,4,7),false,(5981/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 35, 10, 197, 28, 34],⟨areaIndex (2,3,7),true,(61047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 36, 11, 198, 7, 9],⟨areaIndex (3,4,7),false,(193607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 37, 12, 199, 201, 191, 31],⟨areaIndex (3,7,9),true,(22249/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[10, 38, 13, 200, 173, 29],⟨areaIndex (5,7,9),false,(420707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[11, 21, 198, 15, 11],⟨areaIndex (2,4,8),false,(108121/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[12, 22, 199, 16, 11, 13],⟨areaIndex (3,4,8),false,(258307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 190, 30, 200, 40, 42],⟨areaIndex (3,5,8),true,(208127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 191, 31, 201, 200, 27],⟨areaIndex (5,8,9),true,(4589/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[11, 190, 139, 32, 36, 10, 197],⟨areaIndex (3,4,7),true,(22511/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[12, 191, 140, 33, 43, 2, 38],⟨areaIndex (3,5,7),true,(29553/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(29553/100000)⟩, ⟨areaIndex (3,4,7),true,(22511/200000)⟩, ⟨areaIndex (5,8,9),true,(4589/25000)⟩,
   ⟨areaIndex (3,5,8),true,(208127/1000000)⟩, ⟨areaIndex (3,4,8),false,(258307/1000000)⟩, ⟨areaIndex (2,4,8),false,(108121/200000)⟩,
   ⟨areaIndex (5,7,9),false,(420707/1000000)⟩, ⟨areaIndex (3,7,9),true,(22249/200000)⟩, ⟨areaIndex (3,4,7),false,(193607/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(61047/500000)⟩, ⟨areaIndex (0,4,7),false,(5981/12500)⟩, ⟨areaIndex (0,2,7),true,(122961/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[13, 192, 141, 34, 43, 27, 36],⟨areaIndex (4,5,7),true,(314777/1000000)⟩⟩, .regular ⟨.polynomial 46,[27, 195],⟨areaIndex (2,3,5),true,(70831/100000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 196],⟨areaIndex (2,4,5),true,(721723/1000000)⟩⟩, .regular ⟨.polynomial 33,[232, 229, 15],⟨areaIndex (0,3,4),true,(326307/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 38, 30],⟨areaIndex (2,3,8),true,(161843/500000)⟩⟩, .regular ⟨.polynomial 9,[43, 208, 214, 2, 154],⟨areaIndex (2,4,9),true,(181513/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 205, 215, 206, 22],⟨areaIndex (3,5,9),true,(26539/100000)⟩⟩, .regular ⟨.polynomial 35,[238, 206, 3, 1, 194],⟨areaIndex (2,3,4),true,(28363/200000)⟩⟩,
   .regular ⟨.polynomial 35,[195, 24, 239, 207, 4],⟨areaIndex (2,4,9),false,(276627/500000)⟩⟩, .regular ⟨.polynomial 36,[6, 208, 3, 209, 25],⟨areaIndex (4,5,9),true,(299147/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 204, 214, 10, 24],⟨areaIndex (3,5,8),true,(210083/1000000)⟩⟩, .regular ⟨.polynomial 13,[31, 203, 152, 205, 17],⟨areaIndex (2,7,8),true,(4737/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(4737/50000)⟩, ⟨areaIndex (3,5,8),true,(210083/1000000)⟩, ⟨areaIndex (4,5,9),true,(299147/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(276627/500000)⟩, ⟨areaIndex (2,3,4),true,(28363/200000)⟩, ⟨areaIndex (3,5,9),true,(26539/100000)⟩,
   ⟨areaIndex (2,4,9),true,(181513/1000000)⟩, ⟨areaIndex (2,3,8),true,(161843/500000)⟩, ⟨areaIndex (0,3,4),true,(326307/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(721723/1000000)⟩, ⟨areaIndex (2,3,5),true,(70831/100000)⟩, ⟨areaIndex (4,5,7),true,(314777/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[241, 33, 238, 7, 16],⟨areaIndex (0,2,8),true,(227431/1000000)⟩⟩, .regular ⟨.polynomial 38,[242, 40, 239, 2, 17],⟨areaIndex (0,5,8),true,(31393/200000)⟩⟩,
   .regular ⟨.polynomial 47,[43, 243, 21, 240, 213, 237, 22],⟨areaIndex (0,8,9),true,(83459/500000)⟩⟩, .regular ⟨.polynomial 41,[209, 9, 207, 12, 17, 222, 20],⟨areaIndex (5,7,9),true,(2337/12500)⟩⟩,
   .regular ⟨.polynomial 42,[9, 223, 219, 17, 225, 15, 165],⟨areaIndex (4,7,9),true,(14561/100000)⟩⟩, .regular ⟨.polynomial 19,[248, 211, 224, 3, 40, 221, 32],⟨areaIndex (4,5,8),true,(14281/62500)⟩⟩,
   .regular ⟨.polynomial 43,[16, 210, 11, 6, 227, 212, 198],⟨areaIndex (3,7,8),true,(109483/1000000)⟩⟩, .regular ⟨.polynomial 20,[16, 211, 9, 7, 13, 213, 199],⟨areaIndex (4,7,8),true,(12341/100000)⟩⟩,
   .regular ⟨.polynomial 48,[30, 42, 19],⟨areaIndex (0,4,5),true,(87343/500000)⟩⟩, .regular ⟨.polynomial 24,[247, 244, 1],⟨areaIndex (0,4,7),true,(30941/100000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 245, 216],⟨areaIndex (0,5,7),true,(68593/200000)⟩⟩, .regular ⟨.polynomial 27,[230, 11, 3],⟨areaIndex (2,4,8),true,(6223/20000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(6223/20000)⟩, ⟨areaIndex (0,5,7),true,(68593/200000)⟩, ⟨areaIndex (0,4,7),true,(30941/100000)⟩,
   ⟨areaIndex (0,4,5),true,(87343/500000)⟩, ⟨areaIndex (4,7,8),true,(12341/100000)⟩, ⟨areaIndex (3,7,8),true,(109483/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(14281/62500)⟩, ⟨areaIndex (4,7,9),true,(14561/100000)⟩, ⟨areaIndex (5,7,9),true,(2337/12500)⟩,
   ⟨areaIndex (0,8,9),true,(83459/500000)⟩, ⟨areaIndex (0,5,8),true,(31393/200000)⟩, ⟨areaIndex (0,2,8),true,(227431/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[228, 12, 218],⟨areaIndex (2,5,7),true,(14037/50000)⟩⟩, .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [2, 39] ⟨areaIndex (0,2,5),true,(3031/15625)⟩,
   .regular ⟨.polynomial 30,[24],⟨areaIndex (3,4,5),false,(29169/100000)⟩⟩, .regular ⟨.polynomial 31,[19],⟨areaIndex (2,4,5),false,(171637/200000)⟩⟩,
   .regular ⟨.polynomial 31,[25],⟨areaIndex (2,3,4),false,(278277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[218, 236, 7, 40, 218],⟨areaIndex (0,2,7),false,(11753/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[219, 237, 8, 41, 4, 2],⟨areaIndex (2,5,7),false,(88343/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[220, 7, 257, 18, 219, 22],⟨areaIndex (2,8,9),false,(583343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[218, 34, 17, 18, 28, 232, 231],⟨areaIndex (3,4,8),true,(141737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[5, 32, 8, 240, 222, 12],⟨areaIndex (0,4,7),false,(473613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 33, 9, 241, 26, 32],⟨areaIndex (2,3,7),true,(2463/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 34, 10, 242, 6, 8],⟨areaIndex (3,4,7),false,(191349/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(191349/1000000)⟩, ⟨areaIndex (2,3,7),true,(2463/20000)⟩, ⟨areaIndex (0,4,7),false,(473613/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(141737/1000000)⟩, ⟨areaIndex (2,8,9),false,(583343/1000000)⟩, ⟨areaIndex (2,5,7),false,(88343/200000)⟩,
   ⟨areaIndex (0,2,7),false,(11753/25000)⟩, ⟨areaIndex (2,3,4),false,(278277/1000000)⟩, ⟨areaIndex (2,4,5),false,(171637/200000)⟩,
   ⟨areaIndex (3,4,5),false,(29169/100000)⟩, ⟨areaIndex (0,2,5),true,(3031/15625)⟩, ⟨areaIndex (2,5,7),true,(14037/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 35, 11, 243, 245, 235, 29],⟨areaIndex (3,7,9),true,(111681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[9, 36, 12, 244, 217, 27],⟨areaIndex (5,7,9),false,(104003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[10, 20, 242, 14, 10],⟨areaIndex (2,4,8),false,(536689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[11, 21, 243, 15, 10, 12],⟨areaIndex (3,4,8),false,(256509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 234, 28, 244, 38, 40],⟨areaIndex (3,5,8),true,(211351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 235, 29, 245, 244, 25],⟨areaIndex (5,8,9),true,(185479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 234, 183, 30, 34, 9, 241],⟨areaIndex (3,4,7),true,(28317/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[11, 235, 184, 31, 41, 2, 36],⟨areaIndex (3,5,7),true,(59871/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[12, 236, 185, 32, 41, 26, 34],⟨areaIndex (4,5,7),true,(318603/1000000)⟩⟩, .regular ⟨.polynomial 0,[268, 33],⟨areaIndex (0,2,4),true,(69459/100000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 240],⟨areaIndex (2,3,5),true,(709333/1000000)⟩⟩, .regular ⟨.polynomial 32,[27, 241],⟨areaIndex (2,4,5),true,(36163/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(36163/50000)⟩, ⟨areaIndex (2,3,5),true,(709333/1000000)⟩, ⟨areaIndex (0,2,4),true,(69459/100000)⟩,
   ⟨areaIndex (4,5,7),true,(318603/1000000)⟩, ⟨areaIndex (3,5,7),true,(59871/200000)⟩, ⟨areaIndex (3,4,7),true,(28317/250000)⟩,
   ⟨areaIndex (5,8,9),true,(185479/1000000)⟩, ⟨areaIndex (3,5,8),true,(211351/1000000)⟩, ⟨areaIndex (3,4,8),false,(256509/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(536689/1000000)⟩, ⟨areaIndex (5,7,9),false,(104003/250000)⟩, ⟨areaIndex (3,7,9),true,(111681/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 33,[277, 274, 15],⟨areaIndex (0,3,4),true,(327737/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 37, 30],⟨areaIndex (2,3,8),true,(327373/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 25, 24, 257, 22],⟨areaIndex (0,2,7),true,(62061/250000)⟩⟩, .regular ⟨.polynomial 9,[43, 254, 260, 3, 200],⟨areaIndex (2,4,9),true,(182671/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 251, 261, 252, 23],⟨areaIndex (3,5,9),true,(268139/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 252, 4, 1, 240],⟨areaIndex (2,3,4),true,(14261/100000)⟩⟩,
   .regular ⟨.polynomial 35,[241, 25, 8, 253, 5],⟨areaIndex (2,4,9),false,(543951/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 254, 3, 255, 26],⟨areaIndex (4,5,9),true,(302761/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 250, 260, 12, 25],⟨areaIndex (3,5,8),true,(53093/250000)⟩⟩, .regular ⟨.polynomial 13,[32, 249, 198, 251, 19],⟨areaIndex (2,7,8),true,(96169/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[287, 34, 284, 8, 18],⟨areaIndex (0,2,8),true,(231503/1000000)⟩⟩, .regular ⟨.polynomial 38,[288, 41, 285, 2, 19],⟨areaIndex (0,5,8),true,(159841/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(159841/1000000)⟩, ⟨areaIndex (0,2,8),true,(231503/1000000)⟩, ⟨areaIndex (2,7,8),true,(96169/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(53093/250000)⟩, ⟨areaIndex (4,5,9),true,(302761/1000000)⟩, ⟨areaIndex (2,4,9),false,(543951/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(14261/100000)⟩, ⟨areaIndex (3,5,9),true,(268139/1000000)⟩, ⟨areaIndex (2,4,9),true,(182671/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(62061/250000)⟩, ⟨areaIndex (2,3,8),true,(327373/1000000)⟩, ⟨areaIndex (0,3,4),true,(327737/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 47,[43, 289, 23, 286, 259, 283, 24],⟨areaIndex (0,8,9),true,(170249/1000000)⟩⟩, .regular ⟨.polynomial 41,[255, 9, 253, 13, 19, 268, 22],⟨areaIndex (5,7,9),true,(47281/250000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 269, 265, 19, 271, 17, 211],⟨areaIndex (4,7,9),true,(14683/100000)⟩⟩, .regular ⟨.polynomial 19,[17, 257, 270, 3, 41, 267, 33],⟨areaIndex (4,5,8),true,(230233/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 256, 11, 6, 273, 258, 244],⟨areaIndex (3,7,8),true,(22059/200000)⟩⟩, .regular ⟨.polynomial 20,[17, 257, 9, 7, 13, 259, 245],⟨areaIndex (4,7,8),true,(15567/125000)⟩⟩,
   .regular ⟨.polynomial 48,[32, 43, 21],⟨areaIndex (0,4,5),true,(37591/200000)⟩⟩, .regular ⟨.polynomial 24,[293, 290, 1],⟨areaIndex (0,4,7),true,(38817/125000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 291, 262],⟨areaIndex (0,5,7),true,(345841/1000000)⟩⟩, .regular ⟨.polynomial 27,[276, 11, 3],⟨areaIndex (2,4,8),true,(62741/200000)⟩⟩,
   .regular ⟨.polynomial 51,[274, 12, 264],⟨areaIndex (2,5,7),true,(282169/1000000)⟩⟩, .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [2, 40] ⟨areaIndex (0,2,5),true,(6141/31250)⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(6141/31250)⟩, ⟨areaIndex (2,5,7),true,(282169/1000000)⟩, ⟨areaIndex (2,4,8),true,(62741/200000)⟩,
   ⟨areaIndex (0,5,7),true,(345841/1000000)⟩, ⟨areaIndex (0,4,7),true,(38817/125000)⟩, ⟨areaIndex (0,4,5),true,(37591/200000)⟩,
   ⟨areaIndex (4,7,8),true,(15567/125000)⟩, ⟨areaIndex (3,7,8),true,(22059/200000)⟩, ⟨areaIndex (4,5,8),true,(230233/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(14683/100000)⟩, ⟨areaIndex (5,7,9),true,(47281/250000)⟩, ⟨areaIndex (0,8,9),true,(170249/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[25],⟨areaIndex (3,4,5),false,(290667/1000000)⟩⟩, .regular ⟨.polynomial 31,[19],⟨areaIndex (2,4,5),false,(85739/100000)⟩⟩,
   .regular ⟨.polynomial 31,[26],⟨areaIndex (2,3,4),false,(13837/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[264, 282, 7, 24, 264],⟨areaIndex (0,2,7),false,(234497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[265, 283, 8, 25, 4, 2],⟨areaIndex (2,5,7),false,(439911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[266, 7, 303, 18, 265, 22],⟨areaIndex (2,8,9),false,(290109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[264, 36, 17, 18, 29, 278, 277],⟨areaIndex (3,4,8),true,(142549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[5, 34, 8, 286, 268, 12],⟨areaIndex (0,4,7),false,(470349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 35, 9, 287, 26, 33],⟨areaIndex (2,3,7),true,(123873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 36, 10, 288, 6, 8],⟨areaIndex (3,4,7),false,(189833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 37, 11, 289, 291, 281, 29],⟨areaIndex (3,7,9),true,(111997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[9, 38, 12, 290, 9],⟨areaIndex (4,5,7),false,(482221/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(482221/1000000)⟩, ⟨areaIndex (3,7,9),true,(111997/1000000)⟩, ⟨areaIndex (3,4,7),false,(189833/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(123873/1000000)⟩, ⟨areaIndex (0,4,7),false,(470349/1000000)⟩, ⟨areaIndex (3,4,8),true,(142549/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(290109/500000)⟩, ⟨areaIndex (2,5,7),false,(439911/1000000)⟩, ⟨areaIndex (0,2,7),false,(234497/500000)⟩,
   ⟨areaIndex (2,3,4),false,(13837/50000)⟩, ⟨areaIndex (2,4,5),false,(85739/100000)⟩, ⟨areaIndex (3,4,5),false,(290667/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[10, 39, 13, 291, 264, 28],⟨areaIndex (5,7,9),false,(412349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[11, 21, 289, 15, 11],⟨areaIndex (2,4,8),false,(534157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[12, 22, 290, 16, 11, 13],⟨areaIndex (3,4,8),false,(255399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 281, 29, 291, 40, 43],⟨areaIndex (3,5,8),true,(213243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 282, 30, 292, 291, 26],⟨areaIndex (5,8,9),true,(93349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[11, 281, 230, 31, 35, 10, 288],⟨areaIndex (3,4,7),true,(56857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[12, 282, 231, 32, 43, 2, 37],⟨areaIndex (3,5,7),true,(301857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[13, 283, 232, 33, 43, 27, 35],⟨areaIndex (4,5,7),true,(160639/500000)⟩⟩,
   .regular ⟨.polynomial 0,[315, 34],⟨areaIndex (0,2,4),true,(696019/1000000)⟩⟩, .regular ⟨.polynomial 46,[28, 287],⟨areaIndex (2,3,5),true,(142029/200000)⟩⟩,
   .regular ⟨.polynomial 32,[28, 288],⟨areaIndex (2,4,5),true,(362193/500000)⟩⟩, .regular ⟨.polynomial 32,[21, 289],⟨areaIndex (4,7,8),false,(12877/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(12877/50000)⟩, ⟨areaIndex (2,4,5),true,(362193/500000)⟩, ⟨areaIndex (2,3,5),true,(142029/200000)⟩,
   ⟨areaIndex (0,2,4),true,(696019/1000000)⟩, ⟨areaIndex (4,5,7),true,(160639/500000)⟩, ⟨areaIndex (3,5,7),true,(301857/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(56857/500000)⟩, ⟨areaIndex (5,8,9),true,(93349/500000)⟩, ⟨areaIndex (3,5,8),true,(213243/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(255399/1000000)⟩, ⟨areaIndex (2,4,8),false,(534157/1000000)⟩, ⟨areaIndex (5,7,9),false,(412349/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 33,[325, 322, 17],⟨areaIndex (0,3,4),true,(328549/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 39, 32],⟨areaIndex (2,3,8),true,(330337/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 27, 26, 305, 24],⟨areaIndex (0,2,7),true,(31297/125000)⟩⟩, .regular ⟨.polynomial 9,[45, 302, 308, 4, 248],⟨areaIndex (2,4,9),true,(91697/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 299, 309, 300, 25],⟨areaIndex (3,5,9),true,(269901/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 300, 4, 1, 288],⟨areaIndex (2,3,4),true,(35801/250000)⟩⟩,
   .regular ⟨.polynomial 35,[289, 27, 9, 301, 5],⟨areaIndex (2,4,9),false,(538119/1000000)⟩⟩, .regular ⟨.polynomial 36,[8, 302, 3, 303, 28],⟨areaIndex (4,5,9),true,(38133/125000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 298, 308, 13, 27],⟨areaIndex (3,5,8),true,(213943/1000000)⟩⟩, .regular ⟨.polynomial 52,[312, 14, 34, 15, 21],⟨areaIndex (2,3,7),true,(62377/500000)⟩⟩,
   .regular ⟨.polynomial 13,[35, 298, 247, 300, 21],⟨areaIndex (2,7,8),true,(19469/200000)⟩⟩, .regular ⟨.polynomial 14,[336, 37, 333, 9, 20],⟨areaIndex (0,2,8),true,(117259/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(117259/500000)⟩, ⟨areaIndex (2,7,8),true,(19469/200000)⟩, ⟨areaIndex (2,3,7),true,(62377/500000)⟩,
   ⟨areaIndex (3,5,8),true,(213943/1000000)⟩, ⟨areaIndex (4,5,9),true,(38133/125000)⟩, ⟨areaIndex (2,4,9),false,(538119/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(35801/250000)⟩, ⟨areaIndex (3,5,9),true,(269901/1000000)⟩, ⟨areaIndex (2,4,9),true,(91697/500000)⟩,
   ⟨areaIndex (0,2,7),true,(31297/125000)⟩, ⟨areaIndex (2,3,8),true,(330337/1000000)⟩, ⟨areaIndex (0,3,4),true,(328549/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 38,[337, 44, 334, 3, 21],⟨areaIndex (0,5,8),true,(8087/50000)⟩⟩, .regular ⟨.polynomial 47,[46, 338, 26, 335, 308, 332, 27],⟨areaIndex (0,8,9),true,(172361/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[304, 10, 302, 15, 21, 317, 24],⟨areaIndex (5,7,9),true,(38111/200000)⟩⟩, .regular ⟨.polynomial 42,[10, 318, 314, 21, 320, 19, 260],⟨areaIndex (4,7,9),true,(73813/500000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 306, 338, 21, 341, 20, 25],⟨areaIndex (0,5,7),true,(173271/500000)⟩⟩, .regular ⟨.polynomial 19,[20, 307, 320, 4, 45, 317, 37],⟨areaIndex (4,5,8),true,(231669/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 306, 13, 7, 323, 308, 294],⟨areaIndex (3,7,8),true,(110913/1000000)⟩⟩, .regular ⟨.polynomial 20,[20, 307, 11, 8, 15, 309, 295],⟨areaIndex (4,7,8),true,(125363/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[36, 3, 24],⟨areaIndex (0,4,5),true,(197471/1000000)⟩⟩, .regular ⟨.polynomial 24,[343, 340, 1],⟨areaIndex (0,4,7),true,(311363/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 341, 312],⟨areaIndex (0,5,7),true,(17387/50000)⟩⟩, .regular ⟨.polynomial 25,[13, 12, 4],⟨areaIndex (2,3,8),true,(83253/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(83253/250000)⟩, ⟨areaIndex (0,5,7),true,(17387/50000)⟩, ⟨areaIndex (0,4,7),true,(311363/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(197471/1000000)⟩, ⟨areaIndex (4,7,8),true,(125363/1000000)⟩, ⟨areaIndex (3,7,8),true,(110913/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(231669/1000000)⟩, ⟨areaIndex (0,5,7),true,(173271/500000)⟩, ⟨areaIndex (4,7,9),true,(73813/500000)⟩,
   ⟨areaIndex (5,7,9),true,(38111/200000)⟩, ⟨areaIndex (0,8,9),true,(172361/1000000)⟩, ⟨areaIndex (0,5,8),true,(8087/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 27,[327, 13, 4],⟨areaIndex (2,4,8),true,(78927/250000)⟩⟩, .regular ⟨.polynomial 51,[325, 14, 315],⟨areaIndex (2,5,7),true,(56669/200000)⟩⟩,
   .support 29 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 45] ⟨areaIndex (0,2,5),true,(49551/250000)⟩, .support 53 ⟨areaIndex (3,4,8), areaIndex (4,7,8), areaIndex (3,4,7), (1023/1000)⟩ [41, 27] ⟨areaIndex (3,4,8),false,(253703/1000000)⟩,
   .regular ⟨.polynomial 30,[30],⟨areaIndex (3,4,5),false,(57971/200000)⟩⟩, .regular ⟨.polynomial 31,[23],⟨areaIndex (2,4,5),false,(214199/250000)⟩⟩,
   .regular ⟨.polynomial 31,[31],⟨areaIndex (2,3,4),false,(137807/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[316, 334, 9, 28, 316],⟨areaIndex (0,2,7),false,(468167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[317, 335, 10, 29, 5, 2],⟨areaIndex (2,5,7),false,(438599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[318, 8, 355, 21, 317, 26],⟨areaIndex (2,8,9),false,(144533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[316, 41, 20, 21, 33, 330, 329],⟨areaIndex (3,4,8),true,(143047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[5, 39, 9, 338, 320, 14],⟨areaIndex (0,4,7),false,(1462/3125)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(1462/3125)⟩, ⟨areaIndex (3,4,8),true,(143047/1000000)⟩, ⟨areaIndex (2,8,9),false,(144533/250000)⟩,
   ⟨areaIndex (2,5,7),false,(438599/1000000)⟩, ⟨areaIndex (0,2,7),false,(468167/1000000)⟩, ⟨areaIndex (2,3,4),false,(137807/500000)⟩,
   ⟨areaIndex (2,4,5),false,(214199/250000)⟩, ⟨areaIndex (3,4,5),false,(57971/200000)⟩, ⟨areaIndex (3,4,8),false,(253703/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(49551/250000)⟩, ⟨areaIndex (2,5,7),true,(56669/200000)⟩, ⟨areaIndex (2,4,8),true,(78927/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 40, 10, 339, 5, 7],⟨areaIndex (3,4,7),false,(9433/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 41, 11, 340, 342, 332, 32],⟨areaIndex (3,7,9),true,(112201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 42, 12, 341, 8],⟨areaIndex (4,5,7),false,(480451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[9, 43, 13, 342, 315, 31],⟨areaIndex (5,7,9),false,(409577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[10, 22, 340, 15, 10],⟨areaIndex (2,4,8),false,(532127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 331, 30, 341, 43, 46],⟨areaIndex (3,5,8),true,(214583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[9, 332, 31, 342, 341, 27],⟨areaIndex (5,8,9),true,(187559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 331, 280, 32, 37, 8, 338],⟨areaIndex (3,4,7),true,(114013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[10, 332, 281, 33, 46, 2, 39],⟨areaIndex (3,5,7),true,(151807/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[11, 333, 282, 34, 46, 27, 37],⟨areaIndex (4,5,7),true,(323287/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[365, 35],⟨areaIndex (0,2,4),true,(139439/200000)⟩⟩, .regular ⟨.polynomial 32,[27, 337],⟨areaIndex (2,4,5),true,(725213/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(725213/1000000)⟩, ⟨areaIndex (0,2,4),true,(139439/200000)⟩, ⟨areaIndex (4,5,7),true,(323287/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(151807/500000)⟩, ⟨areaIndex (3,4,7),true,(114013/1000000)⟩, ⟨areaIndex (5,8,9),true,(187559/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(214583/1000000)⟩, ⟨areaIndex (2,4,8),false,(532127/1000000)⟩, ⟨areaIndex (5,7,9),false,(409577/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(480451/1000000)⟩, ⟨areaIndex (3,7,9),true,(112201/1000000)⟩, ⟨areaIndex (3,4,7),false,(9433/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 32,[18, 338],⟨areaIndex (4,7,8),false,(128473/500000)⟩⟩, .regular ⟨.polynomial 33,[374, 371, 14],⟨areaIndex (0,3,4),true,(329047/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[40, 24, 5],⟨areaIndex (2,3,5),true,(711713/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 25, 24, 354, 21],⟨areaIndex (0,2,7),true,(126039/500000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 351, 357, 4, 297],⟨areaIndex (2,4,9),true,(91967/500000)⟩⟩, .regular ⟨.polynomial 34,[2, 348, 358, 349, 22],⟨areaIndex (3,5,9),true,(271533/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 349, 4, 1, 337],⟨areaIndex (2,3,4),true,(71819/500000)⟩⟩, .regular ⟨.polynomial 35,[338, 24, 8, 350, 5],⟨areaIndex (2,4,9),false,(266993/500000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 351, 3, 352, 25],⟨areaIndex (4,5,9),true,(76693/250000)⟩⟩, .regular ⟨.polynomial 37,[6, 347, 357, 12, 24],⟨areaIndex (3,5,8),true,(26911/125000)⟩⟩,
   .regular ⟨.polynomial 52,[361, 13, 32, 14, 19],⟨areaIndex (2,3,7),true,(15751/125000)⟩⟩, .regular ⟨.polynomial 13,[33, 347, 296, 349, 19],⟨areaIndex (2,7,8),true,(98271/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(98271/1000000)⟩, ⟨areaIndex (2,3,7),true,(15751/125000)⟩, ⟨areaIndex (3,5,8),true,(26911/125000)⟩,
   ⟨areaIndex (4,5,9),true,(76693/250000)⟩, ⟨areaIndex (2,4,9),false,(266993/500000)⟩, ⟨areaIndex (2,3,4),true,(71819/500000)⟩,
   ⟨areaIndex (3,5,9),true,(271533/1000000)⟩, ⟨areaIndex (2,4,9),true,(91967/500000)⟩, ⟨areaIndex (0,2,7),true,(126039/500000)⟩,
   ⟨areaIndex (2,3,5),true,(711713/1000000)⟩, ⟨areaIndex (0,3,4),true,(329047/1000000)⟩, ⟨areaIndex (4,7,8),false,(128473/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 14,[385, 35, 382, 36, 32],⟨areaIndex (0,2,8),true,(237801/1000000)⟩⟩, .regular ⟨.polynomial 38,[386, 43, 383, 3, 33],⟨areaIndex (0,5,8),true,(163841/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[46, 387, 24, 384, 357, 381, 25],⟨areaIndex (0,8,9),true,(86963/500000)⟩⟩, .regular ⟨.polynomial 41,[353, 10, 351, 15, 20, 366, 22],⟨areaIndex (5,7,9),true,(191671/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 367, 363, 20, 369, 18, 309],⟨areaIndex (4,7,9),true,(37057/250000)⟩⟩, .regular ⟨.polynomial 50,[15, 355, 387, 20, 390, 19, 37],⟨areaIndex (0,5,7),true,(175211/500000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 356, 369, 4, 44, 366, 34],⟨areaIndex (4,5,8),true,(232893/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 355, 13, 7, 372, 357, 343],⟨areaIndex (3,7,8),true,(27881/250000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 356, 11, 8, 15, 358, 344],⟨areaIndex (4,7,8),true,(125997/1000000)⟩⟩, .regular ⟨.polynomial 48,[33, 3, 23],⟨areaIndex (0,4,5),true,(205869/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[392, 389, 1],⟨areaIndex (0,4,7),true,(311997/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 45, 26],⟨areaIndex (2,3,5),true,(712967/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(712967/1000000)⟩, ⟨areaIndex (0,4,7),true,(311997/1000000)⟩, ⟨areaIndex (0,4,5),true,(205869/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(125997/1000000)⟩, ⟨areaIndex (3,7,8),true,(27881/250000)⟩, ⟨areaIndex (4,5,8),true,(232893/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(175211/500000)⟩, ⟨areaIndex (4,7,9),true,(37057/250000)⟩, ⟨areaIndex (5,7,9),true,(191671/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(86963/500000)⟩, ⟨areaIndex (0,5,8),true,(163841/1000000)⟩, ⟨areaIndex (0,2,8),true,(237801/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 25,[13, 12, 4],⟨areaIndex (2,3,8),true,(335803/1000000)⟩⟩, .regular ⟨.polynomial 27,[376, 13, 4],⟨areaIndex (2,4,8),true,(79317/250000)⟩⟩,
   .regular ⟨.polynomial 51,[374, 14, 364],⟨areaIndex (2,5,7),true,(284271/1000000)⟩⟩, .support 53 ⟨areaIndex (3,4,8), areaIndex (4,7,8), areaIndex (3,4,7), (1023/1000)⟩ [38, 26] ⟨areaIndex (3,4,8),false,(12597/50000)⟩,
   .regular ⟨.polynomial 56,[6],⟨areaIndex (0,2,5),true,(205869/1000000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (3,4,5),false,(287033/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[23],⟨areaIndex (2,4,5),false,(428181/500000)⟩⟩, .regular ⟨.polynomial 31,[31],⟨areaIndex (2,3,4),false,(274787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[365, 383, 9, 28, 365],⟨areaIndex (0,2,7),false,(467533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[366, 384, 10, 29, 4, 2],⟨areaIndex (2,5,7),false,(436927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[367, 8, 404, 21, 366, 26],⟨areaIndex (2,8,9),false,(576419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[365, 40, 20, 21, 33, 379, 378],⟨areaIndex (3,4,8),true,(17923/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(17923/125000)⟩, ⟨areaIndex (2,8,9),false,(576419/1000000)⟩, ⟨areaIndex (2,5,7),false,(436927/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(467533/1000000)⟩, ⟨areaIndex (2,3,4),false,(274787/1000000)⟩, ⟨areaIndex (2,4,5),false,(428181/500000)⟩,
   ⟨areaIndex (3,4,5),false,(287033/1000000)⟩, ⟨areaIndex (0,2,5),true,(205869/1000000)⟩, ⟨areaIndex (3,4,8),false,(12597/50000)⟩,
   ⟨areaIndex (2,5,7),true,(284271/1000000)⟩, ⟨areaIndex (2,4,8),true,(79317/250000)⟩, ⟨areaIndex (2,3,8),true,(335803/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[5, 38, 9, 387, 369, 14],⟨areaIndex (0,4,7),false,(23289/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 39, 10, 388, 5, 7],⟨areaIndex (3,4,7),false,(187129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 40, 11, 389, 391, 381, 32],⟨areaIndex (3,7,9),true,(28097/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 41, 12, 390, 8],⟨areaIndex (4,5,7),false,(479091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[9, 42, 13, 391, 364, 31],⟨areaIndex (5,7,9),false,(203721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[10, 22, 389, 15, 10],⟨areaIndex (2,4,8),false,(530469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 380, 30, 390, 18, 45],⟨areaIndex (3,5,8),true,(216379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[9, 381, 31, 391, 394, 3],⟨areaIndex (4,7,8),false,(255347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 382, 32, 392, 391, 28],⟨areaIndex (5,8,9),true,(37703/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 381, 330, 33, 38, 9, 388],⟨areaIndex (3,4,7),true,(114233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[11, 382, 331, 34, 22, 3, 40],⟨areaIndex (3,5,7),true,(305901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[12, 383, 332, 35, 47, 28, 38],⟨areaIndex (4,5,7),true,(324919/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(324919/1000000)⟩, ⟨areaIndex (3,5,7),true,(305901/1000000)⟩, ⟨areaIndex (3,4,7),true,(114233/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(37703/200000)⟩, ⟨areaIndex (4,7,8),false,(255347/1000000)⟩, ⟨areaIndex (3,5,8),true,(216379/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(530469/1000000)⟩, ⟨areaIndex (5,7,9),false,(203721/500000)⟩, ⟨areaIndex (4,5,7),false,(479091/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(28097/250000)⟩, ⟨areaIndex (3,4,7),false,(187129/1000000)⟩, ⟨areaIndex (0,4,7),false,(23289/50000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 0,[415, 36],⟨areaIndex (0,2,4),true,(698121/1000000)⟩⟩, .regular ⟨.polynomial 32,[28, 387],⟨areaIndex (2,4,5),true,(725847/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[423, 420, 14],⟨areaIndex (0,3,4),true,(41173/125000)⟩⟩, .regular ⟨.polynomial 54,[40, 24, 4],⟨areaIndex (2,3,5),true,(35809/50000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 25, 23, 403, 21],⟨areaIndex (0,2,7),true,(254099/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 400, 406, 3, 346],⟨areaIndex (2,4,9),true,(184331/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 397, 407, 398, 22],⟨areaIndex (3,5,9),true,(136931/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 398, 4, 1, 386],⟨areaIndex (2,3,4),true,(143957/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[387, 24, 7, 399, 5],⟨areaIndex (2,4,9),false,(265493/500000)⟩⟩, .regular ⟨.polynomial 36,[7, 400, 3, 401, 25],⟨areaIndex (4,5,9),true,(77011/250000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 396, 406, 11, 24],⟨areaIndex (3,5,8),true,(4351/20000)⟩⟩, .regular ⟨.polynomial 52,[410, 12, 32, 13, 19],⟨areaIndex (2,3,7),true,(127161/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(127161/1000000)⟩, ⟨areaIndex (3,5,8),true,(4351/20000)⟩, ⟨areaIndex (4,5,9),true,(77011/250000)⟩,
   ⟨areaIndex (2,4,9),false,(265493/500000)⟩, ⟨areaIndex (2,3,4),true,(143957/1000000)⟩, ⟨areaIndex (3,5,9),true,(136931/500000)⟩,
   ⟨areaIndex (2,4,9),true,(184331/1000000)⟩, ⟨areaIndex (0,2,7),true,(254099/1000000)⟩, ⟨areaIndex (2,3,5),true,(35809/50000)⟩,
   ⟨areaIndex (0,3,4),true,(41173/125000)⟩, ⟨areaIndex (2,4,5),true,(725847/1000000)⟩, ⟨areaIndex (0,2,4),true,(698121/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 13,[33, 396, 345, 398, 19],⟨areaIndex (2,7,8),true,(98997/1000000)⟩⟩, .regular ⟨.polynomial 14,[434, 35, 431, 36, 33],⟨areaIndex (0,2,8),true,(241071/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[435, 43, 432, 3, 34],⟨areaIndex (0,5,8),true,(83137/500000)⟩⟩, .regular ⟨.polynomial 47,[46, 436, 24, 433, 406, 430, 25],⟨areaIndex (0,8,9),true,(175741/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[402, 10, 400, 14, 19, 415, 22],⟨areaIndex (5,7,9),true,(192619/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 416, 412, 19, 418, 17, 358],⟨areaIndex (4,7,9),true,(148803/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 404, 436, 19, 439, 18, 38],⟨areaIndex (0,5,7),true,(70889/200000)⟩⟩, .regular ⟨.polynomial 19,[18, 405, 418, 4, 44, 415, 34],⟨areaIndex (4,5,8),true,(234003/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 404, 13, 7, 421, 406, 392],⟨areaIndex (3,7,8),true,(2249/20000)⟩⟩, .regular ⟨.polynomial 20,[19, 405, 11, 8, 15, 407, 393],⟨areaIndex (4,7,8),true,(25297/200000)⟩⟩,
   .regular ⟨.polynomial 48,[33, 3, 22],⟨areaIndex (0,4,5),true,(13349/62500)⟩⟩, .regular ⟨.polynomial 24,[441, 438, 1],⟨areaIndex (0,4,7),true,(62497/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(62497/200000)⟩, ⟨areaIndex (0,4,5),true,(13349/62500)⟩, ⟨areaIndex (4,7,8),true,(25297/200000)⟩,
   ⟨areaIndex (3,7,8),true,(2249/20000)⟩, ⟨areaIndex (4,5,8),true,(234003/1000000)⟩, ⟨areaIndex (0,5,7),true,(70889/200000)⟩,
   ⟨areaIndex (4,7,9),true,(148803/1000000)⟩, ⟨areaIndex (5,7,9),true,(192619/1000000)⟩, ⟨areaIndex (0,8,9),true,(175741/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(83137/500000)⟩, ⟨areaIndex (0,2,8),true,(241071/1000000)⟩, ⟨areaIndex (2,7,8),true,(98997/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 55,[12, 45, 25],⟨areaIndex (2,3,5),true,(717333/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 12, 4],⟨areaIndex (2,3,8),true,(21163/62500)⟩⟩,
   .regular ⟨.polynomial 27,[425, 13, 4],⟨areaIndex (2,4,8),true,(159241/500000)⟩⟩, .regular ⟨.polynomial 51,[423, 14, 413],⟨areaIndex (2,5,7),true,(284997/1000000)⟩⟩,
   .support 53 ⟨areaIndex (3,4,8), areaIndex (4,7,8), areaIndex (3,4,7), (1023/1000)⟩ [38, 32] ⟨areaIndex (3,4,8),false,(399/1600)⟩, .regular ⟨.polynomial 56,[6],⟨areaIndex (0,2,5),true,(13349/62500)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (3,4,5),false,(282667/1000000)⟩⟩, .regular ⟨.polynomial 31,[23],⟨areaIndex (2,4,5),false,(856043/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[30],⟨areaIndex (2,3,4),false,(274153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[414, 432, 9, 28, 414],⟨areaIndex (0,2,7),false,(93409/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[415, 433, 10, 29, 4, 2],⟨areaIndex (2,5,7),false,(87091/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[416, 8, 453, 21, 415, 26],⟨areaIndex (2,8,9),false,(57499/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(57499/100000)⟩, ⟨areaIndex (2,5,7),false,(87091/200000)⟩, ⟨areaIndex (0,2,7),false,(93409/200000)⟩,
   ⟨areaIndex (2,3,4),false,(274153/1000000)⟩, ⟨areaIndex (2,4,5),false,(856043/1000000)⟩, ⟨areaIndex (3,4,5),false,(282667/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(13349/62500)⟩, ⟨areaIndex (3,4,8),false,(399/1600)⟩, ⟨areaIndex (2,5,7),true,(284997/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(159241/500000)⟩, ⟨areaIndex (2,3,8),true,(21163/62500)⟩, ⟨areaIndex (2,3,5),true,(717333/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[414, 39, 20, 21, 33, 428, 427],⟨areaIndex (3,4,8),true,(143713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[5, 37, 9, 436, 36, 7],⟨areaIndex (0,2,7),true,(31953/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[6, 38, 10, 437, 419, 15],⟨areaIndex (0,4,7),false,(9281/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 39, 11, 438, 6, 8],⟨areaIndex (3,4,7),false,(185329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 40, 12, 439, 441, 431, 33],⟨areaIndex (3,7,9),true,(14081/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[9, 41, 13, 440, 9],⟨areaIndex (4,5,7),false,(239023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[10, 42, 14, 441, 414, 32],⟨areaIndex (5,7,9),false,(405799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 429, 30, 439, 18, 44],⟨areaIndex (3,5,8),true,(218531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[9, 430, 31, 440, 439, 27],⟨areaIndex (5,8,9),true,(94677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[9, 429, 378, 32, 37, 8, 436],⟨areaIndex (3,4,7),true,(57211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[10, 430, 379, 33, 21, 2, 39],⟨areaIndex (3,5,7),true,(154367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[11, 431, 380, 34, 45, 27, 37],⟨areaIndex (4,5,7),true,(163151/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(163151/500000)⟩, ⟨areaIndex (3,5,7),true,(154367/500000)⟩, ⟨areaIndex (3,4,7),true,(57211/500000)⟩,
   ⟨areaIndex (5,8,9),true,(94677/500000)⟩, ⟨areaIndex (3,5,8),true,(218531/1000000)⟩, ⟨areaIndex (5,7,9),false,(405799/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(239023/500000)⟩, ⟨areaIndex (3,7,9),true,(14081/125000)⟩, ⟨areaIndex (3,4,7),false,(185329/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(9281/20000)⟩, ⟨areaIndex (0,2,7),true,(31953/125000)⟩, ⟨areaIndex (3,4,8),true,(143713/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 0,[463, 35],⟨areaIndex (0,2,4),true,(698847/1000000)⟩⟩, .regular ⟨.polynomial 32,[27, 435],⟨areaIndex (2,4,5),true,(145267/200000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 472, 38],⟨areaIndex (0,2,3),true,(95157/200000)⟩⟩, .regular ⟨.polynomial 33,[472, 469, 14],⟨areaIndex (0,3,4),true,(329713/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[40, 24, 5],⟨areaIndex (2,3,5),true,(180223/250000)⟩⟩, .regular ⟨.polynomial 6,[478, 448, 23, 465, 433],⟨areaIndex (1,2,5),true,(121621/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 449, 455, 4, 395],⟨areaIndex (2,4,9),true,(1477/8000)⟩⟩, .regular ⟨.polynomial 58,[4, 446, 3, 456, 22],⟨areaIndex (0,3,9),true,(136623/500000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 447, 457, 448, 23],⟨areaIndex (3,5,9),true,(276093/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 448, 5, 2, 436],⟨areaIndex (2,3,4),true,(28843/200000)⟩⟩,
   .regular ⟨.polynomial 35,[437, 25, 9, 449, 6],⟨areaIndex (2,4,9),false,(264287/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 450, 4, 451, 26],⟨areaIndex (4,5,9),true,(309021/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(309021/1000000)⟩, ⟨areaIndex (2,4,9),false,(264287/500000)⟩, ⟨areaIndex (2,3,4),true,(28843/200000)⟩,
   ⟨areaIndex (3,5,9),true,(276093/1000000)⟩, ⟨areaIndex (0,3,9),true,(136623/500000)⟩, ⟨areaIndex (2,4,9),true,(1477/8000)⟩,
   ⟨areaIndex (1,2,5),true,(121621/1000000)⟩, ⟨areaIndex (2,3,5),true,(180223/250000)⟩, ⟨areaIndex (0,3,4),true,(329713/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(95157/200000)⟩, ⟨areaIndex (2,4,5),true,(145267/200000)⟩, ⟨areaIndex (0,2,4),true,(698847/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 37,[7, 446, 456, 13, 25],⟨areaIndex (3,5,8),true,(27487/125000)⟩⟩, .regular ⟨.polynomial 52,[460, 14, 33, 15, 19],⟨areaIndex (2,3,7),true,(32069/250000)⟩⟩,
   .regular ⟨.polynomial 13,[34, 446, 395, 448, 19],⟨areaIndex (2,7,8),true,(19913/200000)⟩⟩, .regular ⟨.polynomial 14,[484, 36, 481, 37, 34],⟨areaIndex (0,2,8),true,(4901/20000)⟩⟩,
   .regular ⟨.polynomial 38,[485, 44, 482, 3, 35],⟨areaIndex (0,5,8),true,(169273/1000000)⟩⟩, .regular ⟨.polynomial 47,[47, 486, 24, 483, 456, 480, 25],⟨areaIndex (0,8,9),true,(177867/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 39, 461, 29, 467, 46, 407],⟨areaIndex (4,8,9),true,(230903/1000000)⟩⟩, .regular ⟨.polynomial 50,[15, 453, 485, 20, 488, 19, 38],⟨areaIndex (0,5,7),true,(179893/500000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 454, 467, 3, 44, 464, 34],⟨areaIndex (4,5,8),true,(235087/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 453, 12, 6, 470, 455, 441],⟨areaIndex (3,7,8),true,(56673/500000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 454, 10, 7, 15, 456, 442],⟨areaIndex (4,7,8),true,(7929/62500)⟩⟩, .regular ⟨.polynomial 48,[32, 3, 23],⟨areaIndex (0,4,5),true,(111019/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(111019/500000)⟩, ⟨areaIndex (4,7,8),true,(7929/62500)⟩, ⟨areaIndex (3,7,8),true,(56673/500000)⟩,
   ⟨areaIndex (4,5,8),true,(235087/1000000)⟩, ⟨areaIndex (0,5,7),true,(179893/500000)⟩, ⟨areaIndex (4,8,9),true,(230903/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(177867/1000000)⟩, ⟨areaIndex (0,5,8),true,(169273/1000000)⟩, ⟨areaIndex (0,2,8),true,(4901/20000)⟩,
   ⟨areaIndex (2,7,8),true,(19913/200000)⟩, ⟨areaIndex (2,3,7),true,(32069/250000)⟩, ⟨areaIndex (3,5,8),true,(27487/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 60,[490, 6, 5],⟨areaIndex (0,4,9),true,(50177/100000)⟩⟩, .regular ⟨.polynomial 61,[8, 7, 28],⟨areaIndex (0,5,9),true,(268247/500000)⟩⟩,
   .regular ⟨.polynomial 55,[12, 46, 27],⟨areaIndex (2,3,5),true,(722007/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 12, 5],⟨areaIndex (2,3,8),true,(341187/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[475, 13, 5],⟨areaIndex (2,4,8),true,(319429/1000000)⟩⟩, .regular ⟨.polynomial 51,[473, 14, 463],⟨areaIndex (2,5,7),true,(57113/200000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 411, 462],⟨areaIndex (2,8,9),true,(342013/1000000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (3,4,5),false,(277993/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[22],⟨areaIndex (2,4,5),false,(171157/200000)⟩⟩, .regular ⟨.polynomial 31,[31],⟨areaIndex (2,3,4),false,(54733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[463, 5, 500, 18, 462, 23],⟨areaIndex (2,8,9),false,(57357/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[461, 38, 17, 18, 508, 29, 495],⟨areaIndex (1,2,8),true,(98793/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(98793/1000000)⟩, ⟨areaIndex (2,8,9),false,(57357/100000)⟩, ⟨areaIndex (2,3,4),false,(54733/200000)⟩,
   ⟨areaIndex (2,4,5),false,(171157/200000)⟩, ⟨areaIndex (3,4,5),false,(277993/1000000)⟩, ⟨areaIndex (2,8,9),true,(342013/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(57113/200000)⟩, ⟨areaIndex (2,4,8),true,(319429/1000000)⟩, ⟨areaIndex (2,3,8),true,(341187/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(722007/1000000)⟩, ⟨areaIndex (0,5,9),true,(268247/500000)⟩, ⟨areaIndex (0,4,9),true,(50177/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[3, 36, 6, 483, 2, 4],⟨areaIndex (3,4,7),false,(9179/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 37, 7, 484, 486, 476, 28],⟨areaIndex (3,7,9),true,(112897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 38, 8, 485, 5],⟨areaIndex (4,5,7),false,(23861/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[4, 471, 420, 24, 37, 18, 27],⟨areaIndex (4,5,7),true,(327573/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(327573/1000000)⟩, ⟨areaIndex (4,5,7),false,(23861/50000)⟩, ⟨areaIndex (3,7,9),true,(112897/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(9179/50000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(4901/20000)⟩,
   ⟨areaIndex (0,3,4),true,(329713/1000000)⟩, ⟨areaIndex (0,3,9),true,(136623/500000)⟩, ⟨areaIndex (0,4,5),true,(111019/500000)⟩,
   ⟨areaIndex (0,4,9),true,(50177/100000)⟩, ⟨areaIndex (0,5,7),true,(179893/500000)⟩, ⟨areaIndex (0,5,8),true,(169273/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(268247/500000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(98793/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),false,(54733/200000)⟩, ⟨areaIndex (2,3,7),true,(32069/250000)⟩, ⟨areaIndex (2,3,8),true,(341187/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(145267/200000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(319429/1000000)⟩, ⟨areaIndex (2,4,9),true,(1477/8000)⟩, ⟨areaIndex (2,5,7),true,(57113/200000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,7,9),true,(18681/125000)⟩,
   ⟨areaIndex (2,8,9),true,(342013/1000000)⟩, ⟨areaIndex (3,4,5),false,(277993/1000000)⟩, ⟨areaIndex (3,4,7),false,(9179/50000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(112897/1000000)⟩, ⟨areaIndex (4,5,7),true,(327573/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(23861/50000)⟩, ⟨areaIndex (4,5,8),true,(235087/1000000)⟩, ⟨areaIndex (4,7,8),true,(7929/62500)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmppStage0
