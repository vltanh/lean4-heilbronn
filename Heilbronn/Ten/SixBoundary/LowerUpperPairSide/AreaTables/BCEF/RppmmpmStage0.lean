module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rppmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(142973/500000)), ((21139/200000),(30969/62500)), ((61471/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((221043/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((264739/1000000),(702851/1000000)), ((72813/250000),(667273/1000000)), ((257781/1000000),(907/1000)), ((530979/1000000),(907/1000)), ((159939/200000),(1)), ((119863/1000000),(724013/1000000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,8) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(373567795037/500000000000)⟩, ⟨areaIndex (3,4,5),false,(286626621899/500000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,1,4),false,(130433742591/250000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(419058327183/1000000000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(96935589189/500000000000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(26821433751/62500000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(16592280521/62500000000)⟩,
   ⟨areaIndex (0,1,9),true,(19170768357/200000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (373567795037/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (286626621899/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (130433742591/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (419058327183/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (96935589189/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (26821433751/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (16592280521/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (19170768357/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (4,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,5,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 1 4 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 8 4 5 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 5 2 4 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 5 4 7 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 9 0 1 3 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 9 0 2 3 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 9 0 2 3 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 5 9 0 4 7 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 5 9 1 4 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 8 0 1 3 4

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 0 4 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 1 4 5 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,2,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,3,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,4,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,5,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (4,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((-1),[(1,4,9),(4,5,9)]), ((105741/100000),[(1,4,9)]), ((-105741/100000),[(1,5,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 4 5 0 1 9 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,3,5) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,4,5) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,4,9) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 4 1 5 7 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 2 4 1 7 8 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 3 7 1 2 4 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 3 8 1 2 4 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 4 7 0 1 5 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 5 7 1 2 4 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 7 8 0 1 2 5

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 7 8 0 1 5 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 7 8 1 2 4 5

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 7 9 0 1 4 5

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 7 9 1 2 4 5

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,2,7,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,7,8,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (3,4,7,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (5,7,8,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def terms80 : SignedPoly := [((1),[(0,3,5),(2,3,5)]), ((-1023/1000),[(0,3,5)]), ((1023/1000),[(0,2,5)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .fan (0,2,4) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (0,4,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (1,8,9) 7

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨1,0,5,8,9⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 0 3 1 4 7 8

def clause94 : Clause := [(relation94.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 11],⟨areaIndex (5,7,8),false,(73643/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 35, 22],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 36, 11],⟨areaIndex (1,8,9),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 3,[3, 17, 11],⟨areaIndex (4,7,9),false,(35071/62500)⟩⟩,
   .regular ⟨.polynomial 4,[4, 17, 13],⟨areaIndex (5,8,9),false,(35071/62500)⟩⟩, .regular ⟨.polynomial 5,[58, 48, 56, 49, 12],⟨areaIndex (0,5,9),true,(17599/125000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 39, 60, 45, 10],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 7,[45, 37, 43, 41, 5],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 20, 52, 41, 13],⟨areaIndex (1,4,5),true,(156673/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 19, 1, 21, 11],⟨areaIndex (4,5,7),true,(25813/200000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 19, 22, 21, 6],⟨areaIndex (4,5,8),true,(13641/100000)⟩⟩, .regular ⟨.polynomial 11,[48, 0, 2, 29, 12],⟨areaIndex (1,5,8),true,(25507/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(25507/200000)⟩, ⟨areaIndex (4,5,8),true,(13641/100000)⟩, ⟨areaIndex (4,5,7),true,(25813/200000)⟩,
   ⟨areaIndex (1,4,5),true,(156673/1000000)⟩, ⟨areaIndex (1,4,7),true,(25833/250000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (0,5,9),true,(17599/125000)⟩, ⟨areaIndex (5,8,9),false,(35071/62500)⟩, ⟨areaIndex (4,7,9),false,(35071/62500)⟩,
   ⟨areaIndex (1,8,9),false,(141661/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩, ⟨areaIndex (5,7,8),false,(73643/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 35, 52, 36, 11],⟨areaIndex (0,2,7),true,(29361/250000)⟩⟩, .regular ⟨.polynomial 13,[45, 36, 43, 37, 12],⟨areaIndex (1,2,7),true,(29361/250000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 25, 54, 3, 13],⟨areaIndex (0,4,8),true,(28971/200000)⟩⟩, .regular ⟨.polynomial 15,[3, 26, 45, 4, 14],⟨areaIndex (1,4,8),true,(166661/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 28, 47, 41, 18],⟨areaIndex (2,5,9),true,(33163/250000)⟩⟩, .regular ⟨.polynomial 17,[50, 25, 48, 27, 17],⟨areaIndex (1,7,9),true,(79391/500000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 63, 7, 73, 2, 65, 24],⟨areaIndex (1,5,8),true,(65283/500000)⟩⟩, .regular ⟨.polynomial 19,[27, 3, 29, 0, 31, 49, 16],⟨areaIndex (4,5,7),true,(164433/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[46, 37, 29, 49, 45, 38, 21],⟨areaIndex (2,8,9),true,(15851/100000)⟩⟩, .regular ⟨.polynomial 21,[32, 38, 30, 40, 31, 39, 22],⟨areaIndex (7,8,9),true,(105613/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[77, 32, 68, 55, 74, 42, 27],⟨areaIndex (1,3,7),true,(5243/40000)⟩⟩, .regular ⟨.polynomial 23,[73, 33, 69, 48, 10, 43, 28],⟨areaIndex (2,3,7),true,(25209/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(25209/200000)⟩, ⟨areaIndex (1,3,7),true,(5243/40000)⟩, ⟨areaIndex (7,8,9),true,(105613/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(15851/100000)⟩, ⟨areaIndex (4,5,7),true,(164433/1000000)⟩, ⟨areaIndex (1,5,8),true,(65283/500000)⟩,
   ⟨areaIndex (1,7,9),true,(79391/500000)⟩, ⟨areaIndex (2,5,9),true,(33163/250000)⟩, ⟨areaIndex (1,4,8),true,(166661/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(28971/200000)⟩, ⟨areaIndex (1,2,7),true,(29361/250000)⟩, ⟨areaIndex (0,2,7),true,(29361/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[74, 33, 69, 49, 73, 44, 29],⟨areaIndex (2,3,8),true,(72987/500000)⟩⟩, .regular ⟨.polynomial 25,[36, 19, 65, 37, 10, 33, 20],⟨areaIndex (0,4,7),true,(81181/500000)⟩⟩,
   .regular ⟨.polynomial 26,[37, 57, 56, 38, 10, 34, 21],⟨areaIndex (1,4,7),true,(174773/1000000)⟩⟩, .regular ⟨.polynomial 27,[82, 38, 75, 57, 81, 43, 30],⟨areaIndex (0,7,8),true,(309/3125)⟩⟩,
   .regular ⟨.polynomial 28,[33, 27, 72, 6, 22, 39, 40],⟨areaIndex (0,7,8),false,(15377/100000)⟩⟩, .regular ⟨.polynomial 28,[34, 28, 73, 7, 41, 1, 40],⟨areaIndex (0,5,9),false,(344/625)⟩⟩,
   .regular ⟨.polynomial 29,[32, 29, 42, 60, 61, 41, 8],⟨areaIndex (1,4,5),false,(232673/500000)⟩⟩, .regular ⟨.polynomial 29,[33, 30, 22, 9, 43, 61, 42],⟨areaIndex (1,5,9),false,(68051/125000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 10, 44, 62, 63, 43, 34],⟨areaIndex (5,7,8),true,(110833/1000000)⟩⟩, .regular ⟨.polynomial 30,[79, 5, 49],⟨areaIndex (0,3,8),true,(3561/12500)⟩⟩,
   .regular ⟨.polynomial 31,[20, 64, 57],⟨areaIndex (1,2,8),true,(75861/250000)⟩⟩, .regular ⟨.polynomial 32,[38, 19, 56],⟨areaIndex (1,3,8),false,(158661/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(158661/250000)⟩, ⟨areaIndex (1,2,8),true,(75861/250000)⟩, ⟨areaIndex (0,3,8),true,(3561/12500)⟩,
   ⟨areaIndex (5,7,8),true,(110833/1000000)⟩, ⟨areaIndex (1,5,9),false,(68051/125000)⟩, ⟨areaIndex (1,4,5),false,(232673/500000)⟩,
   ⟨areaIndex (0,5,9),false,(344/625)⟩, ⟨areaIndex (0,7,8),false,(15377/100000)⟩, ⟨areaIndex (0,7,8),true,(309/3125)⟩,
   ⟨areaIndex (1,4,7),true,(174773/1000000)⟩, ⟨areaIndex (0,4,7),true,(81181/500000)⟩, ⟨areaIndex (2,3,8),true,(72987/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[13, 66, 52],⟨areaIndex (1,3,8),true,(12683/40000)⟩⟩, .regular ⟨.polynomial 34,[21, 39, 46],⟨areaIndex (1,8,9),false,(158661/250000)⟩⟩,
   .regular ⟨.polynomial 35,[68, 20, 16],⟨areaIndex (1,8,9),true,(71479/200000)⟩⟩, .regular ⟨.polynomial 36,[14, 65, 60],⟨areaIndex (2,3,4),true,(165987/500000)⟩⟩,
   .regular ⟨.polynomial 37,[67, 64, 20],⟨areaIndex (2,4,5),true,(350433/1000000)⟩⟩, .regular ⟨.polynomial 38,[67, 20, 50],⟨areaIndex (2,4,9),true,(34451/100000)⟩⟩,
   .regular ⟨.polynomial 39,[66, 65, 9],⟨areaIndex (2,5,8),true,(296833/1000000)⟩⟩, .regular ⟨.polynomial 40,[64, 61, 32],⟨areaIndex (3,4,5),true,(32241/100000)⟩⟩,
   .regular ⟨.polynomial 41,[55, 53, 22],⟨areaIndex (4,7,9),true,(291613/1000000)⟩⟩, .support 42 ⟨areaIndex (1,4,9), areaIndex (4,5,9), areaIndex (1,5,9), (105741/100000)⟩ [78, 45] ⟨areaIndex (1,5,9),true,(203639/1000000)⟩,
   .support 43 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [11, 10] ⟨areaIndex (1,2,3),true,(57597/500000)⟩, .regular ⟨.polynomial 44,[0],⟨areaIndex (1,2,5),true,(57597/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(57597/500000)⟩, ⟨areaIndex (1,2,3),true,(57597/500000)⟩, ⟨areaIndex (1,5,9),true,(203639/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(291613/1000000)⟩, ⟨areaIndex (3,4,5),true,(32241/100000)⟩, ⟨areaIndex (2,5,8),true,(296833/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(34451/100000)⟩, ⟨areaIndex (2,4,5),true,(350433/1000000)⟩, ⟨areaIndex (2,3,4),true,(165987/500000)⟩,
   ⟨areaIndex (1,8,9),true,(71479/200000)⟩, ⟨areaIndex (1,8,9),false,(158661/250000)⟩, ⟨areaIndex (1,3,8),true,(12683/40000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[4],⟨areaIndex (2,3,5),false,(67759/100000)⟩⟩, .regular ⟨.polynomial 46,[9],⟨areaIndex (2,4,5),false,(334013/500000)⟩⟩,
   .regular ⟨.polynomial 46,[9],⟨areaIndex (2,3,4),false,(649567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[57, 73, 25, 97, 44, 86, 84],⟨areaIndex (1,7,9),true,(19973/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[55, 74, 25, 29, 105, 99, 96],⟨areaIndex (0,5,7),true,(129349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[56, 75, 26, 30, 92, 81, 11],⟨areaIndex (2,7,9),true,(64931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[57, 75, 38, 17, 93, 82, 12],⟨areaIndex (2,8,9),true,(45543/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[57, 10, 3, 28, 57],⟨areaIndex (1,7,9),false,(427919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[58, 65, 17, 40, 47, 68],⟨areaIndex (4,5,8),true,(233/1600)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[19, 35, 5, 87, 111, 42, 100],⟨areaIndex (0,4,7),true,(201763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[20, 36, 6, 88, 49, 1, 70],⟨areaIndex (4,5,7),true,(227821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 78, 83, 35, 115, 114, 112],⟨areaIndex (0,1,7),true,(50491/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(50491/500000)⟩, ⟨areaIndex (4,5,7),true,(227821/1000000)⟩, ⟨areaIndex (0,4,7),true,(201763/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(233/1600)⟩, ⟨areaIndex (1,7,9),false,(427919/1000000)⟩, ⟨areaIndex (2,8,9),true,(45543/250000)⟩,
   ⟨areaIndex (2,7,9),true,(64931/500000)⟩, ⟨areaIndex (0,5,7),true,(129349/1000000)⟩, ⟨areaIndex (1,7,9),true,(19973/125000)⟩,
   ⟨areaIndex (2,3,4),false,(649567/1000000)⟩, ⟨areaIndex (2,4,5),false,(334013/500000)⟩, ⟨areaIndex (2,3,5),false,(67759/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[11, 79, 84, 36, 9, 61],⟨areaIndex (3,4,7),false,(273109/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 72, 77, 82, 108, 105, 8],⟨areaIndex (0,5,8),true,(130857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[62, 70, 17, 3, 106, 67],⟨areaIndex (0,4,7),false,(390759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[63, 71, 18, 4, 54, 65],⟨areaIndex (1,4,7),false,(372781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[64, 72, 19, 5, 64],⟨areaIndex (4,5,7),false,(362523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[65, 73, 20, 6, 65],⟨areaIndex (4,7,9),false,(85263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[0, 44, 75, 77, 8, 109],⟨areaIndex (0,4,8),true,(195409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, true⟩,[1, 45, 76, 78, 69, 11],⟨areaIndex (1,8,9),false,(597473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[2, 46, 77, 79, 9, 80],⟨areaIndex (4,5,8),true,(201093/1000000)⟩⟩, .regular ⟨.polynomial 47,[41, 80],⟨areaIndex (0,3,4),true,(69873/100000)⟩⟩,
   .regular ⟨.polynomial 48,[42, 81],⟨areaIndex (0,4,9),true,(69873/100000)⟩⟩, .regular ⟨.polynomial 0,[82, 38],⟨areaIndex (4,5,9),true,(710683/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(710683/1000000)⟩, ⟨areaIndex (0,4,9),true,(69873/100000)⟩, ⟨areaIndex (0,3,4),true,(69873/100000)⟩,
   ⟨areaIndex (4,5,8),true,(201093/1000000)⟩, ⟨areaIndex (1,8,9),false,(597473/1000000)⟩, ⟨areaIndex (0,4,8),true,(195409/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(85263/200000)⟩, ⟨areaIndex (4,5,7),false,(362523/1000000)⟩, ⟨areaIndex (1,4,7),false,(372781/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(390759/1000000)⟩, ⟨areaIndex (0,5,8),true,(130857/1000000)⟩, ⟨areaIndex (3,4,7),false,(273109/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[118, 19, 91],⟨areaIndex (0,3,5),true,(315349/1000000)⟩⟩, .regular ⟨.polynomial 50,[100, 97, 14],⟨areaIndex (2,4,5),true,(413821/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[100, 19, 83],⟨areaIndex (2,4,9),true,(92043/250000)⟩⟩, .regular ⟨.polynomial 4,[75, 6, 84],⟨areaIndex (5,8,9),false,(453043/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[129, 5, 69, 120, 46],⟨areaIndex (0,1,4),true,(134259/1000000)⟩⟩, .regular ⟨.polynomial 6,[133, 110, 0, 116, 81],⟨areaIndex (0,1,9),true,(49639/500000)⟩⟩,
   .regular ⟨.polynomial 52,[131, 111, 0, 69, 46],⟨areaIndex (0,1,4),true,(1177/8000)⟩⟩, .regular ⟨.polynomial 8,[0, 7, 123, 112, 84],⟨areaIndex (1,4,5),true,(19213/100000)⟩⟩,
   .regular ⟨.polynomial 53,[85, 30, 124, 5, 8],⟨areaIndex (0,2,4),false,(77913/100000)⟩⟩, .regular ⟨.polynomial 54,[11, 90, 14, 101, 86],⟨areaIndex (3,4,8),true,(94479/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[84, 32, 2, 7, 10],⟨areaIndex (1,2,4),false,(741093/1000000)⟩⟩, .regular ⟨.polynomial 10,[24, 92, 11, 94, 17],⟨areaIndex (4,5,8),true,(204733/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(204733/1000000)⟩, ⟨areaIndex (1,2,4),false,(741093/1000000)⟩, ⟨areaIndex (3,4,8),true,(94479/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(77913/100000)⟩, ⟨areaIndex (1,4,5),true,(19213/100000)⟩, ⟨areaIndex (0,1,4),true,(1177/8000)⟩,
   ⟨areaIndex (0,1,9),true,(49639/500000)⟩, ⟨areaIndex (0,1,4),true,(134259/1000000)⟩, ⟨areaIndex (5,8,9),false,(453043/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(92043/250000)⟩, ⟨areaIndex (2,4,5),true,(413821/1000000)⟩, ⟨areaIndex (0,3,5),true,(315349/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[137, 10, 128, 36, 53],⟨areaIndex (0,2,5),true,(26431/250000)⟩⟩, .regular ⟨.polynomial 57,[138, 13, 129, 39, 54],⟨areaIndex (0,5,9),true,(22841/125000)⟩⟩,
   .regular ⟨.polynomial 11,[123, 2, 6, 104, 87],⟨areaIndex (1,5,8),true,(92217/500000)⟩⟩, .regular ⟨.polynomial 58,[44, 95, 70, 54, 11],⟨areaIndex (2,5,7),true,(18677/200000)⟩⟩,
   .regular ⟨.polynomial 59,[28, 55, 35, 118, 59],⟨areaIndex (1,5,7),true,(30203/200000)⟩⟩, .regular ⟨.polynomial 12,[36, 112, 61, 1, 88],⟨areaIndex (0,2,7),true,(144367/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[67, 101, 120, 112, 26],⟨areaIndex (3,7,8),true,(102303/1000000)⟩⟩, .regular ⟨.polynomial 61,[2, 102, 121, 32, 90],⟨areaIndex (1,4,7),true,(119603/500000)⟩⟩,
   .regular ⟨.polynomial 62,[0, 100, 3, 47, 27],⟨areaIndex (1,7,9),true,(182841/1000000)⟩⟩, .regular ⟨.polynomial 63,[115, 101, 112, 48, 28],⟨areaIndex (3,7,9),true,(73191/500000)⟩⟩,
   .regular ⟨.polynomial 14,[32, 105, 66, 10, 93],⟨areaIndex (0,4,8),true,(220073/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 106, 125, 11, 94],⟨areaIndex (1,4,8),true,(245729/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(245729/1000000)⟩, ⟨areaIndex (0,4,8),true,(220073/1000000)⟩, ⟨areaIndex (3,7,9),true,(73191/500000)⟩,
   ⟨areaIndex (1,7,9),true,(182841/1000000)⟩, ⟨areaIndex (1,4,7),true,(119603/500000)⟩, ⟨areaIndex (3,7,8),true,(102303/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(144367/1000000)⟩, ⟨areaIndex (1,5,7),true,(30203/200000)⟩, ⟨areaIndex (2,5,7),true,(18677/200000)⟩,
   ⟨areaIndex (1,5,8),true,(92217/500000)⟩, ⟨areaIndex (0,5,9),true,(22841/125000)⟩, ⟨areaIndex (0,2,5),true,(26431/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[18, 21, 25, 135, 98],⟨areaIndex (0,2,9),true,(113533/1000000)⟩⟩, .regular ⟨.polynomial 18,[17, 63, 13, 152, 1, 24, 103],⟨areaIndex (1,5,8),true,(48057/250000)⟩⟩,
   .regular ⟨.polynomial 19,[106, 2, 53, 0, 26, 128, 30],⟨areaIndex (4,5,7),true,(60673/250000)⟩⟩, .regular ⟨.polynomial 19,[107, 3, 54, 1, 27, 129, 34],⟨areaIndex (1,8,9),true,(399981/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 126, 130, 26, 2, 127, 99],⟨areaIndex (1,2,4),true,(119507/250000)⟩⟩, .regular ⟨.polynomial 66,[131, 26, 1, 128, 8, 127, 18],⟨areaIndex (7,8,9),true,(5967/50000)⟩⟩,
   .regular ⟨.polynomial 67,[1, 8, 27, 79, 141, 124, 104],⟨areaIndex (2,3,7),true,(161219/1000000)⟩⟩, .regular ⟨.polynomial 68,[2, 118, 28, 66, 142, 21, 105],⟨areaIndex (2,3,8),true,(19007/100000)⟩⟩,
   .regular ⟨.polynomial 69,[157, 59, 18, 12, 26, 5, 41],⟨areaIndex (1,5,9),true,(242921/1000000)⟩⟩, .regular ⟨.polynomial 22,[160, 60, 151, 138, 45, 125, 110],⟨areaIndex (1,3,7),true,(26817/200000)⟩⟩,
   .regular ⟨.polynomial 70,[5, 114, 31, 17, 145, 7, 108],⟨areaIndex (2,5,7),true,(137119/1000000)⟩⟩, .regular ⟨.polynomial 26,[118, 2, 137, 35, 11, 115, 31],⟨areaIndex (1,4,7),true,(246197/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(246197/1000000)⟩, ⟨areaIndex (2,5,7),true,(137119/1000000)⟩, ⟨areaIndex (1,3,7),true,(26817/200000)⟩,
   ⟨areaIndex (1,5,9),true,(242921/1000000)⟩, ⟨areaIndex (2,3,8),true,(19007/100000)⟩, ⟨areaIndex (2,3,7),true,(161219/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(5967/50000)⟩, ⟨areaIndex (1,2,4),true,(119507/250000)⟩, ⟨areaIndex (1,8,9),true,(399981/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(60673/250000)⟩, ⟨areaIndex (1,5,8),true,(48057/250000)⟩, ⟨areaIndex (0,2,9),true,(113533/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 71,[164, 75, 23, 138, 161, 131, 79],⟨areaIndex (1,2,5),true,(187219/1000000)⟩⟩, .regular ⟨.polynomial 27,[164, 120, 39, 139, 30, 18, 112],⟨areaIndex (0,7,8),true,(105211/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[163, 8, 24, 140, 32, 77, 81],⟨areaIndex (1,5,9),true,(254247/1000000)⟩⟩, .regular ⟨.polynomial 28,[116, 110, 155, 9, 39, 1, 122],⟨areaIndex (0,5,9),false,(94111/200000)⟩⟩,
   .regular ⟨.polynomial 73,[38, 142, 32, 135, 3, 123, 111],⟨areaIndex (1,2,4),true,(500827/1000000)⟩⟩, .regular ⟨.polynomial 29,[115, 112, 41, 143, 2, 124, 11],⟨areaIndex (1,4,5),false,(35177/100000)⟩⟩,
   .regular ⟨.polynomial 29,[116, 113, 34, 12, 42, 144, 125],⟨areaIndex (1,5,9),false,(4591/10000)⟩⟩, .regular ⟨.polynomial 29,[35, 13, 43, 145, 4, 126, 114],⟨areaIndex (1,4,9),true,(152991/200000)⟩⟩,
   .regular ⟨.polynomial 29,[36, 14, 44, 146, 5, 127, 118],⟨areaIndex (5,7,8),true,(125983/1000000)⟩⟩, .regular ⟨.polynomial 74,[38, 125, 161, 24, 170, 72, 3],⟨areaIndex (0,7,9),true,(164331/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[5, 126, 38, 64, 9, 73, 68],⟨areaIndex (1,7,9),true,(188799/1000000)⟩⟩, .regular ⟨.polynomial 76,[29, 9, 142],⟨areaIndex (0,2,8),true,(171289/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(171289/500000)⟩, ⟨areaIndex (1,7,9),true,(188799/1000000)⟩, ⟨areaIndex (0,7,9),true,(164331/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(125983/1000000)⟩, ⟨areaIndex (1,4,9),true,(152991/200000)⟩, ⟨areaIndex (1,5,9),false,(4591/10000)⟩,
   ⟨areaIndex (1,4,5),false,(35177/100000)⟩, ⟨areaIndex (1,2,4),true,(500827/1000000)⟩, ⟨areaIndex (0,5,9),false,(94111/200000)⟩,
   ⟨areaIndex (1,5,9),true,(254247/1000000)⟩, ⟨areaIndex (0,7,8),true,(105211/1000000)⟩, ⟨areaIndex (1,2,5),true,(187219/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[166, 10, 29],⟨areaIndex (0,3,8),true,(150257/500000)⟩⟩, .regular ⟨.polynomial 77,[11, 3, 19],⟨areaIndex (0,8,9),true,(194441/500000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 152, 31],⟨areaIndex (1,3,8),true,(82347/250000)⟩⟩, .regular ⟨.polynomial 34,[27, 125, 132],⟨areaIndex (1,8,9),false,(69447/125000)⟩⟩,
   .regular ⟨.polynomial 35,[154, 5, 22],⟨areaIndex (1,8,9),true,(401139/1000000)⟩⟩, .regular ⟨.polynomial 37,[152, 18, 26],⟨areaIndex (2,4,5),true,(472811/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[44, 144, 42],⟨areaIndex (3,4,5),true,(98053/250000)⟩⟩, .regular ⟨.polynomial 78,[45, 36, 138],⟨areaIndex (3,4,7),true,(144891/500000)⟩⟩,
   .regular ⟨.polynomial 41,[139, 137, 26],⟨areaIndex (4,7,9),true,(15267/50000)⟩⟩, .regular ⟨.polynomial 79,[12, 137, 27],⟨areaIndex (5,8,9),true,(338323/1000000)⟩⟩,
   .support 80 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [57, 81] ⟨areaIndex (0,2,5),true,(4259/40000)⟩, .regular ⟨.polynomial 45,[4],⟨areaIndex (2,3,5),false,(151947/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(151947/250000)⟩, ⟨areaIndex (0,2,5),true,(4259/40000)⟩, ⟨areaIndex (5,8,9),true,(338323/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(15267/50000)⟩, ⟨areaIndex (3,4,7),true,(144891/500000)⟩, ⟨areaIndex (3,4,5),true,(98053/250000)⟩,
   ⟨areaIndex (2,4,5),true,(472811/1000000)⟩, ⟨areaIndex (1,8,9),true,(401139/1000000)⟩, ⟨areaIndex (1,8,9),false,(69447/125000)⟩,
   ⟨areaIndex (1,3,8),true,(82347/250000)⟩, ⟨areaIndex (0,8,9),true,(194441/500000)⟩, ⟨areaIndex (0,3,8),true,(150257/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[6],⟨areaIndex (2,3,4),false,(527189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,3,4, false⟩,[138, 142, 11, 38, 63, 153],⟨areaIndex (3,4,8),true,(19417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[137, 6, 26, 28, 187, 61, 178],⟨areaIndex (0,5,7),true,(154211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[138, 1, 39, 12, 174, 163, 60],⟨areaIndex (2,8,9),true,(3887/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,9, true⟩,[138, 7, 17, 28, 138],⟨areaIndex (1,7,9),false,(21423/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[139, 146, 12, 41, 175, 157],⟨areaIndex (3,4,8),true,(97723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[140, 147, 13, 42, 58, 66],⟨areaIndex (4,5,8),true,(107627/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[15, 37, 20, 169, 60, 44, 68],⟨areaIndex (0,4,7),true,(264249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,5, false⟩,[16, 38, 21, 170, 60, 1, 68],⟨areaIndex (4,5,7),true,(28679/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[8, 3, 167, 37, 32, 178, 61],⟨areaIndex (1,5,8),true,(115833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 161, 35, 39, 198, 197, 195],⟨areaIndex (0,1,7),true,(2653/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[143, 151, 14, 2, 187, 148],⟨areaIndex (0,4,7),false,(4661/12500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(4661/12500)⟩, ⟨areaIndex (0,1,7),true,(2653/25000)⟩, ⟨areaIndex (1,5,8),true,(115833/500000)⟩,
   ⟨areaIndex (4,5,7),true,(28679/100000)⟩, ⟨areaIndex (0,4,7),true,(264249/1000000)⟩, ⟨areaIndex (4,5,8),true,(107627/500000)⟩,
   ⟨areaIndex (3,4,8),true,(97723/1000000)⟩, ⟨areaIndex (1,7,9),false,(21423/62500)⟩, ⟨areaIndex (2,8,9),true,(3887/20000)⟩,
   ⟨areaIndex (0,5,7),true,(154211/1000000)⟩, ⟨areaIndex (3,4,8),true,(19417/200000)⟩, ⟨areaIndex (2,3,4),false,(527189/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,9, false⟩,[144, 152, 15, 3, 28, 33],⟨areaIndex (1,7,9),true,(199123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[145, 153, 16, 4, 145],⟨areaIndex (4,5,7),false,(87199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[146, 154, 17, 5, 146],⟨areaIndex (4,7,9),false,(183673/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[147, 155, 18, 6, 147],⟨areaIndex (5,7,9),false,(77503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,7, true⟩,[1, 46, 157, 159, 4, 30],⟨areaIndex (0,7,8),false,(5699/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, true⟩,[2, 47, 158, 160, 151, 12],⟨areaIndex (1,8,9),false,(264133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[3, 48, 159, 161, 9, 78],⟨areaIndex (4,5,8),true,(252527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,5,9, true⟩,[4, 49, 160, 162, 151, 3],⟨areaIndex (5,8,9),false,(204039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[0, 50, 160, 35, 21, 32, 55],⟨areaIndex (0,2,7),true,(162461/1000000)⟩⟩, .regular ⟨.polynomial 47,[43, 164],⟨areaIndex (0,3,4),true,(705061/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[165, 37],⟨areaIndex (4,5,9),true,(725833/1000000)⟩⟩, .regular ⟨.polynomial 81,[2, 15, 182],⟨areaIndex (0,2,4),true,(51971/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(51971/100000)⟩, ⟨areaIndex (4,5,9),true,(725833/1000000)⟩, ⟨areaIndex (0,3,4),true,(705061/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(162461/1000000)⟩, ⟨areaIndex (5,8,9),false,(204039/500000)⟩, ⟨areaIndex (4,5,8),true,(252527/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(264133/500000)⟩, ⟨areaIndex (0,7,8),false,(5699/40000)⟩, ⟨areaIndex (5,7,9),false,(77503/500000)⟩,
   ⟨areaIndex (4,7,9),false,(183673/500000)⟩, ⟨areaIndex (4,5,7),false,(87199/250000)⟩, ⟨areaIndex (1,7,9),true,(199123/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 49,[202, 21, 175],⟨areaIndex (0,3,5),true,(340211/1000000)⟩⟩, .regular ⟨.polynomial 82,[17, 39, 28],⟨areaIndex (0,4,9),true,(4587/6250)⟩⟩,
   .regular ⟨.polynomial 83,[188, 13, 56],⟨areaIndex (1,8,9),true,(411463/1000000)⟩⟩, .regular ⟨.polynomial 51,[185, 23, 168],⟨areaIndex (2,4,9),true,(7607/20000)⟩⟩,
   .regular ⟨.polynomial 4,[160, 9, 169],⟨areaIndex (5,8,9),false,(401609/1000000)⟩⟩, .regular ⟨.polynomial 84,[217, 3, 82, 64, 80],⟨areaIndex (0,1,9),true,(54521/500000)⟩⟩,
   .regular ⟨.polynomial 5,[215, 4, 0, 206, 50],⟨areaIndex (0,1,4),true,(83301/500000)⟩⟩, .regular ⟨.polynomial 6,[219, 47, 0, 202, 80],⟨areaIndex (0,1,9),true,(116901/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[217, 48, 0, 84, 49],⟨areaIndex (0,1,4),true,(203879/1000000)⟩⟩, .regular ⟨.polynomial 85,[218, 6, 1, 23, 50],⟨areaIndex (0,1,8),true,(142339/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 11, 210, 50, 171],⟨areaIndex (1,4,5),true,(62241/250000)⟩⟩, .regular ⟨.polynomial 8,[172, 53, 2, 12, 51],⟨areaIndex (0,4,5),false,(105643/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(105643/500000)⟩, ⟨areaIndex (1,4,5),true,(62241/250000)⟩, ⟨areaIndex (0,1,8),true,(142339/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(203879/1000000)⟩, ⟨areaIndex (0,1,9),true,(116901/1000000)⟩, ⟨areaIndex (0,1,4),true,(83301/500000)⟩,
   ⟨areaIndex (0,1,9),true,(54521/500000)⟩, ⟨areaIndex (5,8,9),false,(401609/1000000)⟩, ⟨areaIndex (2,4,9),true,(7607/20000)⟩,
   ⟨areaIndex (1,8,9),true,(411463/1000000)⟩, ⟨areaIndex (0,4,9),true,(4587/6250)⟩, ⟨areaIndex (0,3,5),true,(340211/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 86,[173, 35, 14, 8, 12],⟨areaIndex (3,4,9),false,(94201/250000)⟩⟩, .regular ⟨.polynomial 87,[1, 0, 174, 170, 14],⟨areaIndex (0,3,4),false,(804807/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[172, 24, 3, 41, 15],⟨areaIndex (1,4,7),false,(162511/500000)⟩⟩, .regular ⟨.polynomial 10,[30, 180, 16, 182, 24],⟨areaIndex (4,5,8),true,(256363/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[15, 0, 216, 190, 173],⟨areaIndex (0,5,8),true,(2613/15625)⟩⟩, .regular ⟨.polynomial 89,[1, 181, 18, 56, 12],⟨areaIndex (4,5,7),true,(17941/62500)⟩⟩,
   .regular ⟨.polynomial 59,[31, 57, 39, 204, 25],⟨areaIndex (1,5,7),true,(3039/15625)⟩⟩, .regular ⟨.polynomial 90,[31, 174, 40, 186, 1],⟨areaIndex (0,7,8),false,(141361/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[1, 187, 206, 2, 175],⟨areaIndex (1,4,7),true,(304063/1000000)⟩⟩, .regular ⟨.polynomial 61,[2, 188, 207, 3, 6],⟨areaIndex (5,7,8),true,(34447/250000)⟩⟩,
   .regular ⟨.polynomial 61,[7, 177, 3, 189, 208],⟨areaIndex (4,5,7),false,(40031/125000)⟩⟩, .regular ⟨.polynomial 62,[2, 187, 4, 50, 0],⟨areaIndex (1,7,9),true,(273741/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(273741/1000000)⟩, ⟨areaIndex (4,5,7),false,(40031/125000)⟩, ⟨areaIndex (5,7,8),true,(34447/250000)⟩,
   ⟨areaIndex (1,4,7),true,(304063/1000000)⟩, ⟨areaIndex (0,7,8),false,(141361/1000000)⟩, ⟨areaIndex (1,5,7),true,(3039/15625)⟩,
   ⟨areaIndex (4,5,7),true,(17941/62500)⟩, ⟨areaIndex (0,5,8),true,(2613/15625)⟩, ⟨areaIndex (4,5,8),true,(256363/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(162511/500000)⟩, ⟨areaIndex (0,3,4),false,(804807/1000000)⟩, ⟨areaIndex (3,4,9),false,(94201/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 91,[210, 51, 0, 191, 9],⟨areaIndex (7,8,9),true,(33139/200000)⟩⟩, .regular ⟨.polynomial 92,[15, 3, 8, 211, 5],⟨areaIndex (1,5,8),true,(248761/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 193, 212, 10, 181],⟨areaIndex (1,4,8),true,(318947/1000000)⟩⟩, .regular ⟨.polynomial 93,[33, 182, 213, 53, 2],⟨areaIndex (1,5,8),false,(69921/250000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 14, 12, 239, 1, 27, 17],⟨areaIndex (0,3,8),false,(312619/1000000)⟩⟩, .regular ⟨.polynomial 18,[18, 64, 13, 240, 2, 28, 1],⟨areaIndex (0,3,4),true,(49627/62500)⟩⟩,
   .regular ⟨.polynomial 94,[197, 241, 216, 0, 3, 232, 1],⟨areaIndex (1,4,7),true,(5876/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(5876/15625)⟩, ⟨areaIndex (0,3,4),true,(49627/62500)⟩, ⟨areaIndex (0,3,8),false,(312619/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(69921/250000)⟩, ⟨areaIndex (1,4,8),true,(318947/1000000)⟩, ⟨areaIndex (1,5,8),true,(248761/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(33139/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 16)
    (index := areaIndex (1,4,7)) (low := (5876/15625))
    (high := (162511/500000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RppmmpmStage0
