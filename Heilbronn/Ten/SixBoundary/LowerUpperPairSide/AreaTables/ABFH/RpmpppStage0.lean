module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) true, Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(137731587/500000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩,
   ⟨areaIndex (0,1,9),true,(50161107281/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (362268413/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (84536417/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4177914831/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (137731587/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (165392087/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (50161107281/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨8,1,2,7,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨9,2,3,5,7⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 0 3 2 5 7 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 0 4 1 2 7 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 0 4 1 3 5 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 4 1 3 5 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 4 1 5 8 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 4 1 7 8 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 4 2 3 5 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 4 2 3 5 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 0 4 2 5 8 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 0 4 2 7 8 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 4 3 5 7 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 0 4 5 7 8 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 5 2 7 8 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 0 7 2 3 5 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 7 2 3 5 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 7 2 5 8 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 9 1 4 7 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 1 4 0 2 5 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 4 0 3 5 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 4 2 3 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 4 2 5 7 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 4 2 5 7 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 13],⟨areaIndex (2,7,8),false,(124687/1000000)⟩⟩, .regular ⟨.polynomial 0,[1, 26],⟨areaIndex (7,8,9),false,(124687/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 50, 22],⟨areaIndex (0,5,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 27, 17],⟨areaIndex (2,5,8),false,(538537/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 31, 18],⟨areaIndex (2,8,9),false,(352537/1000000)⟩⟩, .regular ⟨.polynomial 3,[61, 52, 60, 57, 17],⟨areaIndex (0,2,5),true,(54147/500000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 35, 58, 44, 16],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩, .regular ⟨.polynomial 5,[63, 33, 1, 45, 17],⟨areaIndex (1,2,5),true,(110327/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 34, 19, 9, 10],⟨areaIndex (0,2,9),true,(69253/250000)⟩⟩, .regular ⟨.polynomial 7,[1, 41, 47, 42, 9],⟨areaIndex (1,2,3),true,(103241/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 36, 42, 41, 13],⟨areaIndex (2,4,9),true,(156851/1000000)⟩⟩, .regular ⟨.polynomial 9,[14, 6, 43, 38, 37],⟨areaIndex (2,3,8),false,(87561/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(87561/200000)⟩, ⟨areaIndex (2,4,9),true,(156851/1000000)⟩, ⟨areaIndex (1,2,3),true,(103241/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(69253/250000)⟩, ⟨areaIndex (1,2,5),true,(110327/1000000)⟩, ⟨areaIndex (1,2,4),true,(1691/15625)⟩,
   ⟨areaIndex (0,2,5),true,(54147/500000)⟩, ⟨areaIndex (2,8,9),false,(352537/1000000)⟩, ⟨areaIndex (2,5,8),false,(538537/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(508137/1000000)⟩, ⟨areaIndex (7,8,9),false,(124687/1000000)⟩, ⟨areaIndex (2,7,8),false,(124687/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[42, 38, 1, 39, 14],⟨areaIndex (2,8,9),true,(122851/1000000)⟩⟩, .regular ⟨.polynomial 11,[41, 0, 39, 38, 9],⟨areaIndex (2,7,9),true,(70531/500000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 2, 4, 34, 47],⟨areaIndex (1,3,8),false,(76351/125000)⟩⟩, .regular ⟨.polynomial 13,[48, 36, 47, 38, 19],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 14,[68, 37, 66, 5, 20],⟨areaIndex (0,4,9),true,(88483/250000)⟩⟩, .regular ⟨.polynomial 15,[69, 36, 62, 48, 25],⟨areaIndex (2,4,8),true,(41591/250000)⟩⟩,
   .regular ⟨.polynomial 16,[0, 39, 7, 40, 22],⟨areaIndex (4,8,9),true,(12279/125000)⟩⟩, .regular ⟨.polynomial 17,[11, 33, 55, 46, 19],⟨areaIndex (1,5,8),true,(140701/500000)⟩⟩,
   .regular ⟨.polynomial 18,[53, 34, 47, 4, 20],⟨areaIndex (3,5,8),true,(2831/15625)⟩⟩, .regular ⟨.polynomial 19,[64, 7, 63, 46, 19],⟨areaIndex (0,2,7),true,(174579/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[65, 37, 64, 38, 20],⟨areaIndex (0,5,7),true,(138731/500000)⟩⟩, .regular ⟨.polynomial 21,[63, 36, 58, 9, 22],⟨areaIndex (1,7,9),true,(174579/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(174579/1000000)⟩, ⟨areaIndex (0,5,7),true,(138731/500000)⟩, ⟨areaIndex (0,2,7),true,(174579/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(2831/15625)⟩, ⟨areaIndex (1,5,8),true,(140701/500000)⟩, ⟨areaIndex (4,8,9),true,(12279/125000)⟩,
   ⟨areaIndex (2,4,8),true,(41591/250000)⟩, ⟨areaIndex (0,4,9),true,(88483/250000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩,
   ⟨areaIndex (1,3,8),false,(76351/125000)⟩, ⟨areaIndex (2,7,9),true,(70531/500000)⟩, ⟨areaIndex (2,8,9),true,(122851/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[75, 38, 65, 51, 21],⟨areaIndex (2,8,9),true,(51063/250000)⟩⟩, .regular ⟨.polynomial 23,[64, 38, 60, 0, 24],⟨areaIndex (1,8,9),true,(22171/100000)⟩⟩,
   .regular ⟨.polynomial 24,[61, 7, 0, 43, 24],⟨areaIndex (1,4,8),true,(119317/500000)⟩⟩, .regular ⟨.polynomial 25,[18, 48, 10, 59, 28],⟨areaIndex (0,3,9),true,(191757/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 43, 70, 54, 35],⟨areaIndex (2,7,9),true,(161143/1000000)⟩⟩, .regular ⟨.polynomial 27,[36, 24, 20, 43, 55],⟨areaIndex (0,8,9),false,(40997/100000)⟩⟩,
   .regular ⟨.polynomial 28,[68, 14, 66, 62, 30],⟨areaIndex (1,3,9),true,(119781/1000000)⟩⟩, .regular ⟨.polynomial 29,[63, 49, 57, 52, 32],⟨areaIndex (3,5,9),true,(3683/12500)⟩⟩,
   .regular ⟨.polynomial 30,[64, 47, 3, 0, 32],⟨areaIndex (3,7,9),true,(50671/500000)⟩⟩, .regular ⟨.polynomial 31,[61, 5, 48, 86, 59, 82, 42],⟨areaIndex (2,7,9),true,(198451/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[74, 79, 69, 86, 73, 80, 46],⟨areaIndex (2,7,8),true,(97943/1000000)⟩⟩, .regular ⟨.polynomial 32,[75, 80, 70, 87, 74, 81, 34],⟨areaIndex (0,1,4),true,(656363/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(656363/1000000)⟩, ⟨areaIndex (2,7,8),true,(97943/1000000)⟩, ⟨areaIndex (2,7,9),true,(198451/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(50671/500000)⟩, ⟨areaIndex (3,5,9),true,(3683/12500)⟩, ⟨areaIndex (1,3,9),true,(119781/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(40997/100000)⟩, ⟨areaIndex (2,7,9),true,(161143/1000000)⟩, ⟨areaIndex (0,3,9),true,(191757/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(119317/500000)⟩, ⟨areaIndex (1,8,9),true,(22171/100000)⟩, ⟨areaIndex (2,8,9),true,(51063/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[73, 81, 15, 0, 16, 86, 21],⟨areaIndex (0,4,5),true,(4289/10000)⟩⟩, .regular ⟨.polynomial 34,[5, 1, 73, 87, 6, 0, 43],⟨areaIndex (0,4,9),true,(221371/500000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 0, 52, 2, 74, 83, 46],⟨areaIndex (1,8,9),true,(40303/125000)⟩⟩, .regular ⟨.polynomial 36,[37, 51, 0, 85, 15, 84, 74],⟨areaIndex (0,4,9),false,(623281/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[75, 2, 1, 86, 16, 85, 38],⟨areaIndex (0,1,4),true,(28037/40000)⟩⟩, .regular ⟨.polynomial 37,[74, 86, 20, 93, 68, 91, 29],⟨areaIndex (0,4,5),true,(612429/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 94, 68, 92, 74, 0, 2],⟨areaIndex (2,3,5),true,(730107/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 95, 69, 93, 75, 1, 46],⟨areaIndex (0,4,9),true,(486459/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[39, 52, 58, 96, 70, 89, 0],⟨areaIndex (2,5,8),false,(296947/1000000)⟩⟩, .regular ⟨.polynomial 39,[40, 53, 72, 1, 71, 90, 59],⟨areaIndex (0,2,4),false,(196969/250000)⟩⟩,
   .regular ⟨.polynomial 39,[73, 2, 60, 98, 72, 91, 54],⟨areaIndex (2,8,9),true,(68257/200000)⟩⟩, .regular ⟨.polynomial 39,[74, 3, 61, 99, 73, 92, 42],⟨areaIndex (0,4,5),true,(93893/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(93893/125000)⟩, ⟨areaIndex (2,8,9),true,(68257/200000)⟩, ⟨areaIndex (0,2,4),false,(196969/250000)⟩,
   ⟨areaIndex (2,5,8),false,(296947/1000000)⟩, ⟨areaIndex (0,4,9),true,(486459/1000000)⟩, ⟨areaIndex (2,3,5),true,(730107/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(612429/1000000)⟩, ⟨areaIndex (0,1,4),true,(28037/40000)⟩, ⟨areaIndex (0,4,9),false,(623281/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(40303/125000)⟩, ⟨areaIndex (0,4,9),true,(221371/500000)⟩, ⟨areaIndex (0,4,5),true,(4289/10000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 40,[46, 2, 1, 94, 14, 93, 13],⟨areaIndex (0,4,9),false,(98103/200000)⟩⟩, .regular ⟨.polynomial 40,[47, 3, 14, 5, 15, 94, 95],⟨areaIndex (2,8,9),false,(86389/250000)⟩⟩,
   .regular ⟨.polynomial 40,[48, 4, 15, 6, 3, 96, 95],⟨areaIndex (2,7,9),false,(101361/500000)⟩⟩, .regular ⟨.polynomial 41,[66, 101, 18, 3, 19, 97, 2],⟨areaIndex (3,5,7),true,(369743/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[50, 60, 66, 98, 67, 97, 8],⟨areaIndex (5,7,8),false,(1597/12500)⟩⟩, .regular ⟨.polynomial 43,[18, 97, 6, 30, 2, 50, 51],⟨areaIndex (0,2,5),true,(239221/500000)⟩⟩,
   .regular ⟨.polynomial 43,[52, 65, 3, 51, 19, 98, 7],⟨areaIndex (0,5,7),false,(386141/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 98, 34, 33, 82, 104, 43],⟨areaIndex (0,5,7),true,(143303/500000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 34, 82, 105, 88, 0, 59],⟨areaIndex (0,7,9),true,(6099/40000)⟩⟩, .regular ⟨.polynomial 46,[7, 2, 84, 0, 83, 100, 71],⟨areaIndex (0,2,7),false,(283343/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[85, 1, 72, 36, 84, 101, 8],⟨areaIndex (0,5,7),true,(356869/1000000)⟩⟩, .regular ⟨.polynomial 47,[76, 113, 94, 15, 32, 2, 29],⟨areaIndex (1,4,7),true,(221861/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(221861/1000000)⟩, ⟨areaIndex (0,5,7),true,(356869/1000000)⟩, ⟨areaIndex (0,2,7),false,(283343/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(6099/40000)⟩, ⟨areaIndex (0,5,7),true,(143303/500000)⟩, ⟨areaIndex (0,5,7),false,(386141/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(239221/500000)⟩, ⟨areaIndex (5,7,8),false,(1597/12500)⟩, ⟨areaIndex (3,5,7),true,(369743/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(101361/500000)⟩, ⟨areaIndex (2,8,9),false,(86389/250000)⟩, ⟨areaIndex (0,4,9),false,(98103/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 48,[2, 65, 88, 19, 1, 53, 6],⟨areaIndex (1,4,7),false,(152559/500000)⟩⟩, .regular ⟨.polynomial 48,[3, 66, 7, 1, 89, 20, 2],⟨areaIndex (1,2,4),false,(219843/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 2, 90, 21, 3, 55, 4],⟨areaIndex (1,4,5),true,(740993/1000000)⟩⟩, .regular ⟨.polynomial 49,[11, 22, 112, 0, 72, 2, 8],⟨areaIndex (1,3,4),true,(154163/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[32, 57, 90, 0, 96, 1, 67],⟨areaIndex (1,4,9),true,(55531/250000)⟩⟩, .regular ⟨.polynomial 51,[93, 38, 30, 2, 12, 3, 20],⟨areaIndex (1,4,7),true,(112277/500000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 71, 81, 59, 92, 0, 1],⟨areaIndex (2,5,7),false,(0)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(0)⟩, ⟨areaIndex (1,4,7),true,(112277/500000)⟩, ⟨areaIndex (1,4,9),true,(55531/250000)⟩,
   ⟨areaIndex (1,3,4),true,(154163/1000000)⟩, ⟨areaIndex (1,4,5),true,(740993/1000000)⟩, ⟨areaIndex (1,2,4),false,(219843/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(152559/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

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
  exact false_of_endpoints (l := 95) (u := 0)
    (index := areaIndex (2,5,7)) (low := (93/1000))
    (high := (0)) hb6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RpmpppStage0
