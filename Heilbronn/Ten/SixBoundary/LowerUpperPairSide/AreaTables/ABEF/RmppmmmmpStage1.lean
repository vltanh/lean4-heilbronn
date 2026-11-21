module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(16319/31250)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(181481/250000)), ((212863/1000000),(354273/500000)), ((76939/200000),(907/1000)), ((508943/1000000),(907/1000)), ((405661/500000),(1)), ((119863/1000000),(597817/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(189479336569/250000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(386629186879/500000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,1,9),false,(566106812227/1000000000000)⟩,
   ⟨areaIndex (0,1,8),false,(87131755697/125000000000)⟩, ⟨areaIndex (0,1,4),false,(3650424063/6250000000)⟩, ⟨areaIndex (0,1,3),false,(93202423697/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,9),true,(48623744443/500000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (189479336569/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (386629186879/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (566106812227/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (87131755697/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (3650424063/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (93202423697/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (48623744443/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 7 1 4 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 7 3 4 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 4 3 5 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 0 4 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 5 1 4 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 5 2 4 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 8 0 4 5 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 9 2 3 5 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (4,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,8,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,5,8) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,4,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (2,5,8) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,4,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨8,0,1,7,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨9,0,1,4,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 3 1 4 7 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 1 8 0 3 7 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 5 8 0 3 4 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,1,3,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,7,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,4,7,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (3,4,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms58 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,5,7,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,4,8) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,3,5,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (1,3,5) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,1,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,1,8,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,1,4,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨9,0,2,4,8⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 0 7 1 2 4 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,2,4,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 45],⟨areaIndex (4,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 45, 15],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 45, 15],⟨areaIndex (0,4,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 40, 24],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 41, 17],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 5,[59, 53, 56, 54, 15],⟨areaIndex (0,5,9),true,(31497/250000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 25, 45, 27, 7],⟨areaIndex (1,3,8),true,(176747/1000000)⟩⟩, .regular ⟨.polynomial 7,[62, 30, 56, 47, 14],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 21, 56, 45, 11],⟨areaIndex (0,4,8),true,(227501/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 22, 46, 29, 12],⟨areaIndex (3,4,8),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 24, 54, 32, 8],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 11,[49, 29, 44, 33, 10],⟨areaIndex (1,3,7),true,(12343/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(12343/100000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (3,4,8),true,(101183/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(227501/1000000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (1,3,8),true,(176747/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(31497/250000)⟩, ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩,
   ⟨areaIndex (0,4,8),false,(508137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩, ⟨areaIndex (4,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 31, 46, 2, 8],⟨areaIndex (4,5,8),true,(51863/500000)⟩⟩, .regular ⟨.polynomial 13,[54, 33, 49, 44, 15],⟨areaIndex (1,3,9),true,(23663/250000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 58, 27, 67, 50, 59, 9],⟨areaIndex (0,4,7),true,(11863/62500)⟩⟩, .regular ⟨.polynomial 15,[38, 59, 31, 65, 35, 62, 13],⟨areaIndex (3,5,9),true,(119147/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 52, 33, 8, 0, 53, 20],⟨areaIndex (5,8,9),true,(6043/50000)⟩⟩, .regular ⟨.polynomial 17,[30, 70, 60, 55, 65, 50, 14],⟨areaIndex (1,7,9),true,(1951/10000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 2, 31, 57, 54, 37, 19],⟨areaIndex (1,8,9),true,(46733/200000)⟩⟩, .regular ⟨.polynomial 19,[47, 3, 32, 51, 46, 38, 20],⟨areaIndex (2,8,9),true,(32409/250000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 37, 14, 10, 68, 39, 20],⟨areaIndex (0,3,8),true,(28347/250000)⟩⟩, .regular ⟨.polynomial 21,[53, 34, 40, 48, 46, 41, 21],⟨areaIndex (2,3,8),true,(11951/100000)⟩⟩,
   .regular ⟨.polynomial 22,[72, 66, 11],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 23,[14, 28, 36],⟨areaIndex (0,8,9),false,(139909/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(139909/250000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (2,3,8),true,(11951/100000)⟩,
   ⟨areaIndex (0,3,8),true,(28347/250000)⟩, ⟨areaIndex (2,8,9),true,(32409/250000)⟩, ⟨areaIndex (1,8,9),true,(46733/200000)⟩,
   ⟨areaIndex (1,7,9),true,(1951/10000)⟩, ⟨areaIndex (5,8,9),true,(6043/50000)⟩, ⟨areaIndex (3,5,9),true,(119147/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(11863/62500)⟩, ⟨areaIndex (1,3,9),true,(23663/250000)⟩, ⟨areaIndex (4,5,8),true,(51863/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[27, 5, 37],⟨areaIndex (1,4,8),false,(14191/25000)⟩⟩, .regular ⟨.polynomial 25,[3, 53, 15],⟨areaIndex (2,3,4),true,(313693/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[54, 6, 39],⟨areaIndex (2,4,9),true,(78909/250000)⟩⟩, .regular ⟨.polynomial 27,[17, 46, 14],⟨areaIndex (3,4,5),true,(297909/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 41, 11],⟨areaIndex (4,5,9),true,(158793/500000)⟩⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [81, 5] ⟨areaIndex (0,1,9),true,(31593/250000)⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [82, 5] ⟨areaIndex (0,1,4),true,(124189/1000000)⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (2,3,5),false,(702091/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(686307/1000000)⟩⟩, .regular ⟨.polynomial 32,[63],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[45, 22, 84, 87, 80, 68, 53],⟨areaIndex (5,7,8),true,(116199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[44, 68, 80, 88, 12, 21, 52],⟨areaIndex (3,7,9),true,(119253/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(119253/1000000)⟩, ⟨areaIndex (5,7,8),true,(116199/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(686307/1000000)⟩, ⟨areaIndex (2,3,5),false,(702091/1000000)⟩, ⟨areaIndex (0,1,4),true,(124189/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(31593/250000)⟩, ⟨areaIndex (4,5,9),true,(158793/500000)⟩, ⟨areaIndex (3,4,5),true,(297909/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(78909/250000)⟩, ⟨areaIndex (2,3,4),true,(313693/1000000)⟩, ⟨areaIndex (1,4,8),false,(14191/25000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[42, 0, 80, 86, 85, 8, 7],⟨areaIndex (4,5,7),true,(2246/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[42, 51, 81, 22, 93, 79, 78],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[43, 51, 81, 29, 48, 46],⟨areaIndex (0,1,8),false,(51771/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[44, 52, 82, 30, 8, 42],⟨areaIndex (1,4,8),false,(100639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[44, 30, 77, 33, 81, 71, 13],⟨areaIndex (2,8,9),true,(137/1000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[1, 56, 74, 79, 51, 38],⟨areaIndex (0,4,7),false,(57761/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[45, 56, 24, 80, 96, 91, 36],⟨areaIndex (0,5,7),true,(9643/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[46, 56, 24, 80, 12, 91],⟨areaIndex (0,4,8),true,(14339/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[47, 57, 25, 81, 98, 93, 38],⟨areaIndex (0,5,8),true,(103291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[48, 58, 26, 82, 15, 50],⟨areaIndex (0,8,9),false,(500889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[49, 59, 27, 83, 38, 17],⟨areaIndex (4,5,8),true,(55299/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[13, 37, 75, 25, 15, 14],⟨areaIndex (2,5,8),false,(300473/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(300473/500000)⟩, ⟨areaIndex (4,5,8),true,(55299/500000)⟩, ⟨areaIndex (0,8,9),false,(500889/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(103291/1000000)⟩, ⟨areaIndex (0,4,8),true,(14339/62500)⟩, ⟨areaIndex (0,5,7),true,(9643/100000)⟩,
   ⟨areaIndex (0,4,7),false,(57761/125000)⟩, ⟨areaIndex (2,8,9),true,(137/1000)⟩, ⟨areaIndex (1,4,8),false,(100639/200000)⟩,
   ⟨areaIndex (0,1,8),false,(51771/100000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (4,5,7),true,(2246/15625)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 13, 72, 74, 104, 102, 100],⟨areaIndex (0,1,7),true,(15223/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[50, 2, 68, 39, 99, 34, 6],⟨areaIndex (0,7,8),true,(109009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[51, 3, 69, 40, 90, 89],⟨areaIndex (1,3,8),true,(7303/40000)⟩⟩, .regular ⟨.polynomial 0,[1, 66],⟨areaIndex (0,4,9),true,(708859/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 2, 85],⟨areaIndex (0,1,8),true,(323793/1000000)⟩⟩, .regular ⟨.polynomial 34,[32, 9, 43],⟨areaIndex (0,3,4),true,(88799/200000)⟩⟩,
   .regular ⟨.polynomial 35,[104, 98, 18],⟨areaIndex (0,3,9),true,(305253/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 99, 67],⟨areaIndex (0,8,9),true,(295009/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 94, 85],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 38,[92, 90, 22],⟨areaIndex (1,5,8),true,(302199/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[87, 84, 21],⟨areaIndex (2,4,5),true,(20609/62500)⟩⟩, .regular ⟨.polynomial 40,[87, 18, 72],⟨areaIndex (2,4,9),true,(323/1000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(323/1000)⟩, ⟨areaIndex (2,4,5),true,(20609/62500)⟩, ⟨areaIndex (1,5,8),true,(302199/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,8,9),true,(295009/1000000)⟩, ⟨areaIndex (0,3,9),true,(305253/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(88799/200000)⟩, ⟨areaIndex (0,1,8),true,(323793/1000000)⟩, ⟨areaIndex (0,4,9),true,(708859/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(7303/40000)⟩, ⟨areaIndex (0,7,8),true,(109009/1000000)⟩, ⟨areaIndex (0,1,7),true,(15223/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[86, 84, 25],⟨areaIndex (2,5,8),true,(302199/1000000)⟩⟩, .regular ⟨.polynomial 42,[51, 80, 14],⟨areaIndex (3,4,5),true,(304781/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 75, 45],⟨areaIndex (4,5,9),true,(162229/500000)⟩⟩, .regular ⟨.polynomial 5,[117, 11, 33, 112, 73],⟨areaIndex (0,5,9),true,(2078/15625)⟩⟩,
   .regular ⟨.polynomial 44,[7, 50, 105, 104, 67],⟨areaIndex (1,2,3),true,(103779/1000000)⟩⟩, .regular ⟨.polynomial 45,[105, 98, 14, 103, 25],⟨areaIndex (1,3,7),true,(162007/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 86, 106, 97, 32],⟨areaIndex (1,3,9),true,(102903/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 5, 116, 107, 74],⟨areaIndex (1,4,5),true,(60313/500000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 81, 16, 105, 71],⟨areaIndex (0,4,8),true,(11703/50000)⟩⟩, .regular ⟨.polynomial 47,[19, 50, 13, 102, 30],⟨areaIndex (7,8,9),true,(20439/200000)⟩⟩,
   .regular ⟨.polynomial 48,[107, 53, 12, 83, 65],⟨areaIndex (4,5,8),true,(3699/31250)⟩⟩, .regular ⟨.polynomial 49,[41, 84, 15, 107, 76],⟨areaIndex (1,8,9),true,(245971/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(245971/1000000)⟩, ⟨areaIndex (4,5,8),true,(3699/31250)⟩, ⟨areaIndex (7,8,9),true,(20439/200000)⟩,
   ⟨areaIndex (0,4,8),true,(11703/50000)⟩, ⟨areaIndex (1,4,5),true,(60313/500000)⟩, ⟨areaIndex (1,3,9),true,(102903/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(162007/1000000)⟩, ⟨areaIndex (1,2,3),true,(103779/1000000)⟩, ⟨areaIndex (0,5,9),true,(2078/15625)⟩,
   ⟨areaIndex (4,5,9),true,(162229/500000)⟩, ⟨areaIndex (3,4,5),true,(304781/1000000)⟩, ⟨areaIndex (2,5,8),true,(302199/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[110, 51, 105, 18, 109, 122, 83],⟨areaIndex (4,7,8),true,(326/3125)⟩⟩, .regular ⟨.polynomial 14,[110, 117, 86, 24, 109, 23, 68],⟨areaIndex (0,4,7),true,(43241/200000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 118, 11, 124, 94, 31, 32],⟨areaIndex (3,5,9),true,(2282/15625)⟩⟩, .regular ⟨.polynomial 17,[88, 26, 19, 113, 23, 108, 72],⟨areaIndex (1,7,9),true,(103009/500000)⟩⟩,
   .regular ⟨.polynomial 51,[126, 4, 120, 25, 21, 109, 37],⟨areaIndex (3,7,9),true,(131817/1000000)⟩⟩, .regular ⟨.polynomial 18,[114, 2, 90, 116, 113, 96, 78],⟨areaIndex (1,8,9),true,(61629/250000)⟩⟩,
   .regular ⟨.polynomial 19,[106, 3, 91, 110, 18, 97, 79],⟨areaIndex (2,8,9),true,(70463/500000)⟩⟩, .regular ⟨.polynomial 21,[111, 92, 98, 19, 18, 99, 79],⟨areaIndex (2,3,8),true,(25551/200000)⟩⟩,
   .regular ⟨.polynomial 52,[100, 35, 28, 99, 25, 9, 87],⟨areaIndex (5,8,9),true,(65773/500000)⟩⟩, .regular ⟨.polynomial 53,[32, 131, 15],⟨areaIndex (0,1,3),true,(376791/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[132, 126, 5],⟨areaIndex (0,3,9),true,(317817/1000000)⟩⟩, .regular ⟨.polynomial 54,[33, 127, 13],⟨areaIndex (0,8,9),true,(76051/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(76051/250000)⟩, ⟨areaIndex (0,3,9),true,(317817/1000000)⟩, ⟨areaIndex (0,1,3),true,(376791/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(65773/500000)⟩, ⟨areaIndex (2,3,8),true,(25551/200000)⟩, ⟨areaIndex (2,8,9),true,(70463/500000)⟩,
   ⟨areaIndex (1,8,9),true,(61629/250000)⟩, ⟨areaIndex (3,7,9),true,(131817/1000000)⟩, ⟨areaIndex (1,7,9),true,(103009/500000)⟩,
   ⟨areaIndex (3,5,9),true,(2282/15625)⟩, ⟨areaIndex (0,4,7),true,(43241/200000)⟩, ⟨areaIndex (4,7,8),true,(326/3125)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[122, 117, 11],⟨areaIndex (1,4,8),true,(3629/12500)⟩⟩, .regular ⟨.polynomial 24,[0, 88, 98],⟨areaIndex (1,8,9),false,(102197/200000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 114, 76],⟨areaIndex (2,3,4),true,(160969/500000)⟩⟩, .regular ⟨.polynomial 26,[115, 8, 100],⟨areaIndex (2,4,9),true,(163463/500000)⟩⟩,
   .regular ⟨.polynomial 27,[78, 107, 17],⟨areaIndex (3,4,5),true,(312551/1000000)⟩⟩, .regular ⟨.polynomial 56,[79, 107, 16],⟨areaIndex (3,4,7),true,(298503/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 103, 9],⟨areaIndex (4,5,9),true,(171457/500000)⟩⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [38, 45] ⟨areaIndex (0,1,9),true,(33051/200000)⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [39, 52] ⟨areaIndex (0,1,4),true,(6581/40000)⟩, .support 57 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [3, 94] ⟨areaIndex (3,5,7),true,(64043/500000)⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (2,3,5),false,(687449/1000000)⟩⟩, .regular ⟨.polynomial 32,[36],⟨areaIndex (2,3,4),false,(41891/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(41891/62500)⟩, ⟨areaIndex (2,3,5),false,(687449/1000000)⟩, ⟨areaIndex (3,5,7),true,(64043/500000)⟩,
   ⟨areaIndex (0,1,4),true,(6581/40000)⟩, ⟨areaIndex (0,1,9),true,(33051/200000)⟩, ⟨areaIndex (4,5,9),true,(171457/500000)⟩,
   ⟨areaIndex (3,4,7),true,(298503/1000000)⟩, ⟨areaIndex (3,4,5),true,(312551/1000000)⟩, ⟨areaIndex (2,4,9),true,(163463/500000)⟩,
   ⟨areaIndex (2,3,4),true,(160969/500000)⟩, ⟨areaIndex (1,8,9),false,(102197/200000)⟩, ⟨areaIndex (1,4,8),true,(3629/12500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[107, 30, 146, 47, 51, 38, 115],⟨areaIndex (5,7,8),true,(121329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[58, 130, 47, 48, 14, 30, 114],⟨areaIndex (3,7,9),true,(13547/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[59, 131, 48, 49, 46, 134, 111],⟨areaIndex (4,7,9),true,(330177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[60, 132, 49, 50, 15, 21],⟨areaIndex (7,8,9),true,(13319/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[105, 1, 144, 26, 156, 43, 141],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[106, 114, 17, 32, 106],⟨areaIndex (0,4,8),false,(482933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[107, 115, 18, 33, 9, 105],⟨areaIndex (1,4,8),false,(473323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[108, 116, 19, 34, 11, 139],⟨areaIndex (1,8,9),true,(25733/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[58, 4, 148, 54, 153, 33, 13],⟨areaIndex (4,5,7),true,(152099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[2, 32, 138, 143, 115, 3],⟨areaIndex (0,4,7),false,(224719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[3, 33, 139, 144, 41, 19, 26],⟨areaIndex (2,3,7),true,(75677/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[4, 34, 140, 145, 148, 19, 28],⟨areaIndex (2,7,9),true,(148379/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(148379/1000000)⟩, ⟨areaIndex (2,3,7),true,(75677/500000)⟩, ⟨areaIndex (0,4,7),false,(224719/500000)⟩,
   ⟨areaIndex (4,5,7),true,(152099/1000000)⟩, ⟨areaIndex (1,8,9),true,(25733/100000)⟩, ⟨areaIndex (1,4,8),false,(473323/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(482933/1000000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (7,8,9),true,(13319/125000)⟩,
   ⟨areaIndex (4,7,9),true,(330177/1000000)⟩, ⟨areaIndex (3,7,9),true,(13547/100000)⟩, ⟨areaIndex (5,7,8),true,(121329/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[111, 9, 32, 146, 162, 157, 44],⟨areaIndex (0,5,7),true,(48579/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[112, 122, 5, 24, 119, 117],⟨areaIndex (0,1,8),false,(207/400)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[113, 123, 6, 25, 164, 159, 46],⟨areaIndex (0,5,8),true,(52991/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[114, 124, 7, 26, 19, 116],⟨areaIndex (0,8,9),false,(97141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[115, 125, 8, 27, 152, 132],⟨areaIndex (3,4,8),true,(2559/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[116, 126, 9, 28, 45, 22],⟨areaIndex (4,5,8),true,(15483/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 20, 140, 7, 170, 32, 168],⟨areaIndex (0,1,7),true,(2053/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[20, 21, 141, 8, 19, 116],⟨areaIndex (3,4,7),false,(560599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[117, 2, 135, 3, 166, 42, 7],⟨areaIndex (0,7,8),true,(113347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[118, 3, 136, 4, 157, 156],⟨areaIndex (1,3,8),true,(183413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 45, 136, 5, 149, 30, 10],⟨areaIndex (2,8,9),true,(70959/500000)⟩⟩, .regular ⟨.polynomial 0,[2, 46],⟨areaIndex (0,4,9),true,(724517/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(724517/1000000)⟩, ⟨areaIndex (2,8,9),true,(70959/500000)⟩, ⟨areaIndex (1,3,8),true,(183413/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(113347/1000000)⟩, ⟨areaIndex (3,4,7),false,(560599/1000000)⟩, ⟨areaIndex (0,1,7),true,(2053/15625)⟩,
   ⟨areaIndex (4,5,8),true,(15483/125000)⟩, ⟨areaIndex (3,4,8),true,(2559/25000)⟩, ⟨areaIndex (0,8,9),false,(97141/200000)⟩,
   ⟨areaIndex (0,5,8),true,(52991/500000)⟩, ⟨areaIndex (0,1,8),false,(207/400)⟩, ⟨areaIndex (0,5,7),true,(48579/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 0,[125, 3],⟨areaIndex (4,7,8),false,(12997/50000)⟩⟩, .regular ⟨.polynomial 58,[154, 21],⟨areaIndex (1,4,9),true,(353201/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 5, 155],⟨areaIndex (0,1,8),true,(337739/1000000)⟩⟩, .regular ⟨.polynomial 35,[173, 167, 25],⟨areaIndex (0,3,9),true,(32147/100000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 168, 24],⟨areaIndex (0,8,9),true,(312899/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 163, 154],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 38,[161, 159, 29],⟨areaIndex (1,5,8),true,(307329/1000000)⟩⟩, .regular ⟨.polynomial 39,[156, 153, 22],⟨areaIndex (2,4,5),true,(338099/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[156, 9, 141],⟨areaIndex (2,4,9),true,(163959/500000)⟩⟩, .regular ⟨.polynomial 41,[155, 153, 32],⟨areaIndex (2,5,8),true,(307329/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 149, 16],⟨areaIndex (3,4,5),true,(39903/125000)⟩⟩, .regular ⟨.polynomial 43,[17, 144, 50],⟨areaIndex (4,5,9),true,(34841/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(34841/100000)⟩, ⟨areaIndex (3,4,5),true,(39903/125000)⟩, ⟨areaIndex (2,5,8),true,(307329/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(163959/500000)⟩, ⟨areaIndex (2,4,5),true,(338099/1000000)⟩, ⟨areaIndex (1,5,8),true,(307329/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(30073/100000)⟩, ⟨areaIndex (0,8,9),true,(312899/1000000)⟩, ⟨areaIndex (0,3,9),true,(32147/100000)⟩,
   ⟨areaIndex (0,1,8),true,(337739/1000000)⟩, ⟨areaIndex (1,4,9),true,(353201/500000)⟩, ⟨areaIndex (4,7,8),false,(12997/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[186, 12, 40, 181, 142],⟨areaIndex (0,5,9),true,(35419/250000)⟩⟩, .regular ⟨.polynomial 44,[7, 66, 174, 173, 136],⟨areaIndex (1,2,3),true,(106773/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[174, 167, 16, 172, 31],⟨areaIndex (1,3,7),true,(43099/250000)⟩⟩, .regular ⟨.polynomial 46,[1, 155, 175, 166, 39],⟨areaIndex (1,3,9),true,(111109/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[43, 4, 185, 14, 141],⟨areaIndex (1,4,5),true,(13977/100000)⟩⟩, .regular ⟨.polynomial 8,[44, 150, 17, 52, 140],⟨areaIndex (0,4,8),true,(25231/100000)⟩⟩,
   .regular ⟨.polynomial 60,[176, 41, 171, 33, 17],⟨areaIndex (1,5,7),true,(3913/40000)⟩⟩, .regular ⟨.polynomial 61,[1, 172, 22, 54, 29],⟨areaIndex (4,7,8),true,(10893/100000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 36, 15, 173, 30],⟨areaIndex (7,8,9),true,(112593/1000000)⟩⟩, .regular ⟨.polynomial 48,[56, 60, 14, 154, 55],⟨areaIndex (4,5,8),true,(130673/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[50, 155, 17, 20, 147],⟨areaIndex (1,8,9),true,(53719/200000)⟩⟩, .regular ⟨.polynomial 14,[58, 187, 156, 28, 21, 26, 57],⟨areaIndex (0,4,7),true,(116723/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(116723/500000)⟩, ⟨areaIndex (1,8,9),true,(53719/200000)⟩, ⟨areaIndex (4,5,8),true,(130673/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(112593/1000000)⟩, ⟨areaIndex (4,7,8),true,(10893/100000)⟩, ⟨areaIndex (1,5,7),true,(3913/40000)⟩,
   ⟨areaIndex (0,4,8),true,(25231/100000)⟩, ⟨areaIndex (1,4,5),true,(13977/100000)⟩, ⟨areaIndex (1,3,9),true,(111109/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(43099/250000)⟩, ⟨areaIndex (1,2,3),true,(106773/1000000)⟩, ⟨areaIndex (0,5,9),true,(35419/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 15,[13, 188, 12, 194, 164, 35, 38],⟨areaIndex (3,5,9),true,(79127/500000)⟩⟩, .regular ⟨.polynomial 17,[158, 30, 20, 183, 25, 178, 43],⟨areaIndex (1,7,9),true,(225081/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[196, 3, 190, 28, 22, 179, 36],⟨areaIndex (3,7,9),true,(139001/1000000)⟩⟩, .regular ⟨.polynomial 19,[175, 2, 160, 179, 18, 166, 148],⟨areaIndex (2,8,9),true,(143653/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[180, 161, 167, 19, 18, 168, 148],⟨areaIndex (2,3,8),true,(32247/250000)⟩⟩, .regular ⟨.polynomial 52,[169, 38, 29, 168, 25, 7, 156],⟨areaIndex (5,8,9),true,(70239/500000)⟩⟩,
   .regular ⟨.polynomial 53,[35, 200, 15],⟨areaIndex (0,1,3),true,(99197/250000)⟩⟩, .regular ⟨.polynomial 22,[201, 195, 4],⟨areaIndex (0,3,9),true,(325001/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[35, 196, 11],⟨areaIndex (0,8,9),true,(15947/50000)⟩⟩, .regular ⟨.polynomial 55,[191, 186, 13],⟨areaIndex (1,4,8),true,(29493/100000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 157, 167],⟨areaIndex (1,8,9),false,(4051/8000)⟩⟩, .regular ⟨.polynomial 62,[16, 188, 58],⟨areaIndex (1,5,8),true,(156077/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(156077/500000)⟩, ⟨areaIndex (1,8,9),false,(4051/8000)⟩, ⟨areaIndex (1,4,8),true,(29493/100000)⟩,
   ⟨areaIndex (0,8,9),true,(15947/50000)⟩, ⟨areaIndex (0,3,9),true,(325001/1000000)⟩, ⟨areaIndex (0,1,3),true,(99197/250000)⟩,
   ⟨areaIndex (5,8,9),true,(70239/500000)⟩, ⟨areaIndex (2,3,8),true,(32247/250000)⟩, ⟨areaIndex (2,8,9),true,(143653/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(139001/1000000)⟩, ⟨areaIndex (1,7,9),true,(225081/1000000)⟩, ⟨areaIndex (3,5,9),true,(79127/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[7, 184, 43],⟨areaIndex (2,3,4),true,(81087/250000)⟩⟩, .regular ⟨.polynomial 26,[185, 9, 170],⟨areaIndex (2,4,9),true,(329653/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[45, 177, 16],⟨areaIndex (3,4,5),true,(326033/1000000)⟩⟩, .regular ⟨.polynomial 56,[46, 177, 19],⟨areaIndex (3,4,7),true,(30429/100000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 173, 10],⟨areaIndex (4,5,9),true,(364151/1000000)⟩⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [38, 49] ⟨areaIndex (0,1,9),true,(35477/200000)⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [39, 59] ⟨areaIndex (0,1,4),true,(181473/1000000)⟩, .support 57 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [3, 164] ⟨areaIndex (3,5,7),true,(130569/1000000)⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (2,3,5),false,(673967/1000000)⟩⟩, .regular ⟨.polynomial 32,[37],⟨areaIndex (2,3,4),false,(661901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[177, 31, 216, 51, 55, 10, 185],⟨areaIndex (5,7,8),true,(15417/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[57, 200, 50, 52, 29, 13],⟨areaIndex (4,7,8),true,(5497/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(5497/50000)⟩, ⟨areaIndex (5,7,8),true,(15417/125000)⟩, ⟨areaIndex (2,3,4),false,(661901/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(673967/1000000)⟩, ⟨areaIndex (3,5,7),true,(130569/1000000)⟩, ⟨areaIndex (0,1,4),true,(181473/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(35477/200000)⟩, ⟨areaIndex (4,5,9),true,(364151/1000000)⟩, ⟨areaIndex (3,4,7),true,(30429/100000)⟩,
   ⟨areaIndex (3,4,5),true,(326033/1000000)⟩, ⟨areaIndex (2,4,9),true,(329653/1000000)⟩, ⟨areaIndex (2,3,4),true,(81087/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[58, 201, 51, 53, 48, 46, 181],⟨areaIndex (4,7,9),true,(170421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[59, 202, 52, 54, 16, 26],⟨areaIndex (7,8,9),true,(58073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[175, 1, 214, 26, 226, 44, 211],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[176, 184, 18, 33, 181, 179],⟨areaIndex (0,1,8),false,(129301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[177, 185, 19, 34, 177],⟨areaIndex (0,4,8),false,(468197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[178, 186, 20, 35, 10, 176],⟨areaIndex (1,4,8),false,(456559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[179, 187, 21, 36, 12, 52],⟨areaIndex (1,8,9),true,(137363/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[63, 5, 219, 58, 183, 20],⟨areaIndex (1,7,9),false,(2641/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[64, 6, 220, 59, 225, 34, 15],⟨areaIndex (4,5,7),true,(16349/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, false⟩,[65, 7, 221, 60, 4, 190],⟨areaIndex (4,7,8),false,(123793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[4, 10, 211, 216, 188, 5],⟨areaIndex (0,4,7),false,(110373/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[5, 11, 212, 217, 45, 22, 30],⟨areaIndex (2,3,7),true,(155617/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(155617/1000000)⟩, ⟨areaIndex (0,4,7),false,(110373/250000)⟩, ⟨areaIndex (4,7,8),false,(123793/500000)⟩,
   ⟨areaIndex (4,5,7),true,(16349/100000)⟩, ⟨areaIndex (1,7,9),false,(2641/6250)⟩, ⟨areaIndex (1,8,9),true,(137363/500000)⟩,
   ⟨areaIndex (1,4,8),false,(456559/1000000)⟩, ⟨areaIndex (0,4,8),false,(468197/1000000)⟩, ⟨areaIndex (0,1,8),false,(129301/250000)⟩,
   ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (7,8,9),true,(58073/500000)⟩, ⟨areaIndex (4,7,9),true,(170421/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[6, 12, 213, 218, 221, 22, 32],⟨areaIndex (2,7,9),true,(151523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[184, 12, 35, 219, 235, 230, 48],⟨areaIndex (0,5,7),true,(98061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[185, 195, 7, 28, 236, 231, 49],⟨areaIndex (0,5,8),true,(27263/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[186, 196, 8, 29, 21, 188],⟨areaIndex (0,8,9),false,(479907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[187, 197, 9, 30, 224, 204],⟨areaIndex (3,4,8),true,(2571/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[188, 198, 10, 31, 48, 24],⟨areaIndex (4,5,8),true,(134627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[21, 22, 212, 6, 242, 35, 240],⟨areaIndex (0,1,7),true,(134919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[22, 23, 213, 7, 21, 188],⟨areaIndex (3,4,7),false,(552587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[189, 2, 207, 3, 238, 44, 6],⟨areaIndex (0,7,8),true,(23251/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[190, 3, 208, 4, 229, 228],⟨areaIndex (1,3,8),true,(36751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 22, 208, 5, 221, 32, 9],⟨areaIndex (2,8,9),true,(3593/25000)⟩⟩, .regular ⟨.polynomial 0,[2, 23],⟨areaIndex (0,4,9),true,(146609/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(146609/200000)⟩, ⟨areaIndex (2,8,9),true,(3593/25000)⟩, ⟨areaIndex (1,3,8),true,(36751/200000)⟩,
   ⟨areaIndex (0,7,8),true,(23251/200000)⟩, ⟨areaIndex (3,4,7),false,(552587/1000000)⟩, ⟨areaIndex (0,1,7),true,(134919/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(134627/1000000)⟩, ⟨areaIndex (3,4,8),true,(2571/25000)⟩, ⟨areaIndex (0,8,9),false,(479907/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(27263/250000)⟩, ⟨areaIndex (0,5,7),true,(98061/1000000)⟩, ⟨areaIndex (2,7,9),true,(151523/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 58,[225, 22],⟨areaIndex (1,4,9),true,(178999/250000)⟩⟩, .regular ⟨.polynomial 33,[6, 4, 226],⟨areaIndex (0,1,8),true,(172087/500000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 238, 24],⟨areaIndex (0,8,9),true,(325401/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 233, 224],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[234, 229, 28],⟨areaIndex (1,4,8),true,(14797/50000)⟩⟩, .regular ⟨.polynomial 4,[200, 0, 210],⟨areaIndex (1,8,9),false,(101073/200000)⟩⟩,
   .regular ⟨.polynomial 38,[59, 231, 31],⟨areaIndex (1,5,8),true,(314161/1000000)⟩⟩, .regular ⟨.polynomial 40,[227, 8, 212],⟨areaIndex (2,4,9),true,(8243/25000)⟩⟩,
   .regular ⟨.polynomial 41,[226, 224, 33],⟨areaIndex (2,5,8),true,(38667/125000)⟩⟩, .regular ⟨.polynomial 42,[16, 220, 15],⟨areaIndex (3,4,5),true,(330467/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 215, 52],⟨areaIndex (4,5,9),true,(73621/200000)⟩⟩, .regular ⟨.polynomial 5,[257, 11, 41, 252, 213],⟨areaIndex (0,5,9),true,(72483/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(72483/500000)⟩, ⟨areaIndex (4,5,9),true,(73621/200000)⟩, ⟨areaIndex (3,4,5),true,(330467/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(38667/125000)⟩, ⟨areaIndex (2,4,9),true,(8243/25000)⟩, ⟨areaIndex (1,5,8),true,(314161/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(101073/200000)⟩, ⟨areaIndex (1,4,8),true,(14797/50000)⟩, ⟨areaIndex (1,2,4),true,(300949/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(325401/1000000)⟩, ⟨areaIndex (0,1,8),true,(172087/500000)⟩, ⟨areaIndex (1,4,9),true,(178999/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 44,[8, 68, 245, 244, 207],⟨areaIndex (1,2,3),true,(2739/25000)⟩⟩, .regular ⟨.polynomial 45,[245, 238, 15, 243, 31],⟨areaIndex (1,3,7),true,(44699/250000)⟩⟩,
   .regular ⟨.polynomial 59,[43, 3, 255, 13, 211],⟨areaIndex (1,4,5),true,(75777/500000)⟩⟩, .regular ⟨.polynomial 8,[44, 220, 15, 10, 210],⟨areaIndex (0,4,8),true,(32681/125000)⟩⟩,
   .regular ⟨.polynomial 9,[248, 221, 11, 228, 211],⟨areaIndex (3,4,8),true,(20589/200000)⟩⟩, .regular ⟨.polynomial 60,[247, 42, 242, 32, 31],⟨areaIndex (1,5,7),true,(107739/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[2, 243, 21, 13, 38],⟨areaIndex (4,7,8),true,(113531/1000000)⟩⟩, .regular ⟨.polynomial 47,[22, 36, 16, 244, 39],⟨areaIndex (7,8,9),true,(120263/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 62, 13, 225, 14],⟨areaIndex (4,5,8),true,(140077/1000000)⟩⟩, .regular ⟨.polynomial 49,[51, 226, 18, 20, 218],⟨areaIndex (1,8,9),true,(141729/500000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 258, 227, 27, 21, 25, 16],⟨areaIndex (0,4,7),true,(243997/1000000)⟩⟩, .regular ⟨.polynomial 15,[13, 259, 12, 265, 235, 33, 36],⟨areaIndex (3,5,9),true,(16781/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(16781/100000)⟩, ⟨areaIndex (0,4,7),true,(243997/1000000)⟩, ⟨areaIndex (1,8,9),true,(141729/500000)⟩,
   ⟨areaIndex (4,5,8),true,(140077/1000000)⟩, ⟨areaIndex (7,8,9),true,(120263/1000000)⟩, ⟨areaIndex (4,7,8),true,(113531/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(107739/1000000)⟩, ⟨areaIndex (3,4,8),true,(20589/200000)⟩, ⟨areaIndex (0,4,8),true,(32681/125000)⟩,
   ⟨areaIndex (1,4,5),true,(75777/500000)⟩, ⟨areaIndex (1,3,7),true,(44699/250000)⟩, ⟨areaIndex (1,2,3),true,(2739/25000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[229, 29, 21, 254, 24, 249, 40],⟨areaIndex (0,4,8),true,(65661/250000)⟩⟩, .regular ⟨.polynomial 17,[230, 30, 22, 255, 25, 250, 44],⟨areaIndex (1,7,9),true,(237043/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[268, 4, 262, 28, 66, 251, 46],⟨areaIndex (3,7,9),true,(2849/20000)⟩⟩, .regular ⟨.polynomial 19,[247, 3, 232, 251, 19, 238, 220],⟨areaIndex (2,8,9),true,(72731/500000)⟩⟩,
   .regular ⟨.polynomial 21,[252, 233, 239, 20, 19, 240, 220],⟨areaIndex (2,3,8),true,(8091/62500)⟩⟩, .regular ⟨.polynomial 52,[241, 38, 29, 240, 69, 8, 228],⟨areaIndex (5,8,9),true,(145893/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[35, 272, 16],⟨areaIndex (0,1,3),true,(81343/200000)⟩⟩, .regular ⟨.polynomial 22,[273, 267, 4],⟨areaIndex (0,3,9),true,(6569/20000)⟩⟩,
   .regular ⟨.polynomial 54,[35, 268, 12],⟨areaIndex (0,8,9),true,(164759/500000)⟩⟩, .regular ⟨.polynomial 64,[19, 15, 61],⟨areaIndex (1,3,5),true,(26069/62500)⟩⟩,
   .regular ⟨.polynomial 55,[264, 259, 15],⟨areaIndex (1,4,8),true,(299531/1000000)⟩⟩, .regular ⟨.polynomial 24,[0, 230, 240],⟨areaIndex (1,8,9),false,(250887/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(250887/500000)⟩, ⟨areaIndex (1,4,8),true,(299531/1000000)⟩, ⟨areaIndex (1,3,5),true,(26069/62500)⟩,
   ⟨areaIndex (0,8,9),true,(164759/500000)⟩, ⟨areaIndex (0,3,9),true,(6569/20000)⟩, ⟨areaIndex (0,1,3),true,(81343/200000)⟩,
   ⟨areaIndex (5,8,9),true,(145893/1000000)⟩, ⟨areaIndex (2,3,8),true,(8091/62500)⟩, ⟨areaIndex (2,8,9),true,(72731/500000)⟩,
   ⟨areaIndex (3,7,9),true,(2849/20000)⟩, ⟨areaIndex (1,7,9),true,(237043/1000000)⟩, ⟨areaIndex (0,4,8),true,(65661/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 62,[18, 261, 61],⟨areaIndex (1,5,8),true,(12963/40000)⟩⟩, .regular ⟨.polynomial 25,[8, 257, 20],⟨areaIndex (2,3,4),true,(325401/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[258, 10, 243],⟨areaIndex (2,4,9),true,(165731/500000)⟩⟩, .regular ⟨.polynomial 27,[22, 250, 18],⟨areaIndex (3,4,5),true,(168011/500000)⟩⟩,
   .regular ⟨.polynomial 56,[23, 250, 21],⟨areaIndex (3,4,7),true,(77369/250000)⟩⟩, .regular ⟨.polynomial 28,[20, 246, 11],⟨areaIndex (4,5,9),true,(37897/100000)⟩⟩,
   .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [40, 50] ⟨areaIndex (0,1,9),true,(45679/250000)⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [41, 61] ⟨areaIndex (0,1,4),true,(190571/1000000)⟩,
   .support 57 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [3, 237] ⟨areaIndex (3,5,7),true,(66397/500000)⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,3,5),false,(331989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[249, 32, 288, 51, 55, 9, 257],⟨areaIndex (5,7,8),true,(12567/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[67, 272, 50, 52, 22, 12],⟨areaIndex (4,7,8),true,(57277/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(57277/500000)⟩, ⟨areaIndex (5,7,8),true,(12567/100000)⟩, ⟨areaIndex (2,3,5),false,(331989/500000)⟩,
   ⟨areaIndex (3,5,7),true,(66397/500000)⟩, ⟨areaIndex (0,1,4),true,(190571/1000000)⟩, ⟨areaIndex (0,1,9),true,(45679/250000)⟩,
   ⟨areaIndex (4,5,9),true,(37897/100000)⟩, ⟨areaIndex (3,4,7),true,(77369/250000)⟩, ⟨areaIndex (3,4,5),true,(168011/500000)⟩,
   ⟨areaIndex (2,4,9),true,(165731/500000)⟩, ⟨areaIndex (2,3,4),true,(325401/1000000)⟩, ⟨areaIndex (1,5,8),true,(12963/40000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[68, 273, 51, 53, 48, 47, 253],⟨areaIndex (4,7,9),true,(174061/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[69, 274, 52, 54, 16, 27],⟨areaIndex (7,8,9),true,(61483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[247, 1, 286, 27, 298, 46, 283],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[248, 256, 18, 26, 253, 251],⟨areaIndex (0,1,8),false,(516993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[249, 257, 19, 27, 249],⟨areaIndex (0,4,8),false,(457619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[250, 258, 20, 28, 9, 248],⟨areaIndex (1,4,8),false,(444849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[251, 259, 21, 29, 11, 53],⟨areaIndex (1,8,9),true,(287371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[63, 5, 291, 58, 255, 19],⟨areaIndex (1,7,9),false,(52063/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[64, 6, 292, 59, 297, 35, 14],⟨areaIndex (4,5,7),true,(171397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, false⟩,[65, 7, 293, 60, 4, 262],⟨areaIndex (4,7,8),false,(117777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[4, 10, 283, 288, 260, 5],⟨areaIndex (0,4,7),false,(54441/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 11, 284, 289, 291, 61],⟨areaIndex (1,3,7),true,(183503/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(183503/1000000)⟩, ⟨areaIndex (0,4,7),false,(54441/125000)⟩, ⟨areaIndex (4,7,8),false,(117777/500000)⟩,
   ⟨areaIndex (4,5,7),true,(171397/1000000)⟩, ⟨areaIndex (1,7,9),false,(52063/125000)⟩, ⟨areaIndex (1,8,9),true,(287371/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(444849/1000000)⟩, ⟨areaIndex (0,4,8),false,(457619/1000000)⟩, ⟨areaIndex (0,1,8),false,(516993/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (7,8,9),true,(61483/500000)⟩, ⟨areaIndex (4,7,9),true,(174061/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[6, 12, 285, 290, 47, 22, 31],⟨areaIndex (2,3,7),true,(158843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[256, 12, 35, 291, 307, 302, 49],⟨areaIndex (0,5,7),true,(24601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[257, 267, 7, 27, 308, 303, 50],⟨areaIndex (0,5,8),true,(22081/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[258, 268, 8, 28, 20, 260],⟨areaIndex (0,8,9),false,(59353/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[259, 269, 9, 29, 296, 276],⟨areaIndex (3,4,8),true,(51659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[260, 270, 10, 30, 50, 23],⟨areaIndex (4,5,8),true,(142689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[20, 21, 284, 5, 314, 35, 312],⟨areaIndex (0,1,7),true,(6847/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[260, 1, 278, 2, 309, 44, 5],⟨areaIndex (0,7,8),true,(59/500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[261, 2, 279, 3, 300, 34],⟨areaIndex (1,3,8),true,(184297/1000000)⟩⟩, .regular ⟨.polynomial 0,[1, 21],⟨areaIndex (0,4,9),true,(184851/250000)⟩⟩,
   .regular ⟨.polynomial 58,[295, 20],⟨areaIndex (1,4,9),true,(11294/15625)⟩⟩, .regular ⟨.polynomial 33,[4, 3, 296],⟨areaIndex (0,1,8),true,(17397/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(17397/50000)⟩, ⟨areaIndex (1,4,9),true,(11294/15625)⟩, ⟨areaIndex (0,4,9),true,(184851/250000)⟩,
   ⟨areaIndex (1,3,8),true,(184297/1000000)⟩, ⟨areaIndex (0,7,8),true,(59/500)⟩, ⟨areaIndex (0,1,7),true,(6847/50000)⟩,
   ⟨areaIndex (4,5,8),true,(142689/1000000)⟩, ⟨areaIndex (3,4,8),true,(51659/500000)⟩, ⟨areaIndex (0,8,9),false,(59353/125000)⟩,
   ⟨areaIndex (0,5,8),true,(22081/200000)⟩, ⟨areaIndex (0,5,7),true,(24601/250000)⟩, ⟨areaIndex (2,3,7),true,(158843/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[4, 308, 22],⟨areaIndex (0,8,9),true,(166983/500000)⟩⟩, .regular ⟨.polynomial 37,[22, 303, 294],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[14, 56, 29],⟨areaIndex (1,3,5),true,(106009/250000)⟩⟩, .regular ⟨.polynomial 63,[305, 300, 27],⟨areaIndex (1,4,8),true,(150277/500000)⟩⟩,
   .regular ⟨.polynomial 4,[271, 0, 281],⟨areaIndex (1,8,9),false,(500751/1000000)⟩⟩, .regular ⟨.polynomial 38,[59, 302, 30],⟨areaIndex (1,5,8),true,(326409/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 289, 12],⟨areaIndex (3,4,5),true,(339007/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 284, 49],⟨areaIndex (4,5,9),true,(190791/500000)⟩⟩,
   .regular ⟨.polynomial 5,[326, 10, 37, 321, 282],⟨areaIndex (0,5,9),true,(146827/1000000)⟩⟩, .regular ⟨.polynomial 45,[313, 306, 12, 311, 27],⟨areaIndex (1,3,7),true,(2869/15625)⟩⟩,
   .regular ⟨.polynomial 6,[314, 293, 7, 17, 275],⟨areaIndex (1,3,8),true,(46381/250000)⟩⟩, .regular ⟨.polynomial 59,[39, 3, 324, 12, 280],⟨areaIndex (1,4,5),true,(79499/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(79499/500000)⟩, ⟨areaIndex (1,3,8),true,(46381/250000)⟩, ⟨areaIndex (1,3,7),true,(2869/15625)⟩,
   ⟨areaIndex (0,5,9),true,(146827/1000000)⟩, ⟨areaIndex (4,5,9),true,(190791/500000)⟩, ⟨areaIndex (3,4,5),true,(339007/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(326409/1000000)⟩, ⟨areaIndex (1,8,9),false,(500751/1000000)⟩, ⟨areaIndex (1,4,8),true,(150277/500000)⟩,
   ⟨areaIndex (1,3,5),true,(106009/250000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,8,9),true,(166983/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 8,[40, 289, 14, 8, 279],⟨areaIndex (0,4,8),true,(268313/1000000)⟩⟩, .regular ⟨.polynomial 9,[317, 290, 9, 297, 280],⟨areaIndex (3,4,8),true,(4137/40000)⟩⟩,
   .regular ⟨.polynomial 66,[63, 311, 18, 316, 28],⟨areaIndex (0,1,7),true,(142921/1000000)⟩⟩, .regular ⟨.polynomial 60,[317, 40, 312, 30, 29],⟨areaIndex (1,5,7),true,(58643/500000)⟩⟩,
   .regular ⟨.polynomial 61,[3, 313, 20, 12, 36],⟨areaIndex (4,7,8),true,(23373/200000)⟩⟩, .regular ⟨.polynomial 67,[17, 294, 16, 13, 36],⟨areaIndex (1,8,9),true,(290051/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 0, 17, 315, 38],⟨areaIndex (7,8,9),true,(63139/500000)⟩⟩, .regular ⟨.polynomial 48,[15, 61, 13, 296, 14],⟨areaIndex (4,5,8),true,(74093/500000)⟩⟩,
   .regular ⟨.polynomial 49,[49, 297, 19, 21, 289],⟨areaIndex (1,8,9),true,(293577/1000000)⟩⟩, .regular ⟨.polynomial 14,[17, 329, 298, 6, 22, 25, 16],⟨areaIndex (0,4,7),true,(252691/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 330, 14, 336, 306, 32, 35],⟨areaIndex (3,5,9),true,(87441/500000)⟩⟩, .regular ⟨.polynomial 16,[306, 24, 304, 11, 0, 19, 291],⟨areaIndex (5,8,9),true,(75237/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(75237/500000)⟩, ⟨areaIndex (3,5,9),true,(87441/500000)⟩, ⟨areaIndex (0,4,7),true,(252691/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(293577/1000000)⟩, ⟨areaIndex (4,5,8),true,(74093/500000)⟩, ⟨areaIndex (7,8,9),true,(63139/500000)⟩,
   ⟨areaIndex (1,8,9),true,(290051/1000000)⟩, ⟨areaIndex (4,7,8),true,(23373/200000)⟩, ⟨areaIndex (1,5,7),true,(58643/500000)⟩,
   ⟨areaIndex (0,1,7),true,(142921/1000000)⟩, ⟨areaIndex (3,4,8),true,(4137/40000)⟩, ⟨areaIndex (0,4,8),true,(268313/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 17,[301, 9, 23, 326, 26, 321, 40],⟨areaIndex (0,4,8),true,(135791/500000)⟩⟩, .regular ⟨.polynomial 17,[302, 10, 24, 327, 27, 322, 44],⟨areaIndex (1,7,9),true,(247181/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[340, 5, 334, 15, 66, 323, 46],⟨areaIndex (3,7,9),true,(145267/1000000)⟩⟩, .regular ⟨.polynomial 19,[319, 4, 304, 323, 60, 310, 292],⟨areaIndex (2,8,9),true,(29373/200000)⟩⟩,
   .regular ⟨.polynomial 68,[13, 32, 325],⟨areaIndex (0,1,8),true,(353921/1000000)⟩⟩, .regular ⟨.polynomial 22,[343, 337, 2],⟨areaIndex (0,3,9),true,(331267/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[34, 338, 11],⟨areaIndex (0,8,9),true,(168639/500000)⟩⟩, .regular ⟨.polynomial 64,[21, 15, 58],⟨areaIndex (1,3,5),true,(13553/31250)⟩⟩,
   .regular ⟨.polynomial 55,[334, 329, 15],⟨areaIndex (1,4,8),true,(60573/200000)⟩⟩, .regular ⟨.polynomial 24,[0, 300, 310],⟨areaIndex (1,8,9),false,(12461/25000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 331, 59],⟨areaIndex (1,5,8),true,(83989/250000)⟩⟩, .regular ⟨.polynomial 26,[327, 7, 312],⟨areaIndex (2,4,9),true,(66573/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(66573/200000)⟩, ⟨areaIndex (1,5,8),true,(83989/250000)⟩, ⟨areaIndex (1,8,9),false,(12461/25000)⟩,
   ⟨areaIndex (1,4,8),true,(60573/200000)⟩, ⟨areaIndex (1,3,5),true,(13553/31250)⟩, ⟨areaIndex (0,8,9),true,(168639/500000)⟩,
   ⟨areaIndex (0,3,9),true,(331267/1000000)⟩, ⟨areaIndex (0,1,8),true,(353921/1000000)⟩, ⟨areaIndex (2,8,9),true,(29373/200000)⟩,
   ⟨areaIndex (3,7,9),true,(145267/1000000)⟩, ⟨areaIndex (1,7,9),true,(247181/1000000)⟩, ⟨areaIndex (0,4,8),true,(135791/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 56,[22, 318, 19],⟨areaIndex (3,4,7),true,(31329/100000)⟩⟩, .regular ⟨.polynomial 28,[17, 314, 13],⟨areaIndex (4,5,9),true,(19583/50000)⟩⟩,
   .support 29 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [9, 46] ⟨areaIndex (0,1,9),true,(189649/1000000)⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [10, 57] ⟨areaIndex (0,1,4),true,(200019/1000000)⟩,
   .support 57 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [3, 305] ⟨areaIndex (3,5,7),true,(134431/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[316, 31, 355, 26, 50, 6, 324],⟨areaIndex (5,7,8),true,(127589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[62, 339, 46, 27, 17, 9],⟨areaIndex (4,7,8),true,(5899/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[63, 340, 47, 28, 45, 44, 320],⟨areaIndex (4,7,9),true,(35303/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[64, 341, 48, 29, 13, 23],⟨areaIndex (7,8,9),true,(63839/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[314, 1, 353, 23, 365, 43, 350],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[315, 323, 15, 21, 320, 318],⟨areaIndex (0,1,8),false,(51681/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[316, 324, 16, 22, 316],⟨areaIndex (0,4,8),false,(449859/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(449859/1000000)⟩, ⟨areaIndex (0,1,8),false,(51681/100000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (7,8,9),true,(63839/500000)⟩, ⟨areaIndex (4,7,9),true,(35303/100000)⟩, ⟨areaIndex (4,7,8),true,(5899/50000)⟩,
   ⟨areaIndex (5,7,8),true,(127589/1000000)⟩, ⟨areaIndex (3,5,7),true,(134431/1000000)⟩, ⟨areaIndex (0,1,4),true,(200019/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(189649/1000000)⟩, ⟨areaIndex (4,5,9),true,(19583/50000)⟩, ⟨areaIndex (3,4,7),true,(31329/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[317, 325, 17, 23, 8, 315],⟨areaIndex (1,4,8),false,(217983/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[318, 326, 18, 24, 10, 50],⟨areaIndex (1,8,9),true,(29703/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[58, 5, 358, 54, 322, 16],⟨areaIndex (1,7,9),false,(412169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[59, 6, 359, 55, 364, 31, 13],⟨areaIndex (4,5,7),true,(178029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, false⟩,[60, 7, 360, 56, 4, 329],⟨areaIndex (4,7,8),false,(113421/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[4, 10, 350, 355, 327, 5],⟨areaIndex (0,4,7),false,(215423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 11, 351, 356, 358, 43],⟨areaIndex (1,3,7),true,(187619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[322, 11, 29, 357, 373, 368, 46],⟨areaIndex (0,5,7),true,(98597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[323, 333, 6, 23, 374, 369, 47],⟨areaIndex (0,5,8),true,(111229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[324, 334, 7, 24, 18, 326],⟨areaIndex (0,8,9),false,(235411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[325, 335, 8, 25, 362, 342],⟨areaIndex (3,4,8),true,(20733/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[326, 336, 9, 26, 47, 21],⟨areaIndex (4,5,8),true,(149173/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(149173/1000000)⟩, ⟨areaIndex (3,4,8),true,(20733/200000)⟩, ⟨areaIndex (0,8,9),false,(235411/500000)⟩,
   ⟨areaIndex (0,5,8),true,(111229/1000000)⟩, ⟨areaIndex (0,5,7),true,(98597/1000000)⟩, ⟨areaIndex (1,3,7),true,(187619/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(215423/500000)⟩, ⟨areaIndex (4,7,8),false,(113421/500000)⟩, ⟨areaIndex (4,5,7),true,(178029/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(412169/1000000)⟩, ⟨areaIndex (1,8,9),true,(29703/100000)⟩, ⟨areaIndex (1,4,8),false,(217983/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[325, 0, 343, 1, 374, 38, 4],⟨areaIndex (0,7,8),true,(59711/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[326, 1, 344, 2, 365, 29],⟨areaIndex (1,3,8),true,(18749/100000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 19],⟨areaIndex (0,4,9),true,(186063/250000)⟩⟩, .regular ⟨.polynomial 58,[360, 18],⟨areaIndex (1,4,9),true,(90941/125000)⟩⟩,
   .regular ⟨.polynomial 33,[49, 3, 361],⟨areaIndex (0,1,8),true,(355343/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 373, 20],⟨areaIndex (0,8,9),true,(3401/10000)⟩⟩,
   .regular ⟨.polynomial 37,[20, 368, 359],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 65,[12, 51, 26],⟨areaIndex (1,3,5),true,(54917/125000)⟩⟩,
   .regular ⟨.polynomial 63,[370, 365, 25],⟨areaIndex (1,4,8),true,(15199/50000)⟩⟩, .regular ⟨.polynomial 4,[336, 0, 346],⟨areaIndex (1,8,9),false,(19893/40000)⟩⟩,
   .regular ⟨.polynomial 38,[54, 367, 28],⟨areaIndex (1,5,8),true,(2703/8000)⟩⟩, .regular ⟨.polynomial 42,[12, 354, 11],⟨areaIndex (3,4,5),true,(172919/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(172919/500000)⟩, ⟨areaIndex (1,5,8),true,(2703/8000)⟩, ⟨areaIndex (1,8,9),false,(19893/40000)⟩,
   ⟨areaIndex (1,4,8),true,(15199/50000)⟩, ⟨areaIndex (1,3,5),true,(54917/125000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩,
   ⟨areaIndex (0,8,9),true,(3401/10000)⟩, ⟨areaIndex (0,1,8),true,(355343/1000000)⟩, ⟨areaIndex (1,4,9),true,(90941/125000)⟩,
   ⟨areaIndex (0,4,9),true,(186063/250000)⟩, ⟨areaIndex (1,3,8),true,(18749/100000)⟩, ⟨areaIndex (0,7,8),true,(59711/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 43,[12, 349, 48],⟨areaIndex (4,5,9),true,(392647/1000000)⟩⟩, .regular ⟨.polynomial 5,[391, 10, 34, 386, 347],⟨areaIndex (0,5,9),true,(148703/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[378, 371, 12, 376, 25],⟨areaIndex (1,3,7),true,(94019/500000)⟩⟩, .regular ⟨.polynomial 6,[379, 358, 7, 16, 340],⟨areaIndex (1,3,8),true,(188491/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[36, 3, 389, 12, 345],⟨areaIndex (1,4,5),true,(166107/1000000)⟩⟩, .regular ⟨.polynomial 8,[37, 354, 14, 8, 344],⟨areaIndex (0,4,8),true,(17111/62500)⟩⟩,
   .regular ⟨.polynomial 9,[382, 355, 9, 362, 345],⟨areaIndex (3,4,8),true,(103781/1000000)⟩⟩, .regular ⟨.polynomial 66,[57, 376, 18, 381, 26],⟨areaIndex (0,1,7),true,(152557/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[382, 38, 377, 28, 27],⟨areaIndex (1,5,7),true,(7831/62500)⟩⟩, .regular ⟨.polynomial 61,[3, 378, 20, 12, 34],⟨areaIndex (4,7,8),true,(29877/250000)⟩⟩,
   .regular ⟨.polynomial 67,[17, 359, 16, 13, 34],⟨areaIndex (1,8,9),true,(303273/1000000)⟩⟩, .regular ⟨.polynomial 47,[22, 0, 17, 380, 36],⟨areaIndex (7,8,9),true,(131279/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(131279/1000000)⟩, ⟨areaIndex (1,8,9),true,(303273/1000000)⟩, ⟨areaIndex (4,7,8),true,(29877/250000)⟩,
   ⟨areaIndex (1,5,7),true,(7831/62500)⟩, ⟨areaIndex (0,1,7),true,(152557/1000000)⟩, ⟨areaIndex (3,4,8),true,(103781/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(17111/62500)⟩, ⟨areaIndex (1,4,5),true,(166107/1000000)⟩, ⟨areaIndex (1,3,8),true,(188491/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(94019/500000)⟩, ⟨areaIndex (0,5,9),true,(148703/1000000)⟩, ⟨areaIndex (4,5,9),true,(392647/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 48,[15, 60, 13, 361, 14],⟨areaIndex (4,5,8),true,(155157/1000000)⟩⟩, .regular ⟨.polynomial 14,[16, 393, 362, 5, 21, 24, 15],⟨areaIndex (0,4,7),true,(32509/125000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 394, 13, 400, 370, 30, 32],⟨areaIndex (3,5,9),true,(180687/1000000)⟩⟩, .regular ⟨.polynomial 16,[370, 23, 368, 10, 0, 18, 355],⟨areaIndex (5,8,9),true,(77173/500000)⟩⟩,
   .regular ⟨.polynomial 17,[365, 8, 22, 390, 25, 385, 37],⟨areaIndex (0,4,8),true,(27909/100000)⟩⟩, .regular ⟨.polynomial 17,[366, 9, 23, 391, 26, 386, 41],⟨areaIndex (1,7,9),true,(255707/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[404, 7, 398, 14, 60, 387, 43],⟨areaIndex (3,7,9),true,(18513/125000)⟩⟩, .regular ⟨.polynomial 19,[383, 4, 368, 387, 55, 374, 356],⟨areaIndex (2,8,9),true,(148013/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[12, 31, 389],⟨areaIndex (0,1,8),true,(364979/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 35, 10],⟨areaIndex (0,1,9),true,(19743/100000)⟩⟩,
   .regular ⟨.polynomial 22,[408, 402, 3],⟨areaIndex (0,3,9),true,(41763/125000)⟩⟩, .regular ⟨.polynomial 54,[34, 403, 11],⟨areaIndex (0,8,9),true,(343701/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(343701/1000000)⟩, ⟨areaIndex (0,3,9),true,(41763/125000)⟩, ⟨areaIndex (0,1,9),true,(19743/100000)⟩,
   ⟨areaIndex (0,1,8),true,(364979/1000000)⟩, ⟨areaIndex (2,8,9),true,(148013/1000000)⟩, ⟨areaIndex (3,7,9),true,(18513/125000)⟩,
   ⟨areaIndex (1,7,9),true,(255707/1000000)⟩, ⟨areaIndex (0,4,8),true,(27909/100000)⟩, ⟨areaIndex (5,8,9),true,(77173/500000)⟩,
   ⟨areaIndex (3,5,9),true,(180687/1000000)⟩, ⟨areaIndex (0,4,7),true,(32509/125000)⟩, ⟨areaIndex (4,5,8),true,(155157/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 64,[21, 15, 55],⟨areaIndex (1,3,5),true,(89553/200000)⟩⟩, .regular ⟨.polynomial 55,[399, 394, 15],⟨areaIndex (1,4,8),true,(76377/250000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 365, 375],⟨areaIndex (1,8,9),false,(495797/1000000)⟩⟩, .regular ⟨.polynomial 62,[18, 396, 57],⟨areaIndex (1,5,8),true,(69177/200000)⟩⟩,
   .regular ⟨.polynomial 26,[392, 8, 377],⟨areaIndex (2,4,9),true,(334013/1000000)⟩⟩, .regular ⟨.polynomial 56,[22, 383, 19],⟨areaIndex (3,4,7),true,(316289/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 379, 14],⟨areaIndex (4,5,9),true,(402503/1000000)⟩⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [10, 54] ⟨areaIndex (0,1,4),true,(104719/500000)⟩,
   .support 57 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [2, 369] ⟨areaIndex (3,5,7),true,(67859/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[380, 30, 419, 25, 48, 5, 388],⟨areaIndex (5,7,8),true,(129139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[59, 403, 45, 26, 17, 8],⟨areaIndex (4,7,8),true,(120817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[60, 404, 46, 27, 44, 43, 384],⟨areaIndex (4,7,9),true,(22301/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(22301/62500)⟩, ⟨areaIndex (4,7,8),true,(120817/1000000)⟩, ⟨areaIndex (5,7,8),true,(129139/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(67859/500000)⟩, ⟨areaIndex (0,1,4),true,(104719/500000)⟩, ⟨areaIndex (4,5,9),true,(402503/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(316289/1000000)⟩, ⟨areaIndex (2,4,9),true,(334013/1000000)⟩, ⟨areaIndex (1,5,8),true,(69177/200000)⟩,
   ⟨areaIndex (1,8,9),false,(495797/1000000)⟩, ⟨areaIndex (1,4,8),true,(76377/250000)⟩, ⟨areaIndex (1,3,5),true,(89553/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[61, 405, 47, 28, 12, 25],⟨areaIndex (7,8,9),true,(131927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[378, 386, 13, 20, 383, 381],⟨areaIndex (0,1,8),false,(516657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[379, 387, 14, 21, 379],⟨areaIndex (0,4,8),false,(110859/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[380, 388, 15, 22, 7, 378],⟨areaIndex (1,4,8),false,(107111/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[381, 389, 16, 23, 18, 48],⟨areaIndex (1,8,9),true,(304967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, true⟩,[55, 4, 421, 52, 385, 14],⟨areaIndex (1,7,9),false,(408629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[56, 5, 422, 53, 427, 29, 11],⟨areaIndex (4,5,7),true,(183781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, false⟩,[57, 6, 423, 54, 4, 392],⟨areaIndex (4,7,8),false,(219781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[4, 9, 413, 418, 390, 5],⟨areaIndex (0,4,7),false,(213381/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 10, 414, 419, 421, 41],⟨areaIndex (1,3,7),true,(191557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[385, 10, 28, 420, 436, 431, 44],⟨areaIndex (0,5,7),true,(12349/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[386, 396, 6, 21, 437, 432, 45],⟨areaIndex (0,5,8),true,(28007/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(28007/250000)⟩, ⟨areaIndex (0,5,7),true,(12349/125000)⟩, ⟨areaIndex (1,3,7),true,(191557/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(213381/500000)⟩, ⟨areaIndex (4,7,8),false,(219781/1000000)⟩, ⟨areaIndex (4,5,7),true,(183781/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(408629/1000000)⟩, ⟨areaIndex (1,8,9),true,(304967/1000000)⟩, ⟨areaIndex (1,4,8),false,(107111/250000)⟩,
   ⟨areaIndex (0,4,8),false,(110859/250000)⟩, ⟨areaIndex (0,1,8),false,(516657/1000000)⟩, ⟨areaIndex (7,8,9),true,(131927/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[387, 397, 7, 22, 26, 389],⟨areaIndex (0,8,9),false,(116853/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[388, 398, 8, 23, 425, 405],⟨areaIndex (3,4,8),true,(5197/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[387, 37, 405, 0, 436, 36, 3],⟨areaIndex (0,7,8),true,(60317/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[388, 38, 406, 1, 427, 26],⟨areaIndex (1,3,8),true,(95099/500000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 17],⟨areaIndex (0,4,9),true,(748301/1000000)⟩⟩, .regular ⟨.polynomial 58,[422, 16],⟨areaIndex (1,4,9),true,(731777/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[46, 3, 423],⟨areaIndex (0,1,8),true,(366191/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 435, 18],⟨areaIndex (0,8,9),true,(345561/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[10, 47, 23],⟨areaIndex (1,3,5),true,(452571/1000000)⟩⟩, .regular ⟨.polynomial 63,[431, 426, 22],⟨areaIndex (1,4,8),true,(306817/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[397, 0, 407],⟨areaIndex (1,8,9),false,(61811/125000)⟩⟩, .regular ⟨.polynomial 38,[50, 428, 25],⟨areaIndex (1,5,8),true,(69487/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(69487/200000)⟩, ⟨areaIndex (1,8,9),false,(61811/125000)⟩, ⟨areaIndex (1,4,8),true,(306817/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(452571/1000000)⟩, ⟨areaIndex (0,8,9),true,(345561/1000000)⟩, ⟨areaIndex (0,1,8),true,(366191/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(731777/1000000)⟩, ⟨areaIndex (0,4,9),true,(748301/1000000)⟩, ⟨areaIndex (1,3,8),true,(95099/500000)⟩,
   ⟨areaIndex (0,7,8),true,(60317/500000)⟩, ⟨areaIndex (3,4,8),true,(5197/50000)⟩, ⟨areaIndex (0,8,9),false,(116853/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 42,[10, 415, 47],⟨areaIndex (3,4,5),true,(352097/1000000)⟩⟩, .regular ⟨.polynomial 5,[451, 8, 39, 446, 407],⟨areaIndex (0,5,9),true,(75293/500000)⟩⟩,
   .regular ⟨.polynomial 45,[438, 431, 10, 436, 22],⟨areaIndex (1,3,7),true,(23991/125000)⟩⟩, .regular ⟨.polynomial 6,[439, 418, 6, 13, 400],⟨areaIndex (1,3,8),true,(95527/500000)⟩⟩,
   .regular ⟨.polynomial 59,[32, 33, 449, 10, 405],⟨areaIndex (1,4,5),true,(173103/1000000)⟩⟩, .regular ⟨.polynomial 9,[441, 414, 7, 421, 404],⟨areaIndex (3,4,8),true,(26019/250000)⟩⟩,
   .regular ⟨.polynomial 66,[52, 435, 15, 440, 22],⟨areaIndex (0,1,7),true,(32219/200000)⟩⟩, .regular ⟨.polynomial 60,[441, 33, 436, 24, 23],⟨areaIndex (1,5,7),true,(132411/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[51, 437, 17, 10, 30],⟨areaIndex (4,7,8),true,(39/320)⟩⟩, .regular ⟨.polynomial 67,[14, 418, 13, 11, 30],⟨areaIndex (1,8,9),true,(39487/125000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 0, 14, 439, 32],⟨areaIndex (7,8,9),true,(3399/25000)⟩⟩, .regular ⟨.polynomial 48,[13, 55, 11, 420, 12],⟨areaIndex (4,5,8),true,(16111/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(16111/100000)⟩, ⟨areaIndex (7,8,9),true,(3399/25000)⟩, ⟨areaIndex (1,8,9),true,(39487/125000)⟩,
   ⟨areaIndex (4,7,8),true,(39/320)⟩, ⟨areaIndex (1,5,7),true,(132411/1000000)⟩, ⟨areaIndex (0,1,7),true,(32219/200000)⟩,
   ⟨areaIndex (3,4,8),true,(26019/250000)⟩, ⟨areaIndex (1,4,5),true,(173103/1000000)⟩, ⟨areaIndex (1,3,8),true,(95527/500000)⟩,
   ⟨areaIndex (1,3,7),true,(23991/125000)⟩, ⟨areaIndex (0,5,9),true,(75293/500000)⟩, ⟨areaIndex (3,4,5),true,(352097/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 70,[50, 43, 19, 449, 411],⟨areaIndex (0,2,9),true,(75777/500000)⟩⟩, .regular ⟨.polynomial 14,[15, 453, 422, 6, 19, 22, 14],⟨areaIndex (0,4,7),true,(66631/250000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 454, 43, 460, 430, 27, 29],⟨areaIndex (3,5,9),true,(185971/1000000)⟩⟩, .regular ⟨.polynomial 16,[430, 21, 428, 10, 0, 17, 415],⟨areaIndex (5,8,9),true,(78951/500000)⟩⟩,
   .regular ⟨.polynomial 17,[425, 9, 20, 450, 23, 445, 34],⟨areaIndex (0,4,8),true,(17851/62500)⟩⟩, .regular ⟨.polynomial 17,[426, 10, 21, 451, 24, 446, 38],⟨areaIndex (1,7,9),true,(65799/250000)⟩⟩,
   .regular ⟨.polynomial 51,[464, 8, 458, 14, 55, 447, 40],⟨areaIndex (3,7,9),true,(4731/31250)⟩⟩, .regular ⟨.polynomial 19,[443, 4, 428, 447, 50, 434, 416],⟨areaIndex (2,8,9),true,(149037/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[25, 3, 40],⟨areaIndex (0,1,4),true,(223363/1000000)⟩⟩, .regular ⟨.polynomial 68,[14, 30, 450],⟨areaIndex (0,1,8),true,(374729/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 33, 12],⟨areaIndex (0,1,9),true,(223213/1000000)⟩⟩, .regular ⟨.polynomial 22,[469, 463, 4],⟨areaIndex (0,3,9),true,(21087/62500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(21087/62500)⟩, ⟨areaIndex (0,1,9),true,(223213/1000000)⟩, ⟨areaIndex (0,1,8),true,(374729/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(223363/1000000)⟩, ⟨areaIndex (2,8,9),true,(149037/1000000)⟩, ⟨areaIndex (3,7,9),true,(4731/31250)⟩,
   ⟨areaIndex (1,7,9),true,(65799/250000)⟩, ⟨areaIndex (0,4,8),true,(17851/62500)⟩, ⟨areaIndex (5,8,9),true,(78951/500000)⟩,
   ⟨areaIndex (3,5,9),true,(185971/1000000)⟩, ⟨areaIndex (0,4,7),true,(66631/250000)⟩, ⟨areaIndex (0,2,9),true,(75777/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 54,[33, 464, 13],⟨areaIndex (0,8,9),true,(174797/500000)⟩⟩, .regular ⟨.polynomial 64,[22, 17, 52],⟨areaIndex (1,3,5),true,(460057/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[460, 455, 17],⟨areaIndex (1,4,8),true,(2463/8000)⟩⟩, .regular ⟨.polynomial 62,[19, 456, 53],⟨areaIndex (1,5,8),true,(7091/20000)⟩⟩,
   .regular ⟨.polynomial 26,[452, 8, 437],⟨areaIndex (2,4,9),true,(335037/1000000)⟩⟩, .regular ⟨.polynomial 56,[23, 443, 20],⟨areaIndex (3,4,7),true,(318951/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 439, 14],⟨areaIndex (4,5,9),true,(103003/250000)⟩⟩, .support 57 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 428] ⟨areaIndex (3,5,7),true,(6843/50000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[439, 29, 478, 25, 44, 4, 447],⟨areaIndex (5,7,8),true,(3263/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[55, 462, 42, 26, 16, 6],⟨areaIndex (4,7,8),true,(123297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[56, 463, 43, 27, 41, 40, 443],⟨areaIndex (4,7,9),true,(45013/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[57, 464, 44, 28, 10, 25],⟨areaIndex (7,8,9),true,(68343/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(68343/500000)⟩, ⟨areaIndex (4,7,9),true,(45013/125000)⟩, ⟨areaIndex (4,7,8),true,(123297/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(3263/25000)⟩, ⟨areaIndex (3,5,7),true,(6843/50000)⟩, ⟨areaIndex (4,5,9),true,(103003/250000)⟩,
   ⟨areaIndex (3,4,7),true,(318951/1000000)⟩, ⟨areaIndex (2,4,9),true,(335037/1000000)⟩, ⟨areaIndex (1,5,8),true,(7091/20000)⟩,
   ⟨areaIndex (1,4,8),true,(2463/8000)⟩, ⟨areaIndex (1,3,5),true,(460057/1000000)⟩, ⟨areaIndex (0,8,9),true,(174797/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[437, 445, 11, 19, 442, 440],⟨areaIndex (0,1,8),false,(129131/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[438, 446, 12, 20, 438],⟨areaIndex (0,4,8),false,(437543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[439, 447, 13, 21, 17, 437],⟨areaIndex (1,4,8),false,(84197/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, false⟩,[440, 448, 14, 22, 26, 10],⟨areaIndex (2,8,9),true,(37273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[51, 4, 480, 49, 485, 28, 9],⟨areaIndex (4,5,7),true,(37777/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, false⟩,[52, 5, 481, 50, 3, 450],⟨areaIndex (4,7,8),false,(213559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[3, 8, 471, 476, 448, 4],⟨areaIndex (0,4,7),false,(422673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 9, 472, 477, 479, 39],⟨areaIndex (1,3,7),true,(195517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[443, 9, 26, 478, 494, 489, 42],⟨areaIndex (0,5,7),true,(24747/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[444, 454, 35, 18, 495, 490, 43],⟨areaIndex (0,5,8),true,(14103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[445, 455, 36, 19, 23, 447],⟨areaIndex (0,8,9),false,(462401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[446, 456, 37, 20, 483, 463],⟨areaIndex (3,4,8),true,(52093/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(52093/500000)⟩, ⟨areaIndex (0,8,9),false,(462401/1000000)⟩, ⟨areaIndex (0,5,8),true,(14103/125000)⟩,
   ⟨areaIndex (0,5,7),true,(24747/250000)⟩, ⟨areaIndex (1,3,7),true,(195517/1000000)⟩, ⟨areaIndex (0,4,7),false,(422673/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(213559/1000000)⟩, ⟨areaIndex (4,5,7),true,(37777/200000)⟩, ⟨areaIndex (2,8,9),true,(37273/250000)⟩,
   ⟨areaIndex (1,4,8),false,(84197/200000)⟩, ⟨areaIndex (0,4,8),false,(437543/1000000)⟩, ⟨areaIndex (0,1,8),false,(129131/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[445, 36, 463, 0, 494, 34, 3],⟨areaIndex (0,7,8),true,(121699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[446, 37, 464, 1, 485, 23],⟨areaIndex (1,3,8),true,(9629/50000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 16],⟨areaIndex (0,4,9),true,(375923/500000)⟩⟩, .regular ⟨.polynomial 58,[480, 15],⟨areaIndex (1,4,9),true,(92067/125000)⟩⟩,
   .regular ⟨.polynomial 33,[45, 3, 481],⟨areaIndex (0,1,8),true,(187897/500000)⟩⟩, .regular ⟨.polynomial 36,[4, 493, 17],⟨areaIndex (0,8,9),true,(70277/200000)⟩⟩,
   .regular ⟨.polynomial 65,[10, 46, 22],⟨areaIndex (1,3,5),true,(116197/250000)⟩⟩, .regular ⟨.polynomial 63,[489, 484, 21],⟨areaIndex (1,4,8),true,(309297/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[455, 0, 465],⟨areaIndex (1,8,9),false,(61501/125000)⟩⟩, .regular ⟨.polynomial 38,[49, 486, 24],⟨areaIndex (1,5,8),true,(355931/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[482, 18, 467],⟨areaIndex (2,4,9),true,(83773/250000)⟩⟩, .regular ⟨.polynomial 42,[11, 474, 47],⟨areaIndex (3,4,5),true,(44787/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(44787/125000)⟩, ⟨areaIndex (2,4,9),true,(83773/250000)⟩, ⟨areaIndex (1,5,8),true,(355931/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(61501/125000)⟩, ⟨areaIndex (1,4,8),true,(309297/1000000)⟩, ⟨areaIndex (1,3,5),true,(116197/250000)⟩,
   ⟨areaIndex (0,8,9),true,(70277/200000)⟩, ⟨areaIndex (0,1,8),true,(187897/500000)⟩, ⟨areaIndex (1,4,9),true,(92067/125000)⟩,
   ⟨areaIndex (0,4,9),true,(375923/500000)⟩, ⟨areaIndex (1,3,8),true,(9629/50000)⟩, ⟨areaIndex (0,7,8),true,(121699/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 5,[510, 9, 37, 505, 466],⟨areaIndex (0,5,9),true,(19407/125000)⟩⟩, .regular ⟨.polynomial 45,[497, 490, 11, 495, 22],⟨areaIndex (1,3,7),true,(97927/500000)⟩⟩,
   .regular ⟨.polynomial 6,[498, 477, 7, 14, 459],⟨areaIndex (1,3,8),true,(12089/62500)⟩⟩, .regular ⟨.polynomial 59,[42, 32, 508, 11, 464],⟨areaIndex (1,4,5),true,(182387/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[500, 473, 8, 480, 463],⟨areaIndex (3,4,8),true,(52167/500000)⟩⟩, .regular ⟨.polynomial 66,[51, 494, 16, 499, 23],⟨areaIndex (0,1,7),true,(84531/500000)⟩⟩,
   .regular ⟨.polynomial 60,[500, 33, 495, 25, 24],⟨areaIndex (1,5,7),true,(139093/1000000)⟩⟩, .regular ⟨.polynomial 61,[50, 496, 18, 11, 30],⟨areaIndex (4,7,8),true,(124299/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 477, 14, 12, 11],⟨areaIndex (0,4,8),true,(36491/125000)⟩⟩, .regular ⟨.polynomial 67,[16, 478, 15, 13, 31],⟨areaIndex (1,8,9),true,(328267/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 0, 16, 499, 33],⟨areaIndex (7,8,9),true,(14061/100000)⟩⟩, .regular ⟨.polynomial 48,[15, 55, 13, 480, 14],⟨areaIndex (4,5,8),true,(83271/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(83271/500000)⟩, ⟨areaIndex (7,8,9),true,(14061/100000)⟩, ⟨areaIndex (1,8,9),true,(328267/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(36491/125000)⟩, ⟨areaIndex (4,7,8),true,(124299/1000000)⟩, ⟨areaIndex (1,5,7),true,(139093/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(84531/500000)⟩, ⟨areaIndex (3,4,8),true,(52167/500000)⟩, ⟨areaIndex (1,4,5),true,(182387/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(12089/62500)⟩, ⟨areaIndex (1,3,7),true,(97927/500000)⟩, ⟨areaIndex (0,5,9),true,(19407/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 70,[49, 13, 21, 509, 471],⟨areaIndex (0,2,9),true,(80911/500000)⟩⟩, .regular ⟨.polynomial 72,[0, 482, 19, 14, 474],⟨areaIndex (2,8,9),true,(943/6250)⟩⟩,
   .regular ⟨.polynomial 14,[18, 514, 483, 8, 22, 25, 17],⟨areaIndex (0,4,7),true,(272603/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 515, 44, 521, 491, 30, 32],⟨areaIndex (3,5,9),true,(191269/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[491, 24, 489, 12, 0, 20, 476],⟨areaIndex (5,8,9),true,(16171/100000)⟩⟩, .regular ⟨.polynomial 17,[486, 11, 23, 511, 26, 506, 39],⟨areaIndex (1,7,9),true,(135213/500000)⟩⟩,
   .regular ⟨.polynomial 51,[524, 8, 518, 15, 54, 507, 41],⟨areaIndex (3,7,9),true,(154677/1000000)⟩⟩, .regular ⟨.polynomial 71,[26, 10, 40],⟨areaIndex (0,1,4),true,(246737/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[14, 31, 509],⟨areaIndex (0,1,8),true,(383761/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 34, 11],⟨areaIndex (0,1,9),true,(249627/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[528, 522, 3],⟨areaIndex (0,3,9),true,(340677/1000000)⟩⟩, .regular ⟨.polynomial 54,[34, 523, 12],⟨areaIndex (0,8,9),true,(355309/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(355309/1000000)⟩, ⟨areaIndex (0,3,9),true,(340677/1000000)⟩, ⟨areaIndex (0,1,9),true,(249627/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(383761/1000000)⟩, ⟨areaIndex (0,1,4),true,(246737/1000000)⟩, ⟨areaIndex (3,7,9),true,(154677/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(135213/500000)⟩, ⟨areaIndex (5,8,9),true,(16171/100000)⟩, ⟨areaIndex (3,5,9),true,(191269/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(272603/1000000)⟩, ⟨areaIndex (2,8,9),true,(943/6250)⟩, ⟨areaIndex (0,2,9),true,(80911/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 64,[22, 17, 52],⟨areaIndex (1,3,5),true,(471807/1000000)⟩⟩, .regular ⟨.polynomial 55,[519, 514, 17],⟨areaIndex (1,4,8),true,(310299/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 515, 53],⟨areaIndex (1,5,8),true,(362613/1000000)⟩⟩, .regular ⟨.polynomial 26,[511, 13, 496],⟨areaIndex (2,4,9),true,(4211/12500)⟩⟩,
   .regular ⟨.polynomial 56,[23, 502, 20],⟨areaIndex (3,4,7),true,(321633/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 498, 12],⟨areaIndex (4,5,9),true,(105313/250000)⟩⟩,
   .support 57 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 487] ⟨areaIndex (3,5,7),true,(138011/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[498, 29, 537, 25, 45, 4, 506],⟨areaIndex (5,7,8),true,(26367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[55, 521, 43, 26, 23, 6],⟨areaIndex (4,7,8),true,(125671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[56, 522, 44, 27, 42, 41, 502],⟨areaIndex (4,7,9),true,(363249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[57, 523, 45, 28, 10, 24],⟨areaIndex (7,8,9),true,(35329/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[496, 504, 11, 26, 501, 499],⟨areaIndex (0,1,8),false,(103279/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(103279/200000)⟩, ⟨areaIndex (7,8,9),true,(35329/250000)⟩, ⟨areaIndex (4,7,9),true,(363249/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(125671/1000000)⟩, ⟨areaIndex (5,7,8),true,(26367/200000)⟩, ⟨areaIndex (3,5,7),true,(138011/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(105313/250000)⟩, ⟨areaIndex (3,4,7),true,(321633/1000000)⟩, ⟨areaIndex (2,4,9),true,(4211/12500)⟩,
   ⟨areaIndex (1,5,8),true,(362613/1000000)⟩, ⟨areaIndex (1,4,8),true,(310299/1000000)⟩, ⟨areaIndex (1,3,5),true,(471807/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[497, 505, 12, 27, 497],⟨areaIndex (0,4,8),false,(107957/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[498, 506, 13, 28, 17, 496],⟨areaIndex (1,4,8),false,(103177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, false⟩,[499, 507, 14, 29, 25, 10],⟨areaIndex (2,8,9),true,(19137/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[52, 4, 539, 50, 544, 27, 9],⟨areaIndex (4,5,7),true,(194183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, false⟩,[53, 5, 540, 51, 3, 509],⟨areaIndex (4,7,8),false,(3232/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[3, 8, 530, 535, 507, 4],⟨areaIndex (0,4,7),false,(104537/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 9, 531, 536, 538, 39],⟨areaIndex (1,3,7),true,(49993/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[502, 9, 25, 537, 553, 548, 42],⟨areaIndex (0,5,7),true,(49737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[503, 513, 34, 18, 554, 549, 43],⟨areaIndex (0,5,8),true,(114601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[504, 514, 35, 19, 23, 506],⟨areaIndex (0,8,9),false,(457269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[505, 515, 36, 20, 542, 522],⟨areaIndex (3,4,8),true,(52219/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[504, 35, 522, 0, 553, 32, 3],⟨areaIndex (0,7,8),true,(122757/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(122757/1000000)⟩, ⟨areaIndex (3,4,8),true,(52219/500000)⟩, ⟨areaIndex (0,8,9),false,(457269/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(114601/1000000)⟩, ⟨areaIndex (0,5,7),true,(49737/500000)⟩, ⟨areaIndex (1,3,7),true,(49993/250000)⟩,
   ⟨areaIndex (0,4,7),false,(104537/250000)⟩, ⟨areaIndex (4,7,8),false,(3232/15625)⟩, ⟨areaIndex (4,5,7),true,(194183/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(19137/125000)⟩, ⟨areaIndex (1,4,8),false,(103177/250000)⟩, ⟨areaIndex (0,4,8),false,(107957/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[505, 36, 523, 1, 544, 23],⟨areaIndex (1,3,8),true,(194879/1000000)⟩⟩, .regular ⟨.polynomial 0,[1, 16],⟨areaIndex (0,4,9),true,(377639/500000)⟩⟩,
   .regular ⟨.polynomial 58,[539, 15],⟨areaIndex (1,4,9),true,(370583/500000)⟩⟩, .regular ⟨.polynomial 33,[45, 3, 540],⟨areaIndex (0,1,8),true,(384819/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 552, 17],⟨areaIndex (0,8,9),true,(357073/1000000)⟩⟩, .regular ⟨.polynomial 65,[10, 46, 22],⟨areaIndex (1,3,5),true,(119269/250000)⟩⟩,
   .regular ⟨.polynomial 63,[548, 543, 21],⟨areaIndex (1,4,8),true,(311671/1000000)⟩⟩, .regular ⟨.polynomial 4,[514, 0, 524],⟨areaIndex (1,8,9),false,(244817/500000)⟩⟩,
   .regular ⟨.polynomial 38,[49, 545, 24],⟨areaIndex (1,5,8),true,(45491/125000)⟩⟩, .regular ⟨.polynomial 40,[541, 18, 526],⟨areaIndex (2,4,9),true,(42387/125000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 533, 46],⟨areaIndex (3,4,5),true,(18199/50000)⟩⟩, .regular ⟨.polynomial 5,[569, 9, 37, 564, 525],⟨areaIndex (0,5,9),true,(160009/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(160009/1000000)⟩, ⟨areaIndex (3,4,5),true,(18199/50000)⟩, ⟨areaIndex (2,4,9),true,(42387/125000)⟩,
   ⟨areaIndex (1,5,8),true,(45491/125000)⟩, ⟨areaIndex (1,8,9),false,(244817/500000)⟩, ⟨areaIndex (1,4,8),true,(311671/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(119269/250000)⟩, ⟨areaIndex (0,8,9),true,(357073/1000000)⟩, ⟨areaIndex (0,1,8),true,(384819/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(370583/500000)⟩, ⟨areaIndex (0,4,9),true,(377639/500000)⟩, ⟨areaIndex (1,3,8),true,(194879/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 45,[556, 549, 11, 554, 22],⟨areaIndex (1,3,7),true,(2003/10000)⟩⟩, .regular ⟨.polynomial 6,[557, 536, 7, 14, 518],⟨areaIndex (1,3,8),true,(195821/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[42, 32, 567, 11, 523],⟨areaIndex (1,4,5),true,(196409/1000000)⟩⟩, .regular ⟨.polynomial 9,[559, 532, 8, 539, 522],⟨areaIndex (3,4,8),true,(104581/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[49, 553, 16, 558, 23],⟨areaIndex (0,1,7),true,(44439/250000)⟩⟩, .regular ⟨.polynomial 60,[559, 33, 554, 25, 24],⟨areaIndex (1,5,7),true,(146579/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[57, 555, 18, 11, 30],⟨areaIndex (4,7,8),true,(15833/125000)⟩⟩, .regular ⟨.polynomial 67,[15, 536, 14, 12, 11],⟨areaIndex (0,4,8),true,(150191/500000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 537, 15, 13, 31],⟨areaIndex (1,8,9),true,(21287/62500)⟩⟩, .regular ⟨.polynomial 47,[21, 0, 16, 558, 33],⟨areaIndex (7,8,9),true,(18159/125000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 53, 13, 539, 14],⟨areaIndex (4,5,8),true,(86029/500000)⟩⟩, .regular ⟨.polynomial 70,[49, 13, 21, 568, 530],⟨areaIndex (0,2,9),true,(86597/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(86597/500000)⟩, ⟨areaIndex (4,5,8),true,(86029/500000)⟩, ⟨areaIndex (7,8,9),true,(18159/125000)⟩,
   ⟨areaIndex (1,8,9),true,(21287/62500)⟩, ⟨areaIndex (0,4,8),true,(150191/500000)⟩, ⟨areaIndex (4,7,8),true,(15833/125000)⟩,
   ⟨areaIndex (1,5,7),true,(146579/1000000)⟩, ⟨areaIndex (0,1,7),true,(44439/250000)⟩, ⟨areaIndex (3,4,8),true,(104581/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(196409/1000000)⟩, ⟨areaIndex (1,3,8),true,(195821/1000000)⟩, ⟨areaIndex (1,3,7),true,(2003/10000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 72,[0, 541, 19, 14, 533],⟨areaIndex (2,8,9),true,(4871/31250)⟩⟩, .regular ⟨.polynomial 14,[18, 573, 542, 8, 22, 25, 17],⟨areaIndex (0,4,7),true,(278779/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 574, 44, 580, 550, 30, 32],⟨areaIndex (3,5,9),true,(98383/500000)⟩⟩, .regular ⟨.polynomial 16,[550, 24, 548, 12, 0, 20, 535],⟨areaIndex (5,8,9),true,(166073/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[545, 11, 23, 570, 26, 565, 39],⟨areaIndex (1,7,9),true,(277841/1000000)⟩⟩, .regular ⟨.polynomial 51,[583, 8, 577, 15, 54, 566, 41],⟨areaIndex (3,7,9),true,(157959/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[26, 10, 40],⟨areaIndex (0,1,4),true,(272493/1000000)⟩⟩, .regular ⟨.polynomial 68,[14, 31, 568],⟨areaIndex (0,1,8),true,(393513/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 34, 11],⟨areaIndex (0,1,9),true,(69209/250000)⟩⟩, .regular ⟨.polynomial 22,[587, 581, 3],⟨areaIndex (0,3,9),true,(343959/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[34, 582, 12],⟨areaIndex (0,8,9),true,(361029/1000000)⟩⟩, .regular ⟨.polynomial 64,[22, 17, 52],⟨areaIndex (1,3,5),true,(48489/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(48489/100000)⟩, ⟨areaIndex (0,8,9),true,(361029/1000000)⟩, ⟨areaIndex (0,3,9),true,(343959/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(69209/250000)⟩, ⟨areaIndex (0,1,8),true,(393513/1000000)⟩, ⟨areaIndex (0,1,4),true,(272493/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(157959/1000000)⟩, ⟨areaIndex (1,7,9),true,(277841/1000000)⟩, ⟨areaIndex (5,8,9),true,(166073/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(98383/500000)⟩, ⟨areaIndex (0,4,7),true,(278779/1000000)⟩, ⟨areaIndex (2,8,9),true,(4871/31250)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 55,[578, 573, 17],⟨areaIndex (1,4,8),true,(39083/125000)⟩⟩, .regular ⟨.polynomial 24,[0, 16, 554],⟨areaIndex (1,4,9),true,(46641/62500)⟩⟩,
   .regular ⟨.polynomial 62,[20, 575, 54],⟨areaIndex (1,5,8),true,(185707/500000)⟩⟩, .regular ⟨.polynomial 26,[571, 14, 556],⟨areaIndex (2,4,9),true,(21367/62500)⟩⟩,
   .regular ⟨.polynomial 56,[24, 562, 21],⟨areaIndex (3,4,7),true,(64849/200000)⟩⟩, .regular ⟨.polynomial 28,[18, 558, 13],⟨areaIndex (4,5,9),true,(431131/1000000)⟩⟩,
   .support 57 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [1, 547] ⟨areaIndex (3,5,7),true,(34783/250000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[558, 30, 597, 26, 46, 4, 566],⟨areaIndex (5,7,8),true,(16691/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[56, 581, 44, 27, 24, 7],⟨areaIndex (4,7,8),true,(128423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[57, 582, 45, 28, 43, 7, 562],⟨areaIndex (4,7,9),true,(91891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,8,9, true⟩,[58, 583, 46, 29, 11, 25],⟨areaIndex (7,8,9),true,(2281/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[556, 564, 12, 27, 561, 559],⟨areaIndex (0,1,8),false,(516223/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(516223/1000000)⟩, ⟨areaIndex (7,8,9),true,(2281/15625)⟩, ⟨areaIndex (4,7,9),true,(91891/250000)⟩,
   ⟨areaIndex (4,7,8),true,(128423/1000000)⟩, ⟨areaIndex (5,7,8),true,(16691/125000)⟩, ⟨areaIndex (3,5,7),true,(34783/250000)⟩,
   ⟨areaIndex (4,5,9),true,(431131/1000000)⟩, ⟨areaIndex (3,4,7),true,(64849/200000)⟩, ⟨areaIndex (2,4,9),true,(21367/62500)⟩,
   ⟨areaIndex (1,5,8),true,(185707/500000)⟩, ⟨areaIndex (1,4,9),true,(46641/62500)⟩, ⟨areaIndex (1,4,8),true,(39083/125000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[557, 565, 13, 28, 557],⟨areaIndex (0,4,8),false,(106527/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[558, 566, 14, 29, 18, 556],⟨areaIndex (1,4,8),false,(16167/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, false⟩,[559, 567, 15, 30, 26, 10],⟨areaIndex (2,8,9),true,(31707/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, false⟩,[53, 4, 599, 51, 2, 568],⟨areaIndex (4,7,8),false,(25011/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[2, 7, 589, 594, 596, 38],⟨areaIndex (1,3,7),true,(102373/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[560, 7, 24, 595, 611, 606, 41],⟨areaIndex (0,5,7),true,(1562/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[561, 571, 33, 17, 21, 563],⟨areaIndex (0,8,9),false,(28257/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[562, 572, 34, 18, 599, 579],⟨areaIndex (3,4,8),true,(26171/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[561, 33, 579, 0, 610, 30, 2],⟨areaIndex (0,7,8),true,(123831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[562, 34, 580, 1, 601, 21],⟨areaIndex (1,3,8),true,(197423/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 13],⟨areaIndex (0,4,9),true,(11861/15625)⟩⟩, .regular ⟨.polynomial 33,[42, 2, 596],⟨areaIndex (0,1,8),true,(394587/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(394587/1000000)⟩, ⟨areaIndex (0,4,9),true,(11861/15625)⟩, ⟨areaIndex (1,3,8),true,(197423/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(123831/1000000)⟩, ⟨areaIndex (3,4,8),true,(26171/250000)⟩, ⟨areaIndex (0,8,9),false,(28257/62500)⟩,
   ⟨areaIndex (0,5,7),true,(1562/15625)⟩, ⟨areaIndex (1,3,7),true,(102373/500000)⟩, ⟨areaIndex (4,7,8),false,(25011/125000)⟩,
   ⟨areaIndex (2,8,9),true,(31707/200000)⟩, ⟨areaIndex (1,4,8),false,(16167/40000)⟩, ⟨areaIndex (0,4,8),false,(106527/250000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 36,[3, 608, 13],⟨areaIndex (0,8,9),true,(72563/200000)⟩⟩, .regular ⟨.polynomial 65,[8, 43, 18],⟨areaIndex (1,3,5),true,(490457/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[604, 599, 17],⟨areaIndex (1,4,8),true,(314423/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 42, 580],⟨areaIndex (1,4,9),true,(149603/200000)⟩⟩,
   .regular ⟨.polynomial 4,[571, 1, 581],⟨areaIndex (1,8,9),false,(243441/500000)⟩⟩, .regular ⟨.polynomial 38,[47, 602, 21],⟨areaIndex (1,5,8),true,(373107/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[598, 15, 583],⟨areaIndex (2,4,9),true,(68907/200000)⟩⟩, .regular ⟨.polynomial 45,[611, 604, 9, 609, 17],⟨areaIndex (1,3,7),true,(102557/500000)⟩⟩,
   .regular ⟨.polynomial 6,[612, 591, 6, 12, 573],⟨areaIndex (1,3,8),true,(198421/1000000)⟩⟩, .regular ⟨.polynomial 59,[38, 27, 622, 5, 578],⟨areaIndex (1,4,5),true,(106259/500000)⟩⟩,
   .regular ⟨.polynomial 9,[614, 587, 7, 594, 577],⟨areaIndex (3,4,8),true,(104867/1000000)⟩⟩, .regular ⟨.polynomial 66,[45, 608, 14, 613, 19],⟨areaIndex (0,1,7),true,(187131/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(187131/1000000)⟩, ⟨areaIndex (3,4,8),true,(104867/1000000)⟩, ⟨areaIndex (1,4,5),true,(106259/500000)⟩,
   ⟨areaIndex (1,3,8),true,(198421/1000000)⟩, ⟨areaIndex (1,3,7),true,(102557/500000)⟩, ⟨areaIndex (2,4,9),true,(68907/200000)⟩,
   ⟨areaIndex (1,5,8),true,(373107/1000000)⟩, ⟨areaIndex (1,8,9),false,(243441/500000)⟩, ⟨areaIndex (1,4,9),true,(149603/200000)⟩,
   ⟨areaIndex (1,4,8),true,(314423/1000000)⟩, ⟨areaIndex (1,3,5),true,(490457/1000000)⟩, ⟨areaIndex (0,8,9),true,(72563/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 61,[52, 609, 15, 9, 24],⟨areaIndex (4,7,8),true,(64769/500000)⟩⟩, .regular ⟨.polynomial 67,[13, 590, 12, 10, 8],⟨areaIndex (0,4,8),true,(38709/125000)⟩⟩,
   .regular ⟨.polynomial 67,[14, 591, 13, 11, 25],⟨areaIndex (1,8,9),true,(353839/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 0, 14, 612, 27],⟨areaIndex (7,8,9),true,(150241/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 48, 10, 593, 11],⟨areaIndex (4,5,8),true,(35703/200000)⟩⟩, .regular ⟨.polynomial 70,[44, 10, 18, 622, 584],⟨areaIndex (0,2,9),true,(23199/125000)⟩⟩,
   .regular ⟨.polynomial 72,[0, 595, 17, 11, 587],⟨areaIndex (2,8,9),true,(40409/250000)⟩⟩, .regular ⟨.polynomial 73,[252, 627, 12, 7, 624, 53, 586],⟨areaIndex (0,2,7),true,(66191/500000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 628, 597, 8, 16, 23, 15],⟨areaIndex (0,4,7),true,(8939/31250)⟩⟩, .regular ⟨.polynomial 17,[598, 9, 20, 623, 22, 618, 32],⟨areaIndex (1,7,9),true,(142853/500000)⟩⟩,
   .regular ⟨.polynomial 51,[636, 7, 630, 13, 48, 619, 34],⟨areaIndex (3,7,9),true,(80729/500000)⟩⟩, .regular ⟨.polynomial 53,[11, 637, 15],⟨areaIndex (0,1,3),true,(97049/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(97049/200000)⟩, ⟨areaIndex (3,7,9),true,(80729/500000)⟩, ⟨areaIndex (1,7,9),true,(142853/500000)⟩,
   ⟨areaIndex (0,4,7),true,(8939/31250)⟩, ⟨areaIndex (0,2,7),true,(66191/500000)⟩, ⟨areaIndex (2,8,9),true,(40409/250000)⟩,
   ⟨areaIndex (0,2,9),true,(23199/125000)⟩, ⟨areaIndex (4,5,8),true,(35703/200000)⟩, ⟨areaIndex (7,8,9),true,(150241/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(353839/1000000)⟩, ⟨areaIndex (0,4,8),true,(38709/125000)⟩, ⟨areaIndex (4,7,8),true,(64769/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 71,[24, 10, 34],⟨areaIndex (0,1,4),true,(75021/250000)⟩⟩, .regular ⟨.polynomial 68,[13, 28, 622],⟨areaIndex (0,1,8),true,(201981/500000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 31, 11],⟨areaIndex (0,1,9),true,(305689/1000000)⟩⟩, .regular ⟨.polynomial 74,[7, 6, 620],⟨areaIndex (0,2,4),true,(51143/100000)⟩⟩,
   .regular ⟨.polynomial 22,[642, 636, 5],⟨areaIndex (0,3,9),true,(173729/500000)⟩⟩, .regular ⟨.polynomial 23,[15, 28, 606],⟨areaIndex (0,4,9),true,(765487/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[33, 638, 14],⟨areaIndex (0,8,9),true,(11471/31250)⟩⟩, .regular ⟨.polynomial 55,[633, 628, 18],⟨areaIndex (1,4,8),true,(157769/500000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 17, 609],⟨areaIndex (1,4,9),true,(762377/1000000)⟩⟩, .regular ⟨.polynomial 26,[625, 14, 610],⟨areaIndex (2,4,9),true,(86909/250000)⟩⟩,
   .regular ⟨.polynomial 27,[23, 617, 17],⟨areaIndex (3,4,5),true,(188191/500000)⟩⟩, .regular ⟨.polynomial 56,[24, 617, 22],⟨areaIndex (3,4,7),true,(65481/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(65481/200000)⟩, ⟨areaIndex (3,4,5),true,(188191/500000)⟩, ⟨areaIndex (2,4,9),true,(86909/250000)⟩,
   ⟨areaIndex (1,4,9),true,(762377/1000000)⟩, ⟨areaIndex (1,4,8),true,(157769/500000)⟩, ⟨areaIndex (0,8,9),true,(11471/31250)⟩,
   ⟨areaIndex (0,4,9),true,(765487/1000000)⟩, ⟨areaIndex (0,3,9),true,(173729/500000)⟩, ⟨areaIndex (0,2,4),true,(51143/100000)⟩,
   ⟨areaIndex (0,1,9),true,(305689/1000000)⟩, ⟨areaIndex (0,1,8),true,(201981/500000)⟩, ⟨areaIndex (0,1,4),true,(75021/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 31,[1],⟨areaIndex (2,3,5),false,(311809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[49, 634, 40, 25, 23, 5],⟨areaIndex (4,7,8),true,(131479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[50, 635, 41, 26, 8, 5, 615],⟨areaIndex (4,7,9),true,(374721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[608, 616, 8, 25, 14, 606],⟨areaIndex (1,4,8),false,(395119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[0, 2, 637, 642, 0],⟨areaIndex (1,4,7),false,(2133/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[608, 618, 26, 9, 645, 625],⟨areaIndex (3,4,8),true,(104983/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(104983/1000000)⟩, ⟨areaIndex (1,4,7),false,(2133/12500)⟩, ⟨areaIndex (1,4,8),false,(395119/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(374721/1000000)⟩, ⟨areaIndex (4,7,8),true,(131479/1000000)⟩, ⟨areaIndex (2,3,5),false,(311809/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(97049/200000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(187131/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(201981/500000)⟩, ⟨areaIndex (0,1,9),true,(305689/1000000)⟩, ⟨areaIndex (0,2,4),true,(51143/100000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(173729/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(8939/31250)⟩, ⟨areaIndex (0,4,9),true,(765487/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(106259/500000)⟩, ⟨areaIndex (1,4,7),false,(2133/12500)⟩,
   ⟨areaIndex (1,4,9),true,(762377/1000000)⟩, ⟨areaIndex (1,7,9),true,(142853/500000)⟩, ⟨areaIndex (2,3,5),false,(311809/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(86909/250000)⟩,
   ⟨areaIndex (3,4,5),true,(188191/500000)⟩, ⟨areaIndex (3,4,7),true,(65481/200000)⟩, ⟨areaIndex (3,4,8),true,(104983/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(374721/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmpStage1
