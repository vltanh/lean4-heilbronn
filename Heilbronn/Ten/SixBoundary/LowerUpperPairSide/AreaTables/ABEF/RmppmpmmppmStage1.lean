module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(279099/500000)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((24301/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(181481/250000)), ((212863/1000000),(700847/1000000)), ((78211/200000),(907/1000)), ((199947/500000),(174127/200000)), ((159939/200000),(1)), ((119863/1000000),(116761/200000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩, ⟨areaIndex (1,5,9),false,(38240410779/40000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(432846910377/500000000000)⟩, ⟨areaIndex (0,1,9),false,(573065501021/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(58430664373/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(380356743803/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (962179783/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (38240410779/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293619/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (432846910377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (573065501021/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (58430664373/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (380356743803/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,4,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 1 4 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 5 1 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 7 1 4 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 2 0 4 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 8 2 3 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 4 9 0 1 3 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def relation35 : Relation := .fan (1,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,5,8) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,4,5) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (4,5,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 0 3 1 4 7 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 9 1 3 7 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 8 1 3 4 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,7,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,4,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 4 3 5 7 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 47],⟨areaIndex (4,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 40, 23],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 38, 18],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 3,[64, 43, 61, 47, 15],⟨areaIndex (1,2,5),true,(96213/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 39, 63, 46, 10],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 5,[48, 43, 47, 46, 7],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 27, 46, 37, 6],⟨areaIndex (1,3,9),true,(48209/500000)⟩⟩, .regular ⟨.polynomial 7,[66, 26, 57, 42, 14],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 24, 57, 44, 10],⟨areaIndex (0,4,8),true,(227501/1000000)⟩⟩, .regular ⟨.polynomial 9,[50, 25, 45, 33, 11],⟨areaIndex (3,4,8),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 33, 50, 37, 10],⟨areaIndex (1,5,7),true,(94977/1000000)⟩⟩, .regular ⟨.polynomial 11,[47, 31, 44, 1, 10],⟨areaIndex (1,3,8),true,(25229/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(25229/200000)⟩, ⟨areaIndex (1,5,7),true,(94977/1000000)⟩, ⟨areaIndex (3,4,8),true,(101183/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(227501/1000000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩, ⟨areaIndex (1,3,9),true,(48209/500000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (1,2,5),true,(96213/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (1,5,8),false,(804171/1000000)⟩, ⟨areaIndex (4,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 26, 46, 28, 9],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 13,[8, 29, 58, 48, 20],⟨areaIndex (1,8,9),true,(230123/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 65, 30, 74, 49, 66, 11],⟨areaIndex (0,3,4),true,(161141/500000)⟩⟩, .regular ⟨.polynomial 15,[45, 68, 42, 0, 44, 69, 24],⟨areaIndex (4,5,7),true,(94567/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 64, 32, 74, 2, 66, 18],⟨areaIndex (0,5,8),true,(60321/500000)⟩⟩, .regular ⟨.polynomial 17,[53, 63, 33, 74, 52, 64, 14],⟨areaIndex (0,4,7),true,(11863/62500)⟩⟩,
   .regular ⟨.polynomial 18,[9, 60, 34, 79, 63, 61, 25],⟨areaIndex (1,2,8),true,(122307/1000000)⟩⟩, .regular ⟨.polynomial 19,[51, 52, 42, 0, 46, 7, 17],⟨areaIndex (2,3,7),true,(429/3125)⟩⟩,
   .regular ⟨.polynomial 20,[80, 36, 72, 55, 76, 44, 27],⟨areaIndex (1,3,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 21,[76, 74, 1],⟨areaIndex (0,2,3),true,(4041/12500)⟩⟩,
   .regular ⟨.polynomial 22,[4, 29, 68],⟨areaIndex (4,7,9),false,(597329/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 30, 39],⟨areaIndex (0,8,9),false,(139909/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(139909/250000)⟩, ⟨areaIndex (4,7,9),false,(597329/1000000)⟩, ⟨areaIndex (0,2,3),true,(4041/12500)⟩,
   ⟨areaIndex (1,3,8),true,(132293/1000000)⟩, ⟨areaIndex (2,3,7),true,(429/3125)⟩, ⟨areaIndex (1,2,8),true,(122307/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(11863/62500)⟩, ⟨areaIndex (0,5,8),true,(60321/500000)⟩, ⟨areaIndex (4,5,7),true,(94567/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(161141/500000)⟩, ⟨areaIndex (1,8,9),true,(230123/1000000)⟩, ⟨areaIndex (4,5,8),true,(19871/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[26, 10, 40],⟨areaIndex (1,4,8),false,(285591/500000)⟩⟩, .regular ⟨.polynomial 25,[14, 58, 40],⟨areaIndex (1,5,8),true,(280977/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[55, 53, 10],⟨areaIndex (2,4,5),true,(280567/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 43, 41],⟨areaIndex (4,5,9),true,(57071/200000)⟩⟩,
   .support 28 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [84, 4] ⟨areaIndex (0,1,9),true,(31593/250000)⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [85, 4] ⟨areaIndex (0,1,4),true,(123223/1000000)⟩,
   .regular ⟨.polynomial 30,[24],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 31,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[64],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (2,3,4),false,(719433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[42, 56, 17, 86, 12, 66],⟨areaIndex (2,3,8),true,(107491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[42, 52, 81, 17, 96, 78, 77],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (2,3,8),true,(107491/1000000)⟩, ⟨areaIndex (2,3,4),false,(719433/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(123223/1000000)⟩, ⟨areaIndex (0,1,9),true,(31593/250000)⟩, ⟨areaIndex (4,5,9),true,(57071/200000)⟩,
   ⟨areaIndex (2,4,5),true,(280567/1000000)⟩, ⟨areaIndex (1,5,8),true,(280977/1000000)⟩, ⟨areaIndex (1,4,8),false,(285591/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[43, 52, 81, 27, 47, 46],⟨areaIndex (0,1,8),false,(519661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[44, 53, 82, 28, 7, 39],⟨areaIndex (1,4,8),false,(503297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[45, 54, 83, 29, 96, 41, 39],⟨areaIndex (1,5,8),false,(728267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[46, 55, 84, 30, 10, 74],⟨areaIndex (1,8,9),true,(58337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[16, 53, 86, 87, 90, 27, 12],⟨areaIndex (4,5,7),true,(126021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[45, 63, 15, 20, 10, 9],⟨areaIndex (2,5,8),false,(86391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 60, 75, 79, 83, 21],⟨areaIndex (1,3,7),true,(152683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[45, 59, 3, 79, 13, 92],⟨areaIndex (0,4,8),true,(57331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[46, 60, 4, 80, 15, 51],⟨areaIndex (0,8,9),false,(500889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[47, 61, 5, 81, 37, 17],⟨areaIndex (4,5,8),true,(100133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 61, 79, 35, 40, 78, 11],⟨areaIndex (2,3,7),true,(44427/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[15, 70, 74, 0, 16, 87],⟨areaIndex (1,5,7),true,(25571/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(25571/250000)⟩, ⟨areaIndex (2,3,7),true,(44427/250000)⟩, ⟨areaIndex (4,5,8),true,(100133/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(500889/1000000)⟩, ⟨areaIndex (0,4,8),true,(57331/250000)⟩, ⟨areaIndex (1,3,7),true,(152683/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(86391/125000)⟩, ⟨areaIndex (4,5,7),true,(126021/1000000)⟩, ⟨areaIndex (1,8,9),true,(58337/250000)⟩,
   ⟨areaIndex (1,5,8),false,(728267/1000000)⟩, ⟨areaIndex (1,4,8),false,(503297/1000000)⟩, ⟨areaIndex (0,1,8),false,(519661/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[16, 71, 75, 1, 14, 15],⟨areaIndex (3,4,7),false,(282331/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[17, 72, 76, 2, 17],⟨areaIndex (3,5,7),false,(159073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 65, 76, 77, 111, 108, 106],⟨areaIndex (0,1,7),true,(29507/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 69, 71, 41, 92, 8],⟨areaIndex (1,3,8),true,(141661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 67, 72, 74, 84, 5],⟨areaIndex (2,3,8),true,(7963/62500)⟩⟩, .regular ⟨.polynomial 33,[2, 100, 86],⟨areaIndex (0,1,8),true,(76007/250000)⟩⟩,
   .regular ⟨.polynomial 34,[106, 10, 44],⟨areaIndex (0,3,4),true,(423507/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 92, 84],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 89, 71],⟨areaIndex (1,5,8),true,(72071/250000)⟩⟩, .regular ⟨.polynomial 37,[86, 84, 16],⟨areaIndex (2,4,5),true,(312021/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 74, 72],⟨areaIndex (4,5,9),true,(286133/1000000)⟩⟩, .regular ⟨.polynomial 5,[3, 52, 101, 100, 61],⟨areaIndex (1,2,3),true,(6523/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(6523/62500)⟩, ⟨areaIndex (4,5,9),true,(286133/1000000)⟩, ⟨areaIndex (2,4,5),true,(312021/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(72071/250000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,3,4),true,(423507/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(76007/250000)⟩, ⟨areaIndex (2,3,8),true,(7963/62500)⟩, ⟨areaIndex (1,3,8),true,(141661/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(29507/250000)⟩, ⟨areaIndex (3,5,7),false,(159073/250000)⟩, ⟨areaIndex (3,4,7),false,(282331/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[101, 93, 8, 97, 22],⟨areaIndex (1,3,7),true,(77207/500000)⟩⟩, .regular ⟨.polynomial 6,[1, 82, 101, 92, 29],⟨areaIndex (1,3,9),true,(3227/31250)⟩⟩,
   .regular ⟨.polynomial 7,[32, 3, 112, 97, 69],⟨areaIndex (1,4,5),true,(113391/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 79, 99, 4, 65],⟨areaIndex (4,5,8),true,(101057/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[101, 116, 97, 9, 100, 117, 76],⟨areaIndex (4,7,8),true,(97253/1000000)⟩⟩, .regular ⟨.polynomial 17,[101, 111, 81, 14, 100, 112, 62],⟨areaIndex (0,4,7),true,(38853/200000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 82, 86, 101, 99, 90, 43],⟨areaIndex (1,3,8),true,(146571/1000000)⟩⟩, .regular ⟨.polynomial 43,[91, 100, 102, 87, 5, 2, 72],⟨areaIndex (7,8,9),true,(9307/100000)⟩⟩,
   .regular ⟨.polynomial 44,[115, 114, 0],⟨areaIndex (0,8,9),true,(27907/100000)⟩⟩, .regular ⟨.polynomial 45,[106, 102, 4],⟨areaIndex (1,4,8),true,(283253/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 72, 86],⟨areaIndex (1,8,9),false,(129513/250000)⟩⟩, .regular ⟨.polynomial 27,[7, 87, 85],⟨areaIndex (4,5,9),true,(287057/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(287057/1000000)⟩, ⟨areaIndex (1,8,9),false,(129513/250000)⟩, ⟨areaIndex (1,4,8),true,(283253/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(27907/100000)⟩, ⟨areaIndex (7,8,9),true,(9307/100000)⟩, ⟨areaIndex (1,3,8),true,(146571/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(38853/200000)⟩, ⟨areaIndex (4,7,8),true,(97253/1000000)⟩, ⟨areaIndex (4,5,8),true,(101057/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(113391/1000000)⟩, ⟨areaIndex (1,3,9),true,(3227/31250)⟩, ⟨areaIndex (1,3,7),true,(77207/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 28 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 27] ⟨areaIndex (0,1,9),true,(155167/1000000)⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [19, 35] ⟨areaIndex (0,1,4),true,(154451/1000000)⟩,
   .regular ⟨.polynomial 30,[14],⟨areaIndex (1,2,5),true,(6523/62500)⟩⟩, .regular ⟨.polynomial 32,[17],⟨areaIndex (2,3,4),false,(687979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[39, 109, 123, 25, 125, 111, 92],⟨areaIndex (4,7,9),true,(308113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[84, 0, 123, 11, 138, 21, 119],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[85, 94, 9, 34, 89, 88],⟨areaIndex (0,1,8),false,(519637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[86, 95, 10, 35, 5, 81],⟨areaIndex (1,4,8),false,(249963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[87, 96, 11, 36, 138, 83, 81],⟨areaIndex (1,5,8),false,(364119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[88, 97, 12, 37, 8, 116],⟨areaIndex (1,8,9),true,(118223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[37, 14, 128, 129, 132, 18, 10],⟨areaIndex (4,5,7),true,(65263/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[87, 105, 26, 16, 8, 51],⟨areaIndex (2,5,8),false,(2711/4000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(2711/4000)⟩, ⟨areaIndex (4,5,7),true,(65263/500000)⟩, ⟨areaIndex (1,8,9),true,(118223/500000)⟩,
   ⟨areaIndex (1,5,8),false,(364119/500000)⟩, ⟨areaIndex (1,4,8),false,(249963/500000)⟩, ⟨areaIndex (0,1,8),false,(519637/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (4,7,9),true,(308113/1000000)⟩, ⟨areaIndex (2,3,4),false,(687979/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(6523/62500)⟩, ⟨areaIndex (0,1,4),true,(154451/1000000)⟩, ⟨areaIndex (0,1,9),true,(155167/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 19, 117, 121, 125, 17],⟨areaIndex (1,3,7),true,(156369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[87, 101, 3, 15, 11, 134],⟨areaIndex (0,4,8),true,(7371/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[88, 102, 4, 16, 13, 93],⟨areaIndex (0,8,9),false,(493709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[89, 103, 5, 17, 128, 111],⟨areaIndex (3,4,8),true,(813/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[90, 104, 6, 18, 25, 16],⟨areaIndex (4,5,8),true,(102711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[8, 104, 122, 41, 29, 121, 36],⟨areaIndex (2,3,7),true,(182903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[58, 113, 117, 0, 15, 130],⟨areaIndex (1,5,7),true,(3227/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[59, 114, 118, 1, 15, 58],⟨areaIndex (3,4,7),false,(67551/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[60, 115, 119, 2, 60],⟨areaIndex (3,5,7),false,(631097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 108, 119, 120, 154, 151, 39],⟨areaIndex (0,1,7),true,(30489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 29, 114, 6, 135, 9],⟨areaIndex (1,3,8),true,(148837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 110, 115, 117, 127, 5],⟨areaIndex (2,3,8),true,(64611/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(64611/500000)⟩, ⟨areaIndex (1,3,8),true,(148837/1000000)⟩, ⟨areaIndex (0,1,7),true,(30489/250000)⟩,
   ⟨areaIndex (3,5,7),false,(631097/1000000)⟩, ⟨areaIndex (3,4,7),false,(67551/125000)⟩, ⟨areaIndex (1,5,7),true,(3227/31250)⟩,
   ⟨areaIndex (2,3,7),true,(182903/1000000)⟩, ⟨areaIndex (4,5,8),true,(102711/1000000)⟩, ⟨areaIndex (3,4,8),true,(813/8000)⟩,
   ⟨areaIndex (0,8,9),false,(493709/1000000)⟩, ⟨areaIndex (0,4,8),true,(7371/31250)⟩, ⟨areaIndex (1,3,7),true,(156369/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 0,[143, 31],⟨areaIndex (0,4,9),true,(697103/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 144, 130],⟨areaIndex (0,1,8),true,(76989/250000)⟩⟩,
   .regular ⟨.polynomial 34,[150, 12, 10],⟨areaIndex (0,3,4),true,(430497/1000000)⟩⟩, .regular ⟨.polynomial 35,[21, 136, 128],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 37,[129, 127, 17],⟨areaIndex (2,4,5),true,(158263/500000)⟩⟩, .regular ⟨.polynomial 38,[12, 117, 115],⟨areaIndex (4,5,9),true,(288711/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 40, 144, 143, 104],⟨areaIndex (1,2,3),true,(53447/500000)⟩⟩, .regular ⟨.polynomial 39,[144, 136, 8, 140, 23],⟨areaIndex (1,3,7),true,(15679/100000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 128, 145, 135, 28],⟨areaIndex (1,3,9),true,(108263/1000000)⟩⟩, .regular ⟨.polynomial 47,[146, 125, 1, 17, 13],⟨areaIndex (1,3,8),true,(37229/250000)⟩⟩,
   .regular ⟨.polynomial 7,[32, 4, 156, 141, 113],⟨areaIndex (1,4,5),true,(30999/250000)⟩⟩, .regular ⟨.polynomial 8,[33, 123, 10, 37, 109],⟨areaIndex (0,4,8),true,(118427/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(118427/500000)⟩, ⟨areaIndex (1,4,5),true,(30999/250000)⟩, ⟨areaIndex (1,3,8),true,(37229/250000)⟩,
   ⟨areaIndex (1,3,9),true,(108263/1000000)⟩, ⟨areaIndex (1,3,7),true,(15679/100000)⟩, ⟨areaIndex (1,2,3),true,(53447/500000)⟩,
   ⟨areaIndex (4,5,9),true,(288711/1000000)⟩, ⟨areaIndex (2,4,5),true,(158263/500000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,3,4),true,(430497/1000000)⟩, ⟨areaIndex (0,1,8),true,(76989/250000)⟩, ⟨areaIndex (0,4,9),true,(697103/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[1, 124, 38, 6, 110],⟨areaIndex (4,5,8),true,(104337/1000000)⟩⟩, .regular ⟨.polynomial 41,[146, 161, 142, 10, 39, 162, 121],⟨areaIndex (4,7,8),true,(24657/250000)⟩⟩,
   .regular ⟨.polynomial 17,[40, 156, 126, 16, 145, 157, 39],⟨areaIndex (0,4,7),true,(12333/62500)⟩⟩, .regular ⟨.polynomial 48,[134, 139, 131, 10, 133, 140, 35],⟨areaIndex (5,7,8),true,(93073/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[136, 145, 147, 132, 7, 2, 117],⟨areaIndex (7,8,9),true,(4689/50000)⟩⟩, .regular ⟨.polynomial 44,[160, 159, 0],⟨areaIndex (0,8,9),true,(13989/50000)⟩⟩,
   .regular ⟨.polynomial 45,[151, 147, 4],⟨areaIndex (1,4,8),true,(71157/250000)⟩⟩, .regular ⟨.polynomial 24,[0, 117, 131],⟨areaIndex (1,8,9),false,(516677/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[25, 149, 4],⟨areaIndex (1,5,8),true,(289337/1000000)⟩⟩, .regular ⟨.polynomial 49,[139, 137, 5],⟨areaIndex (3,5,7),true,(279073/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 134, 132],⟨areaIndex (4,5,9),true,(290337/1000000)⟩⟩, .support 28 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 32] ⟨areaIndex (0,1,9),true,(159333/1000000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(159333/1000000)⟩, ⟨areaIndex (4,5,9),true,(290337/1000000)⟩, ⟨areaIndex (3,5,7),true,(279073/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(289337/1000000)⟩, ⟨areaIndex (1,8,9),false,(516677/1000000)⟩, ⟨areaIndex (1,4,8),true,(71157/250000)⟩,
   ⟨areaIndex (0,8,9),true,(13989/50000)⟩, ⟨areaIndex (7,8,9),true,(4689/50000)⟩, ⟨areaIndex (5,7,8),true,(93073/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(12333/62500)⟩, ⟨areaIndex (4,7,8),true,(24657/250000)⟩, ⟨areaIndex (4,5,8),true,(104337/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 29 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [22, 40] ⟨areaIndex (0,1,4),true,(78731/500000)⟩, .regular ⟨.polynomial 30,[18],⟨areaIndex (1,2,5),true,(53447/500000)⟩⟩,
   .regular ⟨.polynomial 32,[21],⟨areaIndex (2,3,4),false,(341737/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[44, 156, 170, 29, 26, 158, 139],⟨areaIndex (4,7,9),true,(154339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[131, 0, 170, 13, 185, 24, 166],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[132, 141, 11, 17, 136, 135],⟨areaIndex (0,1,8),false,(519541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[133, 142, 12, 18, 5, 128],⟨areaIndex (1,4,8),false,(249443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[134, 143, 13, 19, 185, 130, 128],⟨areaIndex (1,5,8),false,(727941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[135, 144, 14, 20, 8, 163],⟨areaIndex (1,8,9),true,(118723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[42, 16, 175, 176, 179, 20, 10],⟨areaIndex (4,5,7),true,(132307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[134, 152, 13, 24, 8, 98],⟨areaIndex (2,5,8),false,(135073/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 21, 164, 168, 172, 25],⟨areaIndex (1,3,7),true,(39283/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(39283/250000)⟩, ⟨areaIndex (2,5,8),false,(135073/200000)⟩, ⟨areaIndex (4,5,7),true,(132307/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(118723/500000)⟩, ⟨areaIndex (1,5,8),false,(727941/1000000)⟩, ⟨areaIndex (1,4,8),false,(249443/500000)⟩,
   ⟨areaIndex (0,1,8),false,(519541/1000000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (4,7,9),true,(154339/500000)⟩,
   ⟨areaIndex (2,3,4),false,(341737/500000)⟩, ⟨areaIndex (1,2,5),true,(53447/500000)⟩, ⟨areaIndex (0,1,4),true,(78731/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[134, 148, 3, 17, 11, 35],⟨areaIndex (0,4,8),true,(238239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[135, 149, 4, 18, 13, 140],⟨areaIndex (0,8,9),false,(491923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[136, 150, 5, 19, 175, 158],⟨areaIndex (3,4,8),true,(12721/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[137, 151, 6, 20, 28, 16],⟨areaIndex (4,5,8),true,(105299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[8, 24, 169, 45, 33, 168, 40],⟨areaIndex (2,3,7),true,(46267/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[105, 19, 164, 0, 15, 177],⟨areaIndex (1,5,7),true,(104049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[106, 20, 165, 1, 15, 105],⟨areaIndex (3,4,7),false,(536373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[107, 21, 166, 2, 107],⟨areaIndex (3,5,7),false,(157233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 28, 166, 167, 201, 198, 42],⟨areaIndex (0,1,7),true,(613/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 31, 161, 6, 182, 9],⟨areaIndex (1,3,8),true,(150143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 30, 162, 164, 174, 5],⟨areaIndex (2,3,8),true,(129987/1000000)⟩⟩, .regular ⟨.polynomial 0,[190, 33],⟨areaIndex (0,4,9),true,(349239/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(349239/500000)⟩, ⟨areaIndex (2,3,8),true,(129987/1000000)⟩, ⟨areaIndex (1,3,8),true,(150143/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(613/5000)⟩, ⟨areaIndex (3,5,7),false,(157233/250000)⟩, ⟨areaIndex (3,4,7),false,(536373/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(104049/1000000)⟩, ⟨areaIndex (2,3,7),true,(46267/250000)⟩, ⟨areaIndex (4,5,8),true,(105299/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(12721/125000)⟩, ⟨areaIndex (0,8,9),false,(491923/1000000)⟩, ⟨areaIndex (0,4,8),true,(238239/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[3, 191, 177],⟨areaIndex (0,1,8),true,(1543/5000)⟩⟩, .regular ⟨.polynomial 34,[197, 12, 10],⟨areaIndex (0,3,4),true,(433007/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[21, 183, 175],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩, .regular ⟨.polynomial 37,[176, 174, 17],⟨areaIndex (2,4,5),true,(318307/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 164, 162],⟨areaIndex (4,5,9),true,(291299/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 44, 191, 190, 151],⟨areaIndex (1,2,3),true,(54301/500000)⟩⟩,
   .regular ⟨.polynomial 39,[191, 183, 8, 187, 23],⟨areaIndex (1,3,7),true,(157361/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 175, 192, 182, 28],⟨areaIndex (1,3,9),true,(109209/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[193, 172, 1, 17, 13],⟨areaIndex (1,3,8),true,(150187/1000000)⟩⟩, .regular ⟨.polynomial 7,[32, 4, 203, 188, 160],⟨areaIndex (1,4,5),true,(62723/500000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 170, 10, 39, 156],⟨areaIndex (0,4,8),true,(238677/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 171, 40, 6, 157],⟨areaIndex (4,5,8),true,(26439/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(26439/250000)⟩, ⟨areaIndex (0,4,8),true,(238677/1000000)⟩, ⟨areaIndex (1,4,5),true,(62723/500000)⟩,
   ⟨areaIndex (1,3,8),true,(150187/1000000)⟩, ⟨areaIndex (1,3,9),true,(109209/1000000)⟩, ⟨areaIndex (1,3,7),true,(157361/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(54301/500000)⟩, ⟨areaIndex (4,5,9),true,(291299/1000000)⟩, ⟨areaIndex (2,4,5),true,(318307/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,3,4),true,(433007/1000000)⟩, ⟨areaIndex (0,1,8),true,(1543/5000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[193, 208, 189, 10, 41, 209, 168],⟨areaIndex (4,7,8),true,(99103/1000000)⟩⟩, .regular ⟨.polynomial 17,[42, 203, 173, 16, 192, 204, 41],⟨areaIndex (0,4,7),true,(198217/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[40, 186, 178, 10, 180, 187, 35],⟨areaIndex (5,7,8),true,(93939/1000000)⟩⟩, .regular ⟨.polynomial 43,[183, 192, 194, 179, 7, 2, 164],⟨areaIndex (7,8,9),true,(93943/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[207, 206, 0],⟨areaIndex (0,8,9),true,(279943/1000000)⟩⟩, .regular ⟨.polynomial 45,[198, 194, 4],⟨areaIndex (1,4,8),true,(285103/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 164, 178],⟨areaIndex (1,8,9),false,(258101/500000)⟩⟩, .regular ⟨.polynomial 25,[25, 196, 4],⟨areaIndex (1,5,8),true,(72747/250000)⟩⟩,
   .regular ⟨.polynomial 49,[186, 184, 5],⟨areaIndex (3,5,7),true,(279939/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 181, 179],⟨areaIndex (4,5,9),true,(72939/250000)⟩⟩,
   .support 28 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 32] ⟨areaIndex (0,1,9),true,(32041/200000)⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [22, 40] ⟨areaIndex (0,1,4),true,(31621/200000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(31621/200000)⟩, ⟨areaIndex (0,1,9),true,(32041/200000)⟩, ⟨areaIndex (4,5,9),true,(72939/250000)⟩,
   ⟨areaIndex (3,5,7),true,(279939/1000000)⟩, ⟨areaIndex (1,5,8),true,(72747/250000)⟩, ⟨areaIndex (1,8,9),false,(258101/500000)⟩,
   ⟨areaIndex (1,4,8),true,(285103/1000000)⟩, ⟨areaIndex (0,8,9),true,(279943/1000000)⟩, ⟨areaIndex (7,8,9),true,(93943/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93939/1000000)⟩, ⟨areaIndex (0,4,7),true,(198217/1000000)⟩, ⟨areaIndex (4,7,8),true,(99103/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[18],⟨areaIndex (1,2,5),true,(54301/500000)⟩⟩, .regular ⟨.polynomial 32,[21],⟨areaIndex (2,3,4),false,(681693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[44, 203, 217, 29, 26, 205, 186],⟨areaIndex (4,7,9),true,(77241/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[178, 0, 217, 13, 232, 24, 213],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[179, 188, 11, 17, 183, 182],⟨areaIndex (0,1,8),false,(259759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[180, 189, 12, 18, 5, 175],⟨areaIndex (1,4,8),false,(498653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[181, 190, 13, 19, 232, 177, 175],⟨areaIndex (1,5,8),false,(11373/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[182, 191, 14, 20, 8, 210],⟨areaIndex (1,8,9),true,(118833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[42, 16, 222, 223, 226, 20, 10],⟨areaIndex (4,5,7),true,(132987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[181, 199, 13, 24, 8, 145],⟨areaIndex (2,5,8),false,(16851/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 21, 211, 215, 219, 25],⟨areaIndex (1,3,7),true,(78721/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[181, 195, 3, 17, 11, 35],⟨areaIndex (0,4,8),true,(47823/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(47823/200000)⟩, ⟨areaIndex (1,3,7),true,(78721/500000)⟩, ⟨areaIndex (2,5,8),false,(16851/25000)⟩,
   ⟨areaIndex (4,5,7),true,(132987/1000000)⟩, ⟨areaIndex (1,8,9),true,(118833/500000)⟩, ⟨areaIndex (1,5,8),false,(11373/15625)⟩,
   ⟨areaIndex (1,4,8),false,(498653/1000000)⟩, ⟨areaIndex (0,1,8),false,(259759/500000)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(77241/250000)⟩, ⟨areaIndex (2,3,4),false,(681693/1000000)⟩, ⟨areaIndex (1,2,5),true,(54301/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[182, 196, 4, 18, 13, 187],⟨areaIndex (0,8,9),false,(98273/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[183, 197, 5, 19, 222, 205],⟨areaIndex (3,4,8),true,(50909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[184, 198, 6, 20, 28, 16],⟨areaIndex (4,5,8),true,(13257/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[8, 24, 216, 45, 33, 215, 40],⟨areaIndex (2,3,7),true,(37291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[152, 19, 211, 0, 15, 224],⟨areaIndex (1,5,7),true,(104679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[153, 20, 212, 1, 15, 152],⟨areaIndex (3,4,7),false,(534563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[154, 21, 213, 2, 154],⟨areaIndex (3,5,7),false,(125509/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 28, 213, 214, 248, 245, 42],⟨areaIndex (0,1,7),true,(122747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 31, 208, 6, 229, 9],⟨areaIndex (1,3,8),true,(6029/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 30, 209, 211, 221, 5],⟨areaIndex (2,3,8),true,(1631/12500)⟩⟩,
   .regular ⟨.polynomial 0,[237, 33],⟨areaIndex (0,4,9),true,(698953/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 238, 224],⟨areaIndex (0,1,8),true,(308747/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(308747/1000000)⟩, ⟨areaIndex (0,4,9),true,(698953/1000000)⟩, ⟨areaIndex (2,3,8),true,(1631/12500)⟩,
   ⟨areaIndex (1,3,8),true,(6029/40000)⟩, ⟨areaIndex (0,1,7),true,(122747/1000000)⟩, ⟨areaIndex (3,5,7),false,(125509/200000)⟩,
   ⟨areaIndex (3,4,7),false,(534563/1000000)⟩, ⟨areaIndex (1,5,7),true,(104679/1000000)⟩, ⟨areaIndex (2,3,7),true,(37291/200000)⟩,
   ⟨areaIndex (4,5,8),true,(13257/125000)⟩, ⟨areaIndex (3,4,8),true,(50909/500000)⟩, ⟨areaIndex (0,8,9),false,(98273/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[244, 12, 10],⟨areaIndex (0,3,4),true,(433933/1000000)⟩⟩, .regular ⟨.polynomial 35,[21, 230, 222],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[223, 221, 17],⟨areaIndex (2,4,5),true,(318987/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 211, 209],⟨areaIndex (4,5,9),true,(36507/125000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 44, 238, 237, 198],⟨areaIndex (1,2,3),true,(108923/1000000)⟩⟩, .regular ⟨.polynomial 39,[238, 230, 8, 234, 23],⟨areaIndex (1,3,7),true,(157543/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 222, 239, 229, 28],⟨areaIndex (1,3,9),true,(54769/500000)⟩⟩, .regular ⟨.polynomial 47,[240, 219, 1, 17, 13],⟨areaIndex (1,3,8),true,(30149/200000)⟩⟩,
   .regular ⟨.polynomial 7,[32, 4, 250, 235, 207],⟨areaIndex (1,4,5),true,(25159/200000)⟩⟩, .regular ⟨.polynomial 8,[33, 217, 10, 39, 203],⟨areaIndex (0,4,8),true,(119633/500000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 218, 40, 6, 204],⟨areaIndex (4,5,8),true,(26547/250000)⟩⟩, .regular ⟨.polynomial 41,[240, 255, 236, 10, 41, 256, 215],⟨areaIndex (4,7,8),true,(49637/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49637/500000)⟩, ⟨areaIndex (4,5,8),true,(26547/250000)⟩, ⟨areaIndex (0,4,8),true,(119633/500000)⟩,
   ⟨areaIndex (1,4,5),true,(25159/200000)⟩, ⟨areaIndex (1,3,8),true,(30149/200000)⟩, ⟨areaIndex (1,3,9),true,(54769/500000)⟩,
   ⟨areaIndex (1,3,7),true,(157543/1000000)⟩, ⟨areaIndex (1,2,3),true,(108923/1000000)⟩, ⟨areaIndex (4,5,9),true,(36507/125000)⟩,
   ⟨areaIndex (2,4,5),true,(318987/1000000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,3,4),true,(433933/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 17,[42, 250, 220, 16, 239, 251, 41],⟨areaIndex (0,4,7),true,(198511/1000000)⟩⟩, .regular ⟨.polynomial 48,[40, 233, 225, 10, 227, 234, 35],⟨areaIndex (5,7,8),true,(23599/250000)⟩⟩,
   .regular ⟨.polynomial 43,[230, 239, 241, 226, 7, 2, 211],⟨areaIndex (7,8,9),true,(47/500)⟩⟩, .regular ⟨.polynomial 44,[254, 253, 0],⟨areaIndex (0,8,9),true,(7/25)⟩⟩,
   .regular ⟨.polynomial 45,[245, 241, 4],⟨areaIndex (1,4,8),true,(142637/500000)⟩⟩, .regular ⟨.polynomial 25,[24, 242, 3],⟨areaIndex (1,5,8),true,(11683/40000)⟩⟩,
   .regular ⟨.polynomial 49,[232, 230, 4],⟨areaIndex (3,5,7),true,(70099/250000)⟩⟩, .regular ⟨.polynomial 27,[8, 227, 225],⟨areaIndex (4,5,9),true,(73047/250000)⟩⟩,
   .support 28 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [20, 31] ⟨areaIndex (0,1,9),true,(3209/20000)⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 39] ⟨areaIndex (0,1,4),true,(633/4000)⟩,
   .regular ⟨.polynomial 30,[17],⟨areaIndex (1,2,5),true,(108923/1000000)⟩⟩, .regular ⟨.polynomial 32,[20],⟨areaIndex (2,3,4),false,(681013/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(681013/1000000)⟩, ⟨areaIndex (1,2,5),true,(108923/1000000)⟩, ⟨areaIndex (0,1,4),true,(633/4000)⟩,
   ⟨areaIndex (0,1,9),true,(3209/20000)⟩, ⟨areaIndex (4,5,9),true,(73047/250000)⟩, ⟨areaIndex (3,5,7),true,(70099/250000)⟩,
   ⟨areaIndex (1,5,8),true,(11683/40000)⟩, ⟨areaIndex (1,4,8),true,(142637/500000)⟩, ⟨areaIndex (0,8,9),true,(7/25)⟩,
   ⟨areaIndex (7,8,9),true,(47/500)⟩, ⟨areaIndex (5,7,8),true,(23599/250000)⟩, ⟨areaIndex (0,4,7),true,(198511/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[43, 249, 263, 28, 25, 251, 232],⟨areaIndex (4,7,9),true,(309059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[224, 0, 263, 12, 278, 23, 259],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[225, 234, 10, 16, 4, 220],⟨areaIndex (1,4,8),false,(24929/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[226, 235, 11, 17, 277, 222, 220],⟨areaIndex (1,5,8),false,(90981/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[227, 236, 12, 18, 7, 255],⟨areaIndex (1,8,9),true,(237737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[40, 14, 267, 268, 271, 18, 9],⟨areaIndex (4,5,7),true,(33299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[226, 244, 12, 22, 7, 190],⟨areaIndex (2,5,8),false,(673499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 19, 256, 260, 264, 23],⟨areaIndex (1,3,7),true,(15757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[226, 240, 3, 15, 10, 33],⟨areaIndex (0,4,8),true,(47883/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[227, 241, 4, 16, 12, 232],⟨areaIndex (0,8,9),false,(491171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[228, 242, 5, 17, 267, 250],⟨areaIndex (3,4,8),true,(25459/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[229, 243, 6, 18, 26, 15],⟨areaIndex (4,5,8),true,(53143/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(53143/500000)⟩, ⟨areaIndex (3,4,8),true,(25459/250000)⟩, ⟨areaIndex (0,8,9),false,(491171/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(47883/200000)⟩, ⟨areaIndex (1,3,7),true,(15757/100000)⟩, ⟨areaIndex (2,5,8),false,(673499/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(33299/250000)⟩, ⟨areaIndex (1,8,9),true,(237737/1000000)⟩, ⟨areaIndex (1,5,8),false,(90981/125000)⟩,
   ⟨areaIndex (1,4,8),false,(24929/50000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (4,7,9),true,(309059/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[8, 22, 261, 43, 31, 260, 38],⟨areaIndex (2,3,7),true,(9339/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[197, 18, 256, 0, 14, 269],⟨areaIndex (1,5,7),true,(104833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[198, 19, 257, 1, 14, 197],⟨areaIndex (3,4,7),false,(266979/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[199, 20, 258, 2, 199],⟨areaIndex (3,5,7),false,(31361/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 26, 258, 259, 293, 290, 40],⟨areaIndex (0,1,7),true,(122791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 29, 253, 6, 274, 9],⟨areaIndex (1,3,8),true,(75463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 28, 254, 256, 266, 5],⟨areaIndex (2,3,8),true,(32649/250000)⟩⟩, .regular ⟨.polynomial 0,[282, 31],⟨areaIndex (0,4,9),true,(174781/250000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 283, 269],⟨areaIndex (0,1,8),true,(308791/1000000)⟩⟩, .regular ⟨.polynomial 34,[289, 12, 10],⟨areaIndex (0,3,4),true,(434251/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 275, 267],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 37,[268, 266, 17],⟨areaIndex (2,4,5),true,(79799/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(79799/250000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,3,4),true,(434251/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(308791/1000000)⟩, ⟨areaIndex (0,4,9),true,(174781/250000)⟩, ⟨areaIndex (2,3,8),true,(32649/250000)⟩,
   ⟨areaIndex (1,3,8),true,(75463/500000)⟩, ⟨areaIndex (0,1,7),true,(122791/1000000)⟩, ⟨areaIndex (3,5,7),false,(31361/50000)⟩,
   ⟨areaIndex (3,4,7),false,(266979/500000)⟩, ⟨areaIndex (1,5,7),true,(104833/1000000)⟩, ⟨areaIndex (2,3,7),true,(9339/50000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[12, 256, 254],⟨areaIndex (4,5,9),true,(146143/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 42, 283, 282, 243],⟨areaIndex (1,2,3),true,(54517/500000)⟩⟩,
   .regular ⟨.polynomial 39,[283, 275, 8, 279, 23],⟨areaIndex (1,3,7),true,(157603/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 267, 284, 274, 27],⟨areaIndex (1,3,9),true,(109663/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[285, 264, 1, 17, 13],⟨areaIndex (1,3,8),true,(37733/250000)⟩⟩, .regular ⟨.polynomial 7,[31, 4, 295, 280, 252],⟨areaIndex (1,4,5),true,(25177/200000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 262, 10, 37, 248],⟨areaIndex (0,4,8),true,(239469/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 263, 38, 6, 249],⟨areaIndex (4,5,8),true,(106327/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[285, 300, 281, 10, 39, 301, 260],⟨areaIndex (4,7,8),true,(49667/500000)⟩⟩, .regular ⟨.polynomial 48,[38, 277, 269, 9, 271, 278, 33],⟨areaIndex (5,7,8),true,(94581/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[274, 283, 285, 270, 6, 1, 255],⟨areaIndex (7,8,9),true,(94021/1000000)⟩⟩, .regular ⟨.polynomial 44,[298, 297, 0],⟨areaIndex (0,8,9),true,(280021/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(280021/1000000)⟩, ⟨areaIndex (7,8,9),true,(94021/1000000)⟩, ⟨areaIndex (5,7,8),true,(94581/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(49667/500000)⟩, ⟨areaIndex (4,5,8),true,(106327/1000000)⟩, ⟨areaIndex (0,4,8),true,(239469/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(25177/200000)⟩, ⟨areaIndex (1,3,8),true,(37733/250000)⟩, ⟨areaIndex (1,3,9),true,(109663/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(157603/1000000)⟩, ⟨areaIndex (1,2,3),true,(54517/500000)⟩, ⟨areaIndex (4,5,9),true,(146143/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[289, 285, 3],⟨areaIndex (1,4,8),true,(142667/500000)⟩⟩, .regular ⟨.polynomial 25,[23, 286, 3],⟨areaIndex (1,5,8),true,(146207/500000)⟩⟩,
   .regular ⟨.polynomial 49,[276, 274, 4],⟨areaIndex (3,5,7),true,(280581/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 271, 269],⟨areaIndex (4,5,9),true,(292327/1000000)⟩⟩,
   .support 28 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [19, 30] ⟨areaIndex (0,1,9),true,(160531/1000000)⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [20, 38] ⟨areaIndex (0,1,4),true,(31659/200000)⟩,
   .regular ⟨.polynomial 30,[16],⟨areaIndex (1,2,5),true,(54517/500000)⟩⟩, .regular ⟨.polynomial 32,[19],⟨areaIndex (2,3,4),false,(170201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[267, 276, 8, 13, 2, 262],⟨areaIndex (1,4,8),false,(498553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[268, 277, 9, 14, 319, 264, 262],⟨areaIndex (1,5,8),false,(4549/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[269, 278, 10, 15, 5, 297],⟨areaIndex (1,8,9),true,(118881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[37, 12, 309, 310, 313, 15, 7],⟨areaIndex (4,5,7),true,(8329/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(8329/62500)⟩, ⟨areaIndex (1,8,9),true,(118881/500000)⟩, ⟨areaIndex (1,5,8),false,(4549/6250)⟩,
   ⟨areaIndex (1,4,8),false,(498553/1000000)⟩, ⟨areaIndex (2,3,4),false,(170201/250000)⟩, ⟨areaIndex (1,2,5),true,(54517/500000)⟩,
   ⟨areaIndex (0,1,4),true,(31659/200000)⟩, ⟨areaIndex (0,1,9),true,(160531/1000000)⟩, ⟨areaIndex (4,5,9),true,(292327/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(280581/1000000)⟩, ⟨areaIndex (1,5,8),true,(146207/500000)⟩, ⟨areaIndex (1,4,8),true,(142667/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[268, 286, 10, 19, 5, 232],⟨areaIndex (2,5,8),false,(673317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 16, 298, 302, 306, 20],⟨areaIndex (1,3,7),true,(157613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[268, 282, 3, 13, 8, 30],⟨areaIndex (0,4,8),true,(239521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[269, 283, 4, 14, 10, 274],⟨areaIndex (0,8,9),false,(491103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[270, 284, 5, 15, 309, 292],⟨areaIndex (3,4,8),true,(50921/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 19, 302, 39, 27, 301, 34],⟨areaIndex (2,3,7),true,(186883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[238, 15, 297, 0, 11, 310],⟨areaIndex (1,5,7),true,(104889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[239, 16, 298, 1, 11, 238],⟨areaIndex (3,4,7),false,(533771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 22, 298, 299, 333, 330, 35],⟨areaIndex (0,1,7),true,(24561/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 24, 293, 4, 314, 7],⟨areaIndex (1,3,8),true,(150989/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[321, 25],⟨areaIndex (0,4,9),true,(43699/62500)⟩⟩, .regular ⟨.polynomial 33,[2, 322, 308],⟨areaIndex (0,1,8),true,(61761/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(61761/200000)⟩, ⟨areaIndex (0,4,9),true,(43699/62500)⟩, ⟨areaIndex (1,3,8),true,(150989/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(24561/200000)⟩, ⟨areaIndex (3,4,7),false,(533771/1000000)⟩, ⟨areaIndex (1,5,7),true,(104889/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(186883/1000000)⟩, ⟨areaIndex (3,4,8),true,(50921/500000)⟩, ⟨areaIndex (0,8,9),false,(491103/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(239521/1000000)⟩, ⟨areaIndex (1,3,7),true,(157613/1000000)⟩, ⟨areaIndex (2,5,8),false,(673317/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[328, 9, 7],⟨areaIndex (0,3,4),true,(434363/1000000)⟩⟩, .regular ⟨.polynomial 37,[306, 304, 13],⟨areaIndex (2,4,5),true,(9977/31250)⟩⟩,
   .regular ⟨.polynomial 5,[39, 34, 320, 319, 280],⟨areaIndex (1,2,3),true,(27269/250000)⟩⟩, .regular ⟨.polynomial 39,[320, 312, 5, 316, 18],⟨areaIndex (1,3,7),true,(19703/125000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 304, 321, 311, 20],⟨areaIndex (1,3,9),true,(54851/500000)⟩⟩, .regular ⟨.polynomial 47,[322, 301, 1, 12, 9],⟨areaIndex (1,3,8),true,(150991/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[24, 298, 7, 29, 284],⟨areaIndex (0,4,8),true,(11977/50000)⟩⟩, .regular ⟨.polynomial 41,[320, 335, 316, 6, 30, 336, 295],⟨areaIndex (4,7,8),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 48,[29, 312, 304, 6, 306, 313, 24],⟨areaIndex (5,7,8),true,(23661/250000)⟩⟩, .regular ⟨.polynomial 43,[309, 318, 320, 305, 4, 1, 290],⟨areaIndex (7,8,9),true,(23507/250000)⟩⟩,
   .regular ⟨.polynomial 44,[333, 332, 0],⟨areaIndex (0,8,9),true,(70007/250000)⟩⟩, .regular ⟨.polynomial 45,[324, 320, 3],⟨areaIndex (1,4,8),true,(57071/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(57071/200000)⟩, ⟨areaIndex (0,8,9),true,(70007/250000)⟩, ⟨areaIndex (7,8,9),true,(23507/250000)⟩,
   ⟨areaIndex (5,7,8),true,(23661/250000)⟩, ⟨areaIndex (4,7,8),true,(19871/200000)⟩, ⟨areaIndex (0,4,8),true,(11977/50000)⟩,
   ⟨areaIndex (1,3,8),true,(150991/1000000)⟩, ⟨areaIndex (1,3,9),true,(54851/500000)⟩, ⟨areaIndex (1,3,7),true,(19703/125000)⟩,
   ⟨areaIndex (1,2,3),true,(27269/250000)⟩, ⟨areaIndex (2,4,5),true,(9977/31250)⟩, ⟨areaIndex (0,3,4),true,(434363/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 25,[17, 321, 3],⟨areaIndex (1,5,8),true,(292533/1000000)⟩⟩, .support 28 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [13, 21] ⟨areaIndex (0,1,9),true,(160559/1000000)⟩,
   .support 29 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [14, 29] ⟨areaIndex (0,1,4),true,(15831/100000)⟩, .regular ⟨.polynomial 30,[12],⟨areaIndex (1,2,5),true,(27269/250000)⟩⟩,
   .regular ⟨.polynomial 32,[14],⟨areaIndex (2,3,4),false,(21273/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[300, 309, 6, 10, 2, 295],⟨areaIndex (1,4,8),false,(99709/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[301, 310, 7, 11, 4, 329],⟨areaIndex (1,8,9),true,(237771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[299, 317, 6, 13, 3, 263],⟨areaIndex (2,5,8),false,(673259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[298, 312, 1, 8, 5, 21],⟨areaIndex (0,4,8),true,(119779/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[299, 313, 2, 9, 7, 304],⟨areaIndex (0,8,9),false,(12277/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[300, 314, 3, 10, 339, 322],⟨areaIndex (3,4,8),true,(25461/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 14, 325, 326, 360, 357, 23],⟨areaIndex (0,1,7),true,(12281/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(12281/100000)⟩, ⟨areaIndex (3,4,8),true,(25461/250000)⟩, ⟨areaIndex (0,8,9),false,(12277/25000)⟩,
   ⟨areaIndex (0,4,8),true,(119779/500000)⟩, ⟨areaIndex (2,5,8),false,(673259/1000000)⟩, ⟨areaIndex (1,8,9),true,(237771/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(99709/200000)⟩, ⟨areaIndex (2,3,4),false,(21273/31250)⟩, ⟨areaIndex (1,2,5),true,(27269/250000)⟩,
   ⟨areaIndex (0,1,4),true,(15831/100000)⟩, ⟨areaIndex (0,1,9),true,(160559/1000000)⟩, ⟨areaIndex (1,5,8),true,(292533/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 0,[347, 16],⟨areaIndex (0,4,9),true,(139841/200000)⟩⟩, .regular ⟨.polynomial 33,[1, 348, 334],⟨areaIndex (0,1,8),true,(30881/100000)⟩⟩,
   .regular ⟨.polynomial 34,[354, 5, 3],⟨areaIndex (0,3,4),true,(217201/500000)⟩⟩, .regular ⟨.polynomial 5,[64, 22, 345, 344, 305],⟨areaIndex (1,2,3),true,(109089/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 328, 345, 335, 11],⟨areaIndex (1,3,9),true,(21943/200000)⟩⟩, .regular ⟨.polynomial 8,[14, 321, 4, 17, 307],⟨areaIndex (0,4,8),true,(47913/200000)⟩⟩,
   .regular ⟨.polynomial 41,[343, 358, 339, 3, 18, 359, 318],⟨areaIndex (4,7,8),true,(49681/500000)⟩⟩, .regular ⟨.polynomial 43,[331, 340, 342, 327, 2, 0, 312],⟨areaIndex (7,8,9),true,(94031/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[355, 354, 0],⟨areaIndex (0,8,9),true,(280031/1000000)⟩⟩, .regular ⟨.polynomial 45,[346, 342, 2],⟨areaIndex (1,4,8),true,(142681/500000)⟩⟩,
   .support 28 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [8, 12] ⟨areaIndex (0,1,9),true,(160569/1000000)⟩, .support 29 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [9, 17] ⟨areaIndex (0,1,4),true,(31663/200000)⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(31663/200000)⟩, ⟨areaIndex (0,1,9),true,(160569/1000000)⟩, ⟨areaIndex (1,4,8),true,(142681/500000)⟩,
   ⟨areaIndex (0,8,9),true,(280031/1000000)⟩, ⟨areaIndex (7,8,9),true,(94031/1000000)⟩, ⟨areaIndex (4,7,8),true,(49681/500000)⟩,
   ⟨areaIndex (0,4,8),true,(47913/200000)⟩, ⟨areaIndex (1,3,9),true,(21943/200000)⟩, ⟨areaIndex (1,2,3),true,(109089/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(217201/500000)⟩, ⟨areaIndex (0,1,8),true,(30881/100000)⟩, ⟨areaIndex (0,4,9),true,(139841/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[319, 328, 3, 6, 1, 347],⟨areaIndex (1,8,9),true,(118887/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[315, 329, 0, 3, 1, 12],⟨areaIndex (0,4,8),true,(239571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[316, 330, 1, 4, 355, 338],⟨areaIndex (3,4,8),true,(20369/200000)⟩⟩, .regular ⟨.polynomial 34,[367, 1, 0],⟨areaIndex (0,3,4),true,(27151/62500)⟩⟩,
   .regular ⟨.polynomial 41,[353, 368, 349, 0, 6, 369, 328],⟨areaIndex (4,7,8),true,(19873/200000)⟩⟩, .regular ⟨.polynomial 0,[364, 0],⟨areaIndex (0,4,9),true,(139843/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(139843/200000)⟩, ⟨areaIndex (4,7,8),true,(19873/200000)⟩, ⟨areaIndex (0,3,4),true,(27151/62500)⟩,
   ⟨areaIndex (3,4,8),true,(20369/200000)⟩, ⟨areaIndex (0,4,8),true,(239571/1000000)⟩, ⟨areaIndex (1,8,9),true,(118887/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(139843/200000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmppmStage1
