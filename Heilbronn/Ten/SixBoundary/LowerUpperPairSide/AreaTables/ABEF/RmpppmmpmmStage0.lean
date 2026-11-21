module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpppmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30001/250000),(812191/1000000)), ((21139/200000),(247591/500000)), ((251989/500000),(440333/500000)), ((83193/200000),(899631/1000000)), ((251989/500000),(440333/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105679/1000000),(556749/1000000)), ((53251/250000),(35777/50000)), ((401407/1000000),(393833/500000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((30001/250000),(460767/1000000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (1,4,8) false, Bracket.fact (5,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422338895013/500000000000)⟩, ⟨areaIndex (3,5,9),false,(80873401/100000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩,
   ⟨areaIndex (2,4,5),false,(440333/500000)⟩, ⟨areaIndex (1,4,9),false,(211627361717/250000000000)⟩, ⟨areaIndex (1,4,5),false,(440333/500000)⟩,
   ⟨areaIndex (1,3,4),false,(145726642381/200000000000)⟩, ⟨areaIndex (1,2,4),false,(774971/1000000)⟩, ⟨areaIndex (0,4,9),false,(219999/250000)⟩,
   ⟨areaIndex (0,3,9),false,(779627/1000000)⟩, ⟨areaIndex (0,2,4),false,(440333/500000)⟩, ⟨areaIndex (0,1,4),false,(202067158861/250000000000)⟩,
   ⟨areaIndex (0,1,2),false,(629424471461/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(59667/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422338895013/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (80873401/100000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440333/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (211627361717/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440333/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (145726642381/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (774971/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (219999/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779627/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440333/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (202067158861/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (629424471461/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59667/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,5,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 2 4 5 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 4 5 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 7 3 4 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 0 3 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 5 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 5 1 2 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 5 2 4 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 5 4 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 7 0 2 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 8 0 4 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 9 0 2 4 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 5 7 0 2 4 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 9 0 2 4 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 9 0 3 4 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 8 0 2 4 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,2,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,4,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,4,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,7,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (4,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (5,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,1,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,1,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,2,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,3,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,4,5) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (3,5,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨0,3,4,5,7⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 7 2 3 4 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 3 0 4 5 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 7 3 4 5 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 5 7 0 1 2 4

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,2,4,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,4,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (2,3,5,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def terms67 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms68 : SignedPoly := [((1),[(3,4,7),(2,4,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,3,4)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 2) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms69 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation70 : Relation := .fan (1,4,5) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (1,5,8) 7

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (4,7,9) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (5,8,9) 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 0 2 1 4 5 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 0 4 2 5 7 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 2 4 1 5 8 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,2,4,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (1,4,9) 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨4,2,3,7,9⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 2 4 1 3 5 8

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 4 9 0 2 3 5

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 5 7 0 1 4 9

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (1,3,4,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def terms87 : SignedPoly := [((1),[(1,2,3),(1,2,7)]), ((-1385329/1000000),[(1,2,3)]), ((1385329/1000000),[(2,3,7)])]

def clause87 : Clause := [(terms87.index facts).getD []]

theorem clause87_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause87).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms87 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 7) (e := 1) (by decide +kernel)
      have he0 := box_seed hbox hs (2,3,4) true true
          [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59667/500000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((69/200) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,4,7) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 7) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (69/200)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms87,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation88 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 4 8 1 2 3 9

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 4 8 2 3 5 9

def clause93 : Clause := [(relation93.index facts true).getD []]

def terms94 : SignedPoly := [((0),[]), ((1),[(1,2,3)]), ((-1),[(0,1,2)])]

def clause94 : Clause := [(terms94.index facts).getD []]

theorem clause94_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause94).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms94 ?_ (by decide +kernel)
  have hc := S.contact_orders.1
  norm_num [terms94,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation95 : Relation := .fan (0,2,3) 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .fan (0,3,9) 7

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .fan (0,4,9) 7

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 0 8 4 5 7 9

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 0 9 1 3 4 7

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 2 4 0 3 5 8

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 3 5 1 2 4 9

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .six 4 8 0 2 3 7

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .affine (0,4,7,9)

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (1,3,5,7)

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 4 8 2 3 5 7

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (2,4,5,7)

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .fan (0,8,9) 7

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .fan (2,4,5) 7

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .fan (2,4,7) 8

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause118 : Clause := [(relation118.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   clause67_holds S hs,
   clause68_holds S hs,
   clause69_holds S hs,
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   clause87_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   clause94_holds S hs,
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 36, 28],⟨areaIndex (1,2,8),false,(588971/1000000)⟩⟩, .regular ⟨.polynomial 1,[60, 48, 59, 54, 11],⟨areaIndex (0,1,9),true,(411/4000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 44, 52, 49, 11],⟨areaIndex (0,4,7),true,(116067/1000000)⟩⟩, .regular ⟨.polynomial 3,[62, 33, 57, 44, 13],⟨areaIndex (1,2,5),true,(411/4000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 31, 59, 44, 11],⟨areaIndex (0,2,9),true,(94443/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 32, 45, 35, 12],⟨areaIndex (2,5,9),true,(95613/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 32, 38, 35, 9],⟨areaIndex (2,3,7),true,(144381/1000000)⟩⟩, .regular ⟨.polynomial 7,[65, 35, 62, 43, 14],⟨areaIndex (0,4,8),true,(29191/250000)⟩⟩,
   .regular ⟨.polynomial 8,[56, 23, 5, 25, 16],⟨areaIndex (4,5,7),true,(6051/50000)⟩⟩, .regular ⟨.polynomial 9,[47, 37, 45, 39, 16],⟨areaIndex (4,5,8),true,(29191/250000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 32, 57, 41, 19],⟨areaIndex (2,4,9),true,(94051/1000000)⟩⟩, .regular ⟨.polynomial 11,[58, 24, 55, 26, 11],⟨areaIndex (0,7,9),true,(13391/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(13391/125000)⟩, ⟨areaIndex (2,4,9),true,(94051/1000000)⟩, ⟨areaIndex (4,5,8),true,(29191/250000)⟩,
   ⟨areaIndex (4,5,7),true,(6051/50000)⟩, ⟨areaIndex (0,4,8),true,(29191/250000)⟩, ⟨areaIndex (2,3,7),true,(144381/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(95613/1000000)⟩, ⟨areaIndex (0,2,9),true,(94443/1000000)⟩, ⟨areaIndex (1,2,5),true,(411/4000)⟩,
   ⟨areaIndex (0,4,7),true,(116067/1000000)⟩, ⟨areaIndex (0,1,9),true,(411/4000)⟩, ⟨areaIndex (1,2,8),false,(588971/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 7, 25, 67, 27, 66, 12],⟨areaIndex (0,2,7),true,(120659/1000000)⟩⟩, .regular ⟨.polynomial 13,[26, 65, 28, 64, 30, 63, 22],⟨areaIndex (4,5,7),true,(37337/250000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 2, 31, 64, 36, 60, 15],⟨areaIndex (0,4,7),true,(63729/500000)⟩⟩, .regular ⟨.polynomial 15,[66, 44, 61, 48, 65, 45, 25],⟨areaIndex (3,5,7),true,(14419/125000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 5, 29, 71, 60, 45, 19],⟨areaIndex (0,7,9),true,(56341/500000)⟩⟩, .regular ⟨.polynomial 17,[58, 38, 45, 56, 53, 49, 19],⟨areaIndex (1,2,8),true,(176901/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[47, 39, 34, 50, 46, 2, 20],⟨areaIndex (2,7,8),true,(16129/125000)⟩⟩, .regular ⟨.polynomial 19,[35, 39, 33, 3, 34, 40, 21],⟨areaIndex (7,8,9),true,(53611/500000)⟩⟩,
   .regular ⟨.polynomial 20,[50, 70, 68, 13, 74, 44, 30],⟨areaIndex (3,5,7),true,(117997/1000000)⟩⟩, .regular ⟨.polynomial 21,[69, 39, 65, 44, 68, 42, 21],⟨areaIndex (0,3,8),true,(96889/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[51, 71, 7, 53, 9, 44, 32],⟨areaIndex (3,7,9),true,(11459/100000)⟩⟩, .regular ⟨.polynomial 23,[78, 36, 12, 69, 18, 9, 31],⟨areaIndex (2,5,7),true,(99311/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(99311/1000000)⟩, ⟨areaIndex (3,7,9),true,(11459/100000)⟩, ⟨areaIndex (0,3,8),true,(96889/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(117997/1000000)⟩, ⟨areaIndex (7,8,9),true,(53611/500000)⟩, ⟨areaIndex (2,7,8),true,(16129/125000)⟩,
   ⟨areaIndex (1,2,8),true,(176901/1000000)⟩, ⟨areaIndex (0,7,9),true,(56341/500000)⟩, ⟨areaIndex (3,5,7),true,(14419/125000)⟩,
   ⟨areaIndex (0,4,7),true,(63729/500000)⟩, ⟨areaIndex (4,5,7),true,(37337/250000)⟩, ⟨areaIndex (0,2,7),true,(120659/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[79, 37, 53, 68, 9, 18, 24],⟨areaIndex (0,2,7),true,(24311/200000)⟩⟩, .regular ⟨.polynomial 25,[77, 38, 49, 69, 75, 42, 26],⟨areaIndex (0,4,7),true,(143973/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[56, 69, 74, 7, 80, 42, 36],⟨areaIndex (5,7,8),true,(48367/500000)⟩⟩, .regular ⟨.polynomial 27,[77, 10, 4],⟨areaIndex (0,3,9),true,(20017/62500)⟩⟩,
   .regular ⟨.polynomial 28,[71, 11, 8],⟨areaIndex (0,8,9),true,(39113/125000)⟩⟩, .regular ⟨.polynomial 29,[11, 65, 57],⟨areaIndex (1,2,4),true,(362901/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[67, 65, 16],⟨areaIndex (1,4,5),true,(83837/250000)⟩⟩, .regular ⟨.polynomial 31,[59, 12, 47],⟨areaIndex (2,4,7),true,(39379/125000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 13, 5],⟨areaIndex (2,5,8),true,(325077/1000000)⟩⟩, .regular ⟨.polynomial 33,[56, 54, 23],⟨areaIndex (3,4,5),true,(75691/250000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 11, 47],⟨areaIndex (3,5,9),true,(325587/1000000)⟩⟩, .regular ⟨.polynomial 35,[51, 49, 15],⟨areaIndex (4,7,9),true,(146611/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(146611/500000)⟩, ⟨areaIndex (3,5,9),true,(325587/1000000)⟩, ⟨areaIndex (3,4,5),true,(75691/250000)⟩,
   ⟨areaIndex (2,5,8),true,(325077/1000000)⟩, ⟨areaIndex (2,4,7),true,(39379/125000)⟩, ⟨areaIndex (1,4,5),true,(83837/250000)⟩,
   ⟨areaIndex (1,2,4),true,(362901/1000000)⟩, ⟨areaIndex (0,8,9),true,(39113/125000)⟩, ⟨areaIndex (0,3,9),true,(20017/62500)⟩,
   ⟨areaIndex (5,7,8),true,(48367/500000)⟩, ⟨areaIndex (0,4,7),true,(143973/1000000)⟩, ⟨areaIndex (0,2,7),true,(24311/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[9, 49, 16],⟨areaIndex (5,8,9),true,(74239/250000)⟩⟩, .support 37 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [61, 39] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩,
   .support 38 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [8, 44] ⟨areaIndex (1,2,3),true,(13053/125000)⟩, .regular ⟨.polynomial 39,[0],⟨areaIndex (1,2,5),true,(13053/125000)⟩⟩,
   .regular ⟨.polynomial 40,[6],⟨areaIndex (2,3,5),false,(174309/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[51, 9, 15, 16, 13, 72, 63],⟨areaIndex (3,7,9),true,(174299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[51, 0, 25, 92, 90, 8, 59],⟨areaIndex (4,5,7),true,(195009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[52, 1, 26, 93, 88, 64, 6],⟨areaIndex (5,7,8),true,(117329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[52, 58, 15, 36, 103, 14, 84],⟨areaIndex (1,2,8),true,(188969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[52, 73, 81, 0, 14, 75],⟨areaIndex (4,5,8),true,(61763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[51, 3, 81, 83, 86, 35, 40],⟨areaIndex (2,7,9),true,(46693/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[50, 4, 23, 15, 50],⟨areaIndex (2,4,7),false,(293173/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(293173/500000)⟩, ⟨areaIndex (2,7,9),true,(46693/500000)⟩, ⟨areaIndex (4,5,8),true,(61763/500000)⟩,
   ⟨areaIndex (1,2,8),true,(188969/1000000)⟩, ⟨areaIndex (5,7,8),true,(117329/1000000)⟩, ⟨areaIndex (4,5,7),true,(195009/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(174299/1000000)⟩, ⟨areaIndex (2,3,5),false,(174309/250000)⟩, ⟨areaIndex (1,2,5),true,(13053/125000)⟩,
   ⟨areaIndex (1,2,3),true,(13053/125000)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (5,8,9),true,(74239/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[51, 5, 24, 16, 79, 70, 13],⟨areaIndex (3,7,9),true,(176201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[52, 3, 16, 77, 80, 71, 14],⟨areaIndex (3,8,9),true,(117561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[2, 66, 31, 78, 80, 7],⟨areaIndex (4,5,8),true,(28201/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[53, 0, 72, 74, 101, 25, 97],⟨areaIndex (0,7,8),true,(25279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[52, 65, 16, 9, 107, 106, 47],⟨areaIndex (0,2,7),true,(159503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[53, 66, 17, 10, 56, 42],⟨areaIndex (2,4,7),false,(558673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[54, 67, 18, 11, 54],⟨areaIndex (4,7,9),false,(556669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[55, 18, 69, 4, 25, 15, 95],⟨areaIndex (1,2,8),true,(23643/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[56, 19, 70, 5, 56],⟨areaIndex (5,8,9),false,(610673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,4, true⟩,[2, 37, 71, 73, 31, 104],⟨areaIndex (0,4,8),true,(34999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,4,5, false⟩,[3, 38, 72, 74, 15, 75],⟨areaIndex (4,5,8),true,(74261/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[2, 39, 72, 15, 116, 115, 57],⟨areaIndex (0,1,7),true,(123199/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(123199/1000000)⟩, ⟨areaIndex (4,5,8),true,(74261/500000)⟩, ⟨areaIndex (0,4,8),true,(34999/250000)⟩,
   ⟨areaIndex (5,8,9),false,(610673/1000000)⟩, ⟨areaIndex (1,2,8),true,(23643/125000)⟩, ⟨areaIndex (4,7,9),false,(556669/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(558673/1000000)⟩, ⟨areaIndex (0,2,7),true,(159503/1000000)⟩, ⟨areaIndex (0,7,8),true,(25279/250000)⟩,
   ⟨areaIndex (4,5,8),true,(28201/200000)⟩, ⟨areaIndex (3,8,9),true,(117561/1000000)⟩, ⟨areaIndex (3,7,9),true,(176201/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[8, 76],⟨areaIndex (0,2,4),true,(350483/500000)⟩⟩, .regular ⟨.polynomial 42,[9, 77],⟨areaIndex (0,4,9),true,(350483/500000)⟩⟩,
   .regular ⟨.polynomial 43,[78, 18],⟨areaIndex (2,4,5),true,(717179/1000000)⟩⟩, .regular ⟨.polynomial 44,[79, 19],⟨areaIndex (4,5,9),true,(717179/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 38, 101],⟨areaIndex (0,1,4),true,(90043/250000)⟩⟩, .regular ⟨.polynomial 46,[5, 13, 99],⟨areaIndex (0,1,8),true,(63463/200000)⟩⟩,
   .regular ⟨.polynomial 47,[76, 13, 34],⟨areaIndex (0,4,7),false,(406131/1000000)⟩⟩, .regular ⟨.polynomial 48,[45, 9, 90],⟨areaIndex (0,3,4),true,(65977/200000)⟩⟩,
   .regular ⟨.polynomial 0,[12, 104, 96],⟨areaIndex (1,2,4),true,(46893/125000)⟩⟩, .regular ⟨.polynomial 49,[92, 90, 10],⟨areaIndex (3,4,5),true,(167261/500000)⟩⟩,
   .regular ⟨.polynomial 50,[32, 21, 83],⟨areaIndex (3,5,9),true,(194459/500000)⟩⟩, .regular ⟨.polynomial 1,[130, 9, 6, 66, 81],⟨areaIndex (0,1,9),true,(14081/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(14081/125000)⟩, ⟨areaIndex (3,5,9),true,(194459/500000)⟩, ⟨areaIndex (3,4,5),true,(167261/500000)⟩,
   ⟨areaIndex (1,2,4),true,(46893/125000)⟩, ⟨areaIndex (0,3,4),true,(65977/200000)⟩, ⟨areaIndex (0,4,7),false,(406131/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(63463/200000)⟩, ⟨areaIndex (0,1,4),true,(90043/250000)⟩, ⟨areaIndex (4,5,9),true,(717179/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(717179/1000000)⟩, ⟨areaIndex (0,4,9),true,(350483/500000)⟩, ⟨areaIndex (0,2,4),true,(350483/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[129, 10, 0, 120, 83],⟨areaIndex (0,5,9),true,(18723/200000)⟩⟩, .regular ⟨.polynomial 52,[5, 119, 123, 121, 6],⟨areaIndex (0,3,5),true,(24209/250000)⟩⟩,
   .regular ⟨.polynomial 3,[133, 11, 128, 5, 84],⟨areaIndex (1,2,5),true,(115351/1000000)⟩⟩, .regular ⟨.polynomial 4,[134, 64, 14, 115, 82],⟨areaIndex (0,2,9),true,(19081/200000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 65, 116, 13, 83],⟨areaIndex (2,5,9),true,(100063/1000000)⟩⟩, .regular ⟨.polynomial 53,[110, 0, 108, 14, 36],⟨areaIndex (2,4,9),true,(56393/500000)⟩⟩,
   .regular ⟨.polynomial 54,[52, 92, 16, 94, 23],⟨areaIndex (0,4,8),true,(141159/1000000)⟩⟩, .regular ⟨.polynomial 55,[16, 101, 1, 9, 79],⟨areaIndex (2,3,4),true,(123629/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 96, 108, 37, 26],⟨areaIndex (4,5,8),true,(18981/125000)⟩⟩, .regular ⟨.polynomial 57,[109, 17, 3, 0, 84],⟨areaIndex (4,8,9),true,(47591/500000)⟩⟩,
   .regular ⟨.polynomial 58,[39, 0, 18, 98, 27],⟨areaIndex (4,5,8),true,(153159/1000000)⟩⟩, .regular ⟨.polynomial 59,[20, 96, 6, 40, 83],⟨areaIndex (2,5,7),true,(102063/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(102063/1000000)⟩, ⟨areaIndex (4,5,8),true,(153159/1000000)⟩, ⟨areaIndex (4,8,9),true,(47591/500000)⟩,
   ⟨areaIndex (4,5,8),true,(18981/125000)⟩, ⟨areaIndex (2,3,4),true,(123629/1000000)⟩, ⟨areaIndex (0,4,8),true,(141159/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(56393/500000)⟩, ⟨areaIndex (2,5,9),true,(100063/1000000)⟩, ⟨areaIndex (0,2,9),true,(19081/200000)⟩,
   ⟨areaIndex (1,2,5),true,(115351/1000000)⟩, ⟨areaIndex (0,3,5),true,(24209/250000)⟩, ⟨areaIndex (0,5,9),true,(18723/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 60,[4, 130, 14, 31, 21, 134, 43],⟨areaIndex (0,4,7),true,(188677/1000000)⟩⟩, .regular ⟨.polynomial 61,[93, 44, 133, 116, 12, 5, 21],⟨areaIndex (0,2,3),false,(827329/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 54, 132, 6, 136, 23, 96],⟨areaIndex (3,5,7),true,(123431/1000000)⟩⟩, .regular ⟨.polynomial 62,[17, 40, 16, 55, 109, 3, 87],⟨areaIndex (2,3,7),true,(24159/125000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 109, 116, 127, 124, 120, 90],⟨areaIndex (1,2,8),true,(19221/100000)⟩⟩, .regular ⟨.polynomial 18,[57, 110, 105, 121, 117, 2, 91],⟨areaIndex (2,7,8),true,(17007/125000)⟩⟩,
   .regular ⟨.polynomial 19,[106, 19, 8, 3, 54, 111, 92],⟨areaIndex (7,8,9),true,(128737/1000000)⟩⟩, .regular ⟨.polynomial 20,[28, 141, 139, 3, 145, 115, 101],⟨areaIndex (3,5,7),true,(15701/125000)⟩⟩,
   .regular ⟨.polynomial 21,[140, 42, 19, 115, 30, 113, 92],⟨areaIndex (0,3,8),true,(100427/1000000)⟩⟩, .regular ⟨.polynomial 63,[152, 50, 24, 139, 28, 9, 103],⟨areaIndex (1,5,7),true,(2039/20000)⟩⟩,
   .regular ⟨.polynomial 23,[33, 107, 16, 140, 18, 51, 102],⟨areaIndex (2,5,7),true,(107141/1000000)⟩⟩, .regular ⟨.polynomial 64,[105, 42, 10],⟨areaIndex (2,4,7),false,(266243/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(266243/500000)⟩, ⟨areaIndex (2,5,7),true,(107141/1000000)⟩, ⟨areaIndex (1,5,7),true,(2039/20000)⟩,
   ⟨areaIndex (0,3,8),true,(100427/1000000)⟩, ⟨areaIndex (3,5,7),true,(15701/125000)⟩, ⟨areaIndex (7,8,9),true,(128737/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(17007/125000)⟩, ⟨areaIndex (1,2,8),true,(19221/100000)⟩, ⟨areaIndex (2,3,7),true,(24159/125000)⟩,
   ⟨areaIndex (3,5,7),true,(123431/1000000)⟩, ⟨areaIndex (0,2,3),false,(827329/1000000)⟩, ⟨areaIndex (0,4,7),true,(188677/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 65,[17, 104, 14],⟨areaIndex (0,8,9),false,(128731/200000)⟩⟩, .regular ⟨.polynomial 29,[8, 133, 125],⟨areaIndex (1,2,4),true,(37821/100000)⟩⟩,
   .regular ⟨.polynomial 66,[10, 3, 6],⟨areaIndex (2,3,5),true,(426021/1000000)⟩⟩, .regular ⟨.polynomial 31,[127, 9, 115],⟨areaIndex (2,4,7),true,(40257/125000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 10, 56],⟨areaIndex (2,5,8),true,(180263/500000)⟩⟩, .regular ⟨.polynomial 33,[124, 122, 18],⟨areaIndex (3,4,5),true,(339159/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 53, 115],⟨areaIndex (3,5,9),true,(394809/1000000)⟩⟩, .regular ⟨.polynomial 35,[119, 21, 12],⟨areaIndex (4,7,9),true,(316919/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[60, 117, 13],⟨areaIndex (5,8,9),true,(169533/500000)⟩⟩, .support 67 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [39, 8] ⟨areaIndex (0,1,9),true,(23533/200000)⟩,
   .support 68 ⟨areaIndex (3,4,7), areaIndex (2,4,7), areaIndex (2,3,4), (1023/1000)⟩ [130, 10] ⟨areaIndex (2,3,4),true,(8361/62500)⟩, .regular ⟨.polynomial 40,[5],⟨areaIndex (2,3,5),false,(660841/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(660841/1000000)⟩, ⟨areaIndex (2,3,4),true,(8361/62500)⟩, ⟨areaIndex (0,1,9),true,(23533/200000)⟩,
   ⟨areaIndex (5,8,9),true,(169533/500000)⟩, ⟨areaIndex (4,7,9),true,(316919/1000000)⟩, ⟨areaIndex (3,5,9),true,(394809/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(339159/1000000)⟩, ⟨areaIndex (2,5,8),true,(180263/500000)⟩, ⟨areaIndex (2,4,7),true,(40257/125000)⟩,
   ⟨areaIndex (2,3,5),true,(426021/1000000)⟩, ⟨areaIndex (1,2,4),true,(37821/100000)⟩, ⟨areaIndex (0,8,9),false,(128731/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[9],⟨areaIndex (3,4,5),false,(573979/1000000)⟩⟩, .regular ⟨.polynomial 69,[2],⟨areaIndex (2,4,5),false,(54139/62500)⟩⟩,
   .regular ⟨.polynomial 69,[47],⟨areaIndex (2,3,4),false,(282821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[122, 148, 26, 51, 35, 151, 33],⟨areaIndex (2,7,9),true,(24073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[26, 24, 162, 59, 160, 49, 10],⟨areaIndex (4,5,7),true,(210621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[27, 25, 163, 60, 158, 12, 134],⟨areaIndex (5,7,8),true,(1923/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,9, true⟩,[124, 14, 29, 61, 38, 122],⟨areaIndex (0,7,9),false,(87303/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,5,9, true⟩,[125, 15, 30, 62, 42, 38, 115],⟨areaIndex (5,7,9),false,(37393/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[8, 24, 21, 28, 5, 7],⟨areaIndex (3,4,7),false,(21279/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 4, 22, 17, 148, 139, 14],⟨areaIndex (3,7,9),true,(20521/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[8, 35, 17, 146, 40, 54],⟨areaIndex (4,8,9),true,(4847/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[23, 135, 29, 147, 58, 34],⟨areaIndex (0,4,8),true,(77689/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(77689/500000)⟩, ⟨areaIndex (4,8,9),true,(4847/50000)⟩, ⟨areaIndex (3,7,9),true,(20521/100000)⟩,
   ⟨areaIndex (3,4,7),false,(21279/50000)⟩, ⟨areaIndex (5,7,9),false,(37393/125000)⟩, ⟨areaIndex (0,7,9),false,(87303/250000)⟩,
   ⟨areaIndex (5,7,8),true,(1923/15625)⟩, ⟨areaIndex (4,5,7),true,(210621/1000000)⟩, ⟨areaIndex (2,7,9),true,(24073/250000)⟩,
   ⟨areaIndex (2,3,4),false,(282821/1000000)⟩, ⟨areaIndex (2,4,5),false,(54139/62500)⟩, ⟨areaIndex (3,4,5),false,(573979/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,0,9, true⟩,[24, 136, 30, 148, 44, 128, 5],⟨areaIndex (0,8,9),false,(308469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[25, 137, 31, 149, 58, 8],⟨areaIndex (4,5,8),true,(81021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,5,9, true⟩,[26, 138, 32, 150, 45, 122, 6],⟨areaIndex (5,8,9),false,(292199/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[14, 1, 144, 146, 173, 38, 169],⟨areaIndex (0,7,8),true,(54251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 140, 143, 147, 50, 172, 170],⟨areaIndex (0,5,8),true,(46919/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[125, 138, 21, 12, 64, 179, 49],⟨areaIndex (0,2,7),true,(160537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[126, 139, 22, 13, 16, 48],⟨areaIndex (2,4,7),false,(105347/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[127, 22, 8, 5, 29, 52, 167],⟨areaIndex (1,2,8),true,(52513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[5, 37, 141, 14, 185, 62, 22],⟨areaIndex (0,1,7),true,(133891/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 145],⟨areaIndex (0,2,4),true,(11068/15625)⟩⟩,
   .regular ⟨.polynomial 42,[6, 146],⟨areaIndex (0,4,9),true,(11068/15625)⟩⟩, .regular ⟨.polynomial 43,[147, 17],⟨areaIndex (2,4,5),true,(361461/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(361461/500000)⟩, ⟨areaIndex (0,4,9),true,(11068/15625)⟩, ⟨areaIndex (0,2,4),true,(11068/15625)⟩,
   ⟨areaIndex (0,1,7),true,(133891/1000000)⟩, ⟨areaIndex (1,2,8),true,(52513/250000)⟩, ⟨areaIndex (2,4,7),false,(105347/200000)⟩,
   ⟨areaIndex (0,2,7),true,(160537/1000000)⟩, ⟨areaIndex (0,5,8),true,(46919/500000)⟩, ⟨areaIndex (0,7,8),true,(54251/500000)⟩,
   ⟨areaIndex (5,8,9),false,(292199/500000)⟩, ⟨areaIndex (4,5,8),true,(81021/500000)⟩, ⟨areaIndex (0,8,9),false,(308469/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 44,[148, 18],⟨areaIndex (4,5,9),true,(361461/500000)⟩⟩, .regular ⟨.polynomial 45,[4, 48, 170],⟨areaIndex (0,1,4),true,(25973/62500)⟩⟩,
   .regular ⟨.polynomial 46,[5, 10, 168],⟨areaIndex (0,1,8),true,(335393/1000000)⟩⟩, .regular ⟨.polynomial 47,[145, 9, 35],⟨areaIndex (0,4,7),false,(398073/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[43, 16, 159],⟨areaIndex (0,3,4),true,(69761/200000)⟩⟩, .regular ⟨.polynomial 0,[9, 173, 165],⟨areaIndex (1,2,4),true,(99013/250000)⟩⟩,
   .regular ⟨.polynomial 70,[175, 44, 25],⟨areaIndex (1,4,5),true,(405571/1000000)⟩⟩, .regular ⟨.polynomial 71,[45, 173, 25],⟨areaIndex (1,5,8),true,(159011/500000)⟩⟩,
   .regular ⟨.polynomial 49,[163, 161, 18],⟨areaIndex (3,4,5),true,(174021/500000)⟩⟩, .regular ⟨.polynomial 50,[49, 23, 154],⟨areaIndex (3,5,9),true,(211909/500000)⟩⟩,
   .regular ⟨.polynomial 72,[158, 23, 51],⟨areaIndex (4,7,9),true,(318677/1000000)⟩⟩, .regular ⟨.polynomial 73,[29, 156, 52],⟨areaIndex (5,8,9),true,(344809/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(344809/1000000)⟩, ⟨areaIndex (4,7,9),true,(318677/1000000)⟩, ⟨areaIndex (3,5,9),true,(211909/500000)⟩,
   ⟨areaIndex (3,4,5),true,(174021/500000)⟩, ⟨areaIndex (1,5,8),true,(159011/500000)⟩, ⟨areaIndex (1,4,5),true,(405571/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(99013/250000)⟩, ⟨areaIndex (0,3,4),true,(69761/200000)⟩, ⟨areaIndex (0,4,7),false,(398073/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(335393/1000000)⟩, ⟨areaIndex (0,1,4),true,(25973/62500)⟩, ⟨areaIndex (4,5,9),true,(361461/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[203, 13, 10, 68, 154],⟨areaIndex (0,1,9),true,(59911/500000)⟩⟩, .regular ⟨.polynomial 51,[202, 14, 0, 193, 156],⟨areaIndex (0,5,9),true,(9529/100000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 192, 196, 194, 10],⟨areaIndex (0,3,5),true,(6451/62500)⟩⟩, .regular ⟨.polynomial 3,[206, 15, 201, 9, 157],⟨areaIndex (1,2,5),true,(23633/200000)⟩⟩,
   .regular ⟨.polynomial 4,[207, 70, 18, 188, 155],⟨areaIndex (0,2,9),true,(4927/50000)⟩⟩, .regular ⟨.polynomial 5,[1, 71, 189, 17, 156],⟨areaIndex (2,5,9),true,(103951/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[43, 0, 181, 18, 42],⟨areaIndex (2,4,9),true,(122779/1000000)⟩⟩, .regular ⟨.polynomial 74,[21, 167, 66, 179, 24],⟨areaIndex (0,4,8),true,(79189/500000)⟩⟩,
   .regular ⟨.polynomial 75,[14, 19, 13, 1, 42],⟨areaIndex (1,4,9),true,(388017/1000000)⟩⟩, .regular ⟨.polynomial 56,[21, 169, 181, 40, 26],⟨areaIndex (4,5,8),true,(6593/40000)⟩⟩,
   .regular ⟨.polynomial 57,[182, 21, 3, 0, 44],⟨areaIndex (4,8,9),true,(100977/1000000)⟩⟩, .regular ⟨.polynomial 76,[16, 6, 22, 214, 2, 209, 165],⟨areaIndex (1,5,9),true,(162697/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(162697/1000000)⟩, ⟨areaIndex (4,8,9),true,(100977/1000000)⟩, ⟨areaIndex (4,5,8),true,(6593/40000)⟩,
   ⟨areaIndex (1,4,9),true,(388017/1000000)⟩, ⟨areaIndex (0,4,8),true,(79189/500000)⟩, ⟨areaIndex (2,4,9),true,(122779/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(103951/1000000)⟩, ⟨areaIndex (0,2,9),true,(4927/50000)⟩, ⟨areaIndex (1,2,5),true,(23633/200000)⟩,
   ⟨areaIndex (0,3,5),true,(6451/62500)⟩, ⟨areaIndex (0,5,9),true,(9529/100000)⟩, ⟨areaIndex (0,1,9),true,(59911/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 77,[169, 26, 44, 204, 6, 71, 164],⟨areaIndex (2,5,7),true,(26831/250000)⟩⟩, .regular ⟨.polynomial 60,[50, 203, 16, 31, 25, 207, 49],⟨areaIndex (0,4,7),true,(25639/125000)⟩⟩,
   .regular ⟨.polynomial 61,[166, 50, 206, 189, 12, 51, 25],⟨areaIndex (0,2,3),false,(774829/1000000)⟩⟩, .regular ⟨.polynomial 15,[12, 59, 205, 52, 209, 27, 169],⟨areaIndex (3,5,7),true,(64107/500000)⟩⟩,
   .regular ⟨.polynomial 78,[20, 9, 16, 22, 4, 188, 50],⟨areaIndex (1,8,9),true,(55049/250000)⟩⟩, .regular ⟨.polynomial 62,[20, 49, 19, 61, 183, 4, 161],⟨areaIndex (2,3,7),true,(53271/250000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 183, 178, 63, 190, 2, 53],⟨areaIndex (2,7,8),true,(70991/500000)⟩⟩, .regular ⟨.polynomial 19,[179, 21, 8, 3, 20, 184, 54],⟨areaIndex (7,8,9),true,(7143/50000)⟩⟩,
   .regular ⟨.polynomial 20,[32, 214, 212, 2, 218, 188, 174],⟨areaIndex (3,5,7),true,(64153/500000)⟩⟩, .regular ⟨.polynomial 63,[224, 52, 27, 211, 31, 8, 175],⟨areaIndex (1,5,7),true,(114709/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[36, 179, 15, 212, 17, 53, 174],⟨areaIndex (2,5,7),true,(5571/50000)⟩⟩, .regular ⟨.polynomial 64,[177, 41, 9],⟨areaIndex (2,4,7),false,(515017/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(515017/1000000)⟩, ⟨areaIndex (2,5,7),true,(5571/50000)⟩, ⟨areaIndex (1,5,7),true,(114709/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(64153/500000)⟩, ⟨areaIndex (7,8,9),true,(7143/50000)⟩, ⟨areaIndex (2,7,8),true,(70991/500000)⟩,
   ⟨areaIndex (2,3,7),true,(53271/250000)⟩, ⟨areaIndex (1,8,9),true,(55049/250000)⟩, ⟨areaIndex (3,5,7),true,(64107/500000)⟩,
   ⟨areaIndex (0,2,3),false,(774829/1000000)⟩, ⟨areaIndex (0,4,7),true,(25639/125000)⟩, ⟨areaIndex (2,5,7),true,(26831/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 79,[178, 16, 196],⟨areaIndex (0,2,8),false,(78661/125000)⟩⟩, .regular ⟨.polynomial 66,[7, 2, 4],⟨areaIndex (2,3,5),true,(45281/100000)⟩⟩,
   .regular ⟨.polynomial 31,[198, 7, 186],⟨areaIndex (2,4,7),true,(163991/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 8, 57],⟨areaIndex (2,5,8),true,(188237/500000)⟩⟩,
   .regular ⟨.polynomial 33,[195, 193, 18],⟨areaIndex (3,4,5),true,(14033/40000)⟩⟩, .regular ⟨.polynomial 34,[8, 55, 186],⟨areaIndex (3,5,9),true,(106629/250000)⟩⟩,
   .regular ⟨.polynomial 35,[190, 19, 10],⟨areaIndex (4,7,9),true,(336837/1000000)⟩⟩, .regular ⟨.polynomial 36,[61, 188, 11],⟨areaIndex (5,8,9),true,(89733/250000)⟩⟩,
   .support 67 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [41, 55] ⟨areaIndex (0,1,9),true,(16641/125000)⟩, .support 68 ⟨areaIndex (3,4,7), areaIndex (2,4,7), areaIndex (2,3,4), (1023/1000)⟩ [201, 9] ⟨areaIndex (2,3,4),true,(6927/50000)⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (2,3,5),false,(25967/40000)⟩⟩, .regular ⟨.polynomial 40,[9],⟨areaIndex (3,4,5),false,(54719/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(54719/100000)⟩, ⟨areaIndex (2,3,5),false,(25967/40000)⟩, ⟨areaIndex (2,3,4),true,(6927/50000)⟩,
   ⟨areaIndex (0,1,9),true,(16641/125000)⟩, ⟨areaIndex (5,8,9),true,(89733/250000)⟩, ⟨areaIndex (4,7,9),true,(336837/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(106629/250000)⟩, ⟨areaIndex (3,4,5),true,(14033/40000)⟩, ⟨areaIndex (2,5,8),true,(188237/500000)⟩,
   ⟨areaIndex (2,4,7),true,(163991/500000)⟩, ⟨areaIndex (2,3,5),true,(45281/100000)⟩, ⟨areaIndex (0,2,8),false,(78661/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 69,[2],⟨areaIndex (2,4,5),false,(43073/50000)⟩⟩, .regular ⟨.polynomial 69,[49],⟨areaIndex (2,3,4),false,(138539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[193, 219, 24, 53, 33, 222, 31],⟨areaIndex (2,7,9),true,(9857/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[24, 21, 233, 57, 231, 51, 10],⟨areaIndex (4,5,7),true,(111013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 22, 234, 58, 59, 12, 205],⟨areaIndex (5,7,8),true,(63627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,9, true⟩,[195, 14, 27, 59, 36, 193],⟨areaIndex (0,7,9),false,(162179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,5,9, true⟩,[196, 15, 28, 60, 40, 36, 186],⟨areaIndex (5,7,9),false,(27367/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,1,2, true⟩,[18, 24, 63, 61, 199, 186],⟨areaIndex (1,2,7),false,(510579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[9, 23, 21, 26, 6, 8],⟨areaIndex (3,4,7),false,(24993/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 5, 22, 18, 220, 211, 15],⟨areaIndex (3,7,9),true,(109989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[9, 36, 18, 218, 39, 57],⟨areaIndex (4,8,9),true,(20307/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,9, true⟩,[23, 207, 28, 219, 42, 199, 5],⟨areaIndex (0,8,9),false,(602961/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(602961/1000000)⟩, ⟨areaIndex (4,8,9),true,(20307/200000)⟩, ⟨areaIndex (3,7,9),true,(109989/500000)⟩,
   ⟨areaIndex (3,4,7),false,(24993/62500)⟩, ⟨areaIndex (1,2,7),false,(510579/1000000)⟩, ⟨areaIndex (5,7,9),false,(27367/100000)⟩,
   ⟨areaIndex (0,7,9),false,(162179/500000)⟩, ⟨areaIndex (5,7,8),true,(63627/500000)⟩, ⟨areaIndex (4,5,7),true,(111013/500000)⟩,
   ⟨areaIndex (2,7,9),true,(9857/100000)⟩, ⟨areaIndex (2,3,4),false,(138539/500000)⟩, ⟨areaIndex (2,4,5),false,(43073/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,1,2, true⟩,[24, 208, 29, 220, 199, 4],⟨areaIndex (1,2,8),false,(587287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[25, 209, 30, 221, 61, 9],⟨areaIndex (4,5,8),true,(34127/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,5,9, true⟩,[26, 210, 31, 222, 44, 194, 7],⟨areaIndex (5,8,9),false,(142567/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[15, 1, 216, 218, 245, 37, 241],⟨areaIndex (0,7,8),true,(56027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 212, 215, 219, 49, 244, 242],⟨areaIndex (0,5,8),true,(763/8000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[197, 210, 22, 13, 67, 251, 48],⟨areaIndex (0,2,7),true,(162207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[198, 211, 23, 14, 17, 47],⟨areaIndex (2,4,7),false,(507903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[199, 212, 24, 15, 199],⟨areaIndex (4,5,7),false,(414841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[200, 213, 25, 16, 200],⟨areaIndex (4,7,9),false,(132413/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[201, 25, 10, 7, 63, 53, 241],⟨areaIndex (1,2,8),true,(224801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[7, 38, 215, 17, 259, 67, 25],⟨areaIndex (0,1,7),true,(35371/250000)⟩⟩, .regular ⟨.polynomial 41,[7, 219],⟨areaIndex (0,2,4),true,(22247/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(22247/31250)⟩, ⟨areaIndex (0,1,7),true,(35371/250000)⟩, ⟨areaIndex (1,2,8),true,(224801/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(132413/250000)⟩, ⟨areaIndex (4,5,7),false,(414841/1000000)⟩, ⟨areaIndex (2,4,7),false,(507903/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(162207/1000000)⟩, ⟨areaIndex (0,5,8),true,(763/8000)⟩, ⟨areaIndex (0,7,8),true,(56027/500000)⟩,
   ⟨areaIndex (5,8,9),false,(142567/250000)⟩, ⟨areaIndex (4,5,8),true,(34127/200000)⟩, ⟨areaIndex (1,2,8),false,(587287/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 42,[8, 220],⟨areaIndex (0,4,9),true,(22247/31250)⟩⟩, .regular ⟨.polynomial 43,[221, 20],⟨areaIndex (2,4,5),true,(11361/15625)⟩⟩,
   .regular ⟨.polynomial 44,[222, 21],⟨areaIndex (4,5,9),true,(11361/15625)⟩⟩, .regular ⟨.polynomial 45,[4, 49, 244],⟨areaIndex (0,1,4),true,(109899/250000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 12, 242],⟨areaIndex (0,1,8),true,(173269/500000)⟩⟩, .regular ⟨.polynomial 0,[7, 245, 237],⟨areaIndex (1,2,4),true,(410801/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[246, 49, 19],⟨areaIndex (1,4,9),true,(414731/1000000)⟩⟩, .regular ⟨.polynomial 71,[45, 245, 26],⟨areaIndex (1,5,8),true,(334963/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[235, 233, 18],⟨areaIndex (3,4,5),true,(71327/200000)⟩⟩, .regular ⟨.polynomial 50,[48, 23, 226],⟨areaIndex (3,5,9),true,(110321/250000)⟩⟩,
   .regular ⟨.polynomial 72,[230, 23, 50],⟨areaIndex (4,7,9),true,(67479/200000)⟩⟩, .regular ⟨.polynomial 51,[272, 10, 38, 263, 226],⟨areaIndex (0,5,9),true,(9723/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(9723/100000)⟩, ⟨areaIndex (4,7,9),true,(67479/200000)⟩, ⟨areaIndex (3,5,9),true,(110321/250000)⟩,
   ⟨areaIndex (3,4,5),true,(71327/200000)⟩, ⟨areaIndex (1,5,8),true,(334963/1000000)⟩, ⟨areaIndex (1,4,9),true,(414731/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(410801/1000000)⟩, ⟨areaIndex (0,1,8),true,(173269/500000)⟩, ⟨areaIndex (0,1,4),true,(109899/250000)⟩,
   ⟨areaIndex (4,5,9),true,(11361/15625)⟩, ⟨areaIndex (2,4,5),true,(11361/15625)⟩, ⟨areaIndex (0,4,9),true,(22247/31250)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 3,[275, 10, 270, 6, 226],⟨areaIndex (1,2,5),true,(30041/250000)⟩⟩, .regular ⟨.polynomial 4,[276, 66, 13, 257, 224],⟨areaIndex (0,2,9),true,(20033/200000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 67, 258, 12, 225],⟨areaIndex (2,5,9),true,(106293/1000000)⟩⟩, .regular ⟨.polynomial 53,[41, 0, 250, 13, 40],⟨areaIndex (2,4,9),true,(126847/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[16, 236, 62, 248, 21],⟨areaIndex (0,4,8),true,(16791/100000)⟩⟩, .regular ⟨.polynomial 81,[39, 20, 50, 243, 245],⟨areaIndex (2,4,9),false,(104169/250000)⟩⟩,
   .regular ⟨.polynomial 56,[16, 238, 250, 38, 23],⟨areaIndex (4,5,8),true,(173791/1000000)⟩⟩, .regular ⟨.polynomial 57,[251, 16, 3, 0, 42],⟨areaIndex (4,8,9),true,(20817/200000)⟩⟩,
   .regular ⟨.polynomial 82,[272, 59, 270, 11, 24],⟨areaIndex (0,3,5),true,(21743/200000)⟩⟩, .regular ⟨.polynomial 60,[47, 271, 12, 27, 19, 275, 46],⟨areaIndex (0,4,7),true,(106561/500000)⟩⟩,
   .regular ⟨.polynomial 15,[1, 55, 272, 48, 276, 20, 236],⟨areaIndex (3,5,7),true,(131901/1000000)⟩⟩, .regular ⟨.polynomial 83,[266, 255, 248, 17, 15, 49, 46],⟨areaIndex (1,3,8),true,(143123/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(143123/1000000)⟩, ⟨areaIndex (3,5,7),true,(131901/1000000)⟩, ⟨areaIndex (0,4,7),true,(106561/500000)⟩,
   ⟨areaIndex (0,3,5),true,(21743/200000)⟩, ⟨areaIndex (4,8,9),true,(20817/200000)⟩, ⟨areaIndex (4,5,8),true,(173791/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(104169/250000)⟩, ⟨areaIndex (0,4,8),true,(16791/100000)⟩, ⟨areaIndex (2,4,9),true,(126847/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(106293/1000000)⟩, ⟨areaIndex (0,2,9),true,(20033/200000)⟩, ⟨areaIndex (1,2,5),true,(30041/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 62,[15, 45, 14, 57, 250, 61, 228],⟨areaIndex (2,3,7),true,(14077/62500)⟩⟩, .regular ⟨.polynomial 18,[58, 250, 245, 59, 257, 2, 49],⟨areaIndex (2,7,8),true,(1939/12500)⟩⟩,
   .regular ⟨.polynomial 19,[246, 16, 6, 3, 15, 251, 50],⟨areaIndex (7,8,9),true,(157433/1000000)⟩⟩, .regular ⟨.polynomial 84,[52, 239, 6, 11, 285, 253, 24],⟨areaIndex (0,2,3),false,(37741/50000)⟩⟩,
   .regular ⟨.polynomial 85,[24, 245, 21, 278, 55, 48, 240],⟨areaIndex (1,5,7),true,(991/8000)⟩⟩, .regular ⟨.polynomial 23,[29, 246, 13, 279, 15, 49, 241],⟨areaIndex (2,5,7),true,(113913/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[244, 36, 8],⟨areaIndex (2,4,7),false,(505337/1000000)⟩⟩, .regular ⟨.polynomial 79,[245, 14, 263],⟨areaIndex (0,2,8),false,(154939/250000)⟩⟩,
   .regular ⟨.polynomial 86,[8, 272, 259],⟨areaIndex (1,3,4),true,(329123/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 3, 10],⟨areaIndex (2,3,5),true,(235523/500000)⟩⟩,
   .regular ⟨.polynomial 31,[266, 8, 254],⟨areaIndex (2,4,7),true,(1066/3125)⟩⟩, .regular ⟨.polynomial 32,[5, 9, 54],⟨areaIndex (2,5,8),true,(396287/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(396287/1000000)⟩, ⟨areaIndex (2,4,7),true,(1066/3125)⟩, ⟨areaIndex (2,3,5),true,(235523/500000)⟩,
   ⟨areaIndex (1,3,4),true,(329123/1000000)⟩, ⟨areaIndex (0,2,8),false,(154939/250000)⟩, ⟨areaIndex (2,4,7),false,(505337/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(113913/1000000)⟩, ⟨areaIndex (1,5,7),true,(991/8000)⟩, ⟨areaIndex (0,2,3),false,(37741/50000)⟩,
   ⟨areaIndex (7,8,9),true,(157433/1000000)⟩, ⟨areaIndex (2,7,8),true,(1939/12500)⟩, ⟨areaIndex (2,3,7),true,(14077/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 33,[263, 261, 17],⟨areaIndex (3,4,5),true,(359791/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 51, 254],⟨areaIndex (3,5,9),true,(444879/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[258, 18, 11],⟨areaIndex (4,7,9),true,(177259/500000)⟩⟩, .regular ⟨.polynomial 36,[58, 256, 12],⟨areaIndex (5,8,9),true,(377687/1000000)⟩⟩,
   .support 67 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [35, 52] ⟨areaIndex (0,1,9),true,(71143/500000)⟩, .support 68 ⟨areaIndex (3,4,7), areaIndex (2,4,7), areaIndex (2,3,4), (1023/1000)⟩ [269, 10] ⟨areaIndex (2,3,4),true,(7059/50000)⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (2,3,5),false,(640209/1000000)⟩⟩, .regular ⟨.polynomial 40,[9],⟨areaIndex (3,4,5),false,(264477/500000)⟩⟩,
   .regular ⟨.polynomial 69,[2],⟨areaIndex (2,4,5),false,(42941/50000)⟩⟩, .regular ⟨.polynomial 69,[43],⟨areaIndex (2,3,4),false,(4264/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[261, 287, 24, 47, 32, 290, 30],⟨areaIndex (2,7,9),true,(99749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 22, 301, 53, 54, 11, 272],⟨areaIndex (5,7,8),true,(32769/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(32769/250000)⟩, ⟨areaIndex (2,7,9),true,(99749/1000000)⟩, ⟨areaIndex (2,3,4),false,(4264/15625)⟩,
   ⟨areaIndex (2,4,5),false,(42941/50000)⟩, ⟨areaIndex (3,4,5),false,(264477/500000)⟩, ⟨areaIndex (2,3,5),false,(640209/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(7059/50000)⟩, ⟨areaIndex (0,1,9),true,(71143/500000)⟩, ⟨areaIndex (5,8,9),true,(377687/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(177259/500000)⟩, ⟨areaIndex (3,5,9),true,(444879/1000000)⟩, ⟨areaIndex (3,4,5),true,(359791/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,0,9, true⟩,[262, 13, 26, 54, 34, 260],⟨areaIndex (0,7,9),false,(18871/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,5,9, true⟩,[263, 14, 27, 55, 37, 34, 253],⟨areaIndex (5,7,9),false,(249701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,1,2, true⟩,[18, 24, 58, 56, 266, 61],⟨areaIndex (1,2,7),false,(252297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[19, 25, 59, 57, 303, 49, 32],⟨areaIndex (4,5,7),true,(228793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[9, 29, 22, 27, 9],⟨areaIndex (2,3,7),false,(78879/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[10, 30, 23, 28, 11, 8],⟨areaIndex (2,4,7),false,(503949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[11, 31, 24, 29, 8, 10],⟨areaIndex (3,4,7),false,(191041/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 3, 25, 20, 290, 281, 17],⟨areaIndex (3,7,9),true,(58191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[11, 37, 20, 288, 40, 53],⟨areaIndex (4,8,9),true,(20881/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,9, true⟩,[3, 277, 31, 289, 43, 269, 8],⟨areaIndex (0,8,9),false,(592439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,1,2, true⟩,[4, 278, 32, 290, 269, 7],⟨areaIndex (1,2,8),false,(29103/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[5, 279, 33, 291, 57, 7],⟨areaIndex (4,5,8),true,(176403/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(176403/1000000)⟩, ⟨areaIndex (1,2,8),false,(29103/50000)⟩, ⟨areaIndex (0,8,9),false,(592439/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(20881/200000)⟩, ⟨areaIndex (3,7,9),true,(58191/250000)⟩, ⟨areaIndex (3,4,7),false,(191041/500000)⟩,
   ⟨areaIndex (2,4,7),false,(503949/1000000)⟩, ⟨areaIndex (2,3,7),false,(78879/200000)⟩, ⟨areaIndex (4,5,7),true,(228793/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(252297/500000)⟩, ⟨areaIndex (5,7,9),false,(249701/1000000)⟩, ⟨areaIndex (0,7,9),false,(18871/62500)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,5,9, true⟩,[6, 280, 34, 292, 45, 264, 10],⟨areaIndex (5,8,9),false,(111877/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[17, 1, 286, 288, 315, 39, 311],⟨areaIndex (0,7,8),true,(114119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 282, 285, 289, 41, 314, 312],⟨areaIndex (0,5,8),true,(3873/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,9, false⟩,[8, 283, 286, 290, 289, 66],⟨areaIndex (4,8,9),false,(124589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[268, 281, 25, 12, 64, 322, 50],⟨areaIndex (0,2,7),true,(81541/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[269, 282, 26, 13, 20, 49],⟨areaIndex (2,4,7),false,(497281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[270, 283, 27, 14, 270],⟨areaIndex (4,5,7),false,(9929/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[271, 284, 28, 15, 271],⟨areaIndex (4,7,9),false,(104577/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[272, 28, 11, 8, 62, 55, 312],⟨areaIndex (1,2,8),true,(119229/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[8, 42, 286, 21, 330, 64, 28],⟨areaIndex (0,1,7),true,(1467/10000)⟩⟩,
   .support 87 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1385329/1000000)⟩ [17, 19] ⟨areaIndex (1,2,3),false,(310177/500000)⟩, .regular ⟨.polynomial 42,[9, 291],⟨areaIndex (0,4,9),true,(713969/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(713969/1000000)⟩, ⟨areaIndex (1,2,3),false,(310177/500000)⟩, ⟨areaIndex (0,1,7),true,(1467/10000)⟩,
   ⟨areaIndex (1,2,8),true,(119229/500000)⟩, ⟨areaIndex (4,7,9),false,(104577/200000)⟩, ⟨areaIndex (4,5,7),false,(9929/25000)⟩,
   ⟨areaIndex (2,4,7),false,(497281/1000000)⟩, ⟨areaIndex (0,2,7),true,(81541/500000)⟩, ⟨areaIndex (4,8,9),false,(124589/500000)⟩,
   ⟨areaIndex (0,5,8),true,(3873/40000)⟩, ⟨areaIndex (0,7,8),true,(114119/1000000)⟩, ⟨areaIndex (5,8,9),false,(111877/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[292, 24],⟨areaIndex (2,4,5),true,(365463/500000)⟩⟩, .regular ⟨.polynomial 44,[293, 25],⟨areaIndex (4,5,9),true,(365463/500000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 12, 312],⟨areaIndex (0,1,8),true,(353819/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 53, 40],⟨areaIndex (0,2,4),true,(179331/250000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 316, 308],⟨areaIndex (1,2,4),true,(212229/500000)⟩⟩, .regular ⟨.polynomial 71,[48, 315, 29],⟨areaIndex (1,5,8),true,(347951/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[305, 303, 18],⟨areaIndex (3,4,5),true,(362403/1000000)⟩⟩, .regular ⟨.polynomial 50,[56, 23, 296],⟨areaIndex (3,5,9),true,(91533/200000)⟩⟩,
   .regular ⟨.polynomial 72,[300, 23, 53],⟨areaIndex (4,7,9),true,(177419/500000)⟩⟩, .regular ⟨.polynomial 88,[344, 333, 342, 5, 296],⟨areaIndex (0,2,5),true,(23309/250000)⟩⟩,
   .regular ⟨.polynomial 51,[343, 10, 41, 334, 297],⟨areaIndex (0,5,9),true,(98521/1000000)⟩⟩, .regular ⟨.polynomial 3,[346, 10, 1, 6, 297],⟨areaIndex (1,2,5),true,(30531/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(30531/250000)⟩, ⟨areaIndex (0,5,9),true,(98521/1000000)⟩, ⟨areaIndex (0,2,5),true,(23309/250000)⟩,
   ⟨areaIndex (4,7,9),true,(177419/500000)⟩, ⟨areaIndex (3,5,9),true,(91533/200000)⟩, ⟨areaIndex (3,4,5),true,(362403/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(347951/1000000)⟩, ⟨areaIndex (1,2,4),true,(212229/500000)⟩, ⟨areaIndex (0,2,4),true,(179331/250000)⟩,
   ⟨areaIndex (0,1,8),true,(353819/1000000)⟩, ⟨areaIndex (4,5,9),true,(365463/500000)⟩, ⟨areaIndex (2,4,5),true,(365463/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 4,[347, 68, 8, 328, 295],⟨areaIndex (0,2,9),true,(12663/125000)⟩⟩, .regular ⟨.polynomial 89,[8, 320, 329, 43, 67],⟨areaIndex (1,2,3),true,(126247/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 70, 330, 13, 297],⟨areaIndex (2,5,9),true,(107703/1000000)⟩⟩, .regular ⟨.polynomial 53,[45, 0, 322, 14, 44],⟨areaIndex (2,4,9),true,(16241/125000)⟩⟩,
   .regular ⟨.polynomial 90,[2, 314, 55, 323, 42],⟨areaIndex (1,3,9),true,(31037/200000)⟩⟩, .regular ⟨.polynomial 74,[13, 309, 67, 321, 23],⟨areaIndex (0,4,8),true,(174009/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[44, 22, 55, 316, 318],⟨areaIndex (2,4,9),false,(397739/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 311, 323, 39, 25],⟨areaIndex (4,5,8),true,(179483/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[324, 18, 4, 0, 47],⟨areaIndex (4,8,9),true,(106303/1000000)⟩⟩, .regular ⟨.polynomial 82,[345, 70, 343, 14, 26],⟨areaIndex (0,3,5),true,(115747/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[72, 311, 344, 13, 27],⟨areaIndex (0,7,9),true,(66497/500000)⟩⟩, .regular ⟨.polynomial 60,[53, 345, 16, 30, 22, 349, 52],⟨areaIndex (0,4,7),true,(109501/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(109501/500000)⟩, ⟨areaIndex (0,7,9),true,(66497/500000)⟩, ⟨areaIndex (0,3,5),true,(115747/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(106303/1000000)⟩, ⟨areaIndex (4,5,8),true,(179483/1000000)⟩, ⟨areaIndex (2,4,9),false,(397739/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(174009/1000000)⟩, ⟨areaIndex (1,3,9),true,(31037/200000)⟩, ⟨areaIndex (2,4,9),true,(16241/125000)⟩,
   ⟨areaIndex (2,5,9),true,(107703/1000000)⟩, ⟨areaIndex (1,2,3),true,(126247/1000000)⟩, ⟨areaIndex (0,2,9),true,(12663/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 15,[2, 61, 346, 54, 350, 23, 310],⟨areaIndex (3,5,7),true,(136929/1000000)⟩⟩, .regular ⟨.polynomial 83,[340, 329, 322, 20, 19, 55, 52],⟨areaIndex (1,3,8),true,(74103/500000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 51, 18, 63, 324, 68, 302],⟨areaIndex (2,3,7),true,(60041/250000)⟩⟩, .regular ⟨.polynomial 18,[64, 324, 319, 65, 331, 2, 55],⟨areaIndex (2,7,8),true,(41717/250000)⟩⟩,
   .regular ⟨.polynomial 19,[320, 20, 7, 3, 19, 325, 56],⟨areaIndex (7,8,9),true,(170371/1000000)⟩⟩, .regular ⟨.polynomial 92,[336, 341, 12, 333, 345, 328, 37],⟨areaIndex (1,2,3),true,(127339/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[22, 334, 15, 329, 337, 10, 59],⟨areaIndex (4,8,9),true,(541/5000)⟩⟩, .regular ⟨.polynomial 84,[60, 315, 9, 15, 21, 329, 29],⟨areaIndex (0,2,3),false,(36917/50000)⟩⟩,
   .regular ⟨.polynomial 23,[28, 321, 16, 354, 19, 52, 316],⟨areaIndex (2,5,7),true,(115877/1000000)⟩⟩, .regular ⟨.polynomial 64,[40, 9, 70],⟨areaIndex (0,2,4),true,(180801/250000)⟩⟩,
   .regular ⟨.polynomial 79,[320, 16, 338],⟨areaIndex (0,2,8),false,(613657/1000000)⟩⟩, .regular ⟨.polynomial 86,[9, 347, 334],⟨areaIndex (1,3,4),true,(167103/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(167103/500000)⟩, ⟨areaIndex (0,2,8),false,(613657/1000000)⟩, ⟨areaIndex (0,2,4),true,(180801/250000)⟩,
   ⟨areaIndex (2,5,7),true,(115877/1000000)⟩, ⟨areaIndex (0,2,3),false,(36917/50000)⟩, ⟨areaIndex (4,8,9),true,(541/5000)⟩,
   ⟨areaIndex (1,2,3),true,(127339/1000000)⟩, ⟨areaIndex (7,8,9),true,(170371/1000000)⟩, ⟨areaIndex (2,7,8),true,(41717/250000)⟩,
   ⟨areaIndex (2,3,7),true,(60041/250000)⟩, ⟨areaIndex (1,3,8),true,(74103/500000)⟩, ⟨areaIndex (3,5,7),true,(136929/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 66,[9, 3, 11],⟨areaIndex (2,3,5),true,(49297/100000)⟩⟩, .regular ⟨.polynomial 31,[341, 9, 329],⟨areaIndex (2,4,7),true,(88217/250000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 10, 62],⟨areaIndex (2,5,8),true,(413821/1000000)⟩⟩, .regular ⟨.polynomial 33,[338, 336, 19],⟨areaIndex (3,4,5),true,(365483/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 56, 329],⟨areaIndex (3,5,9),true,(462693/1000000)⟩⟩, .regular ⟨.polynomial 35,[333, 10, 12],⟨areaIndex (4,7,9),true,(371571/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[66, 331, 13],⟨areaIndex (5,8,9),true,(394447/1000000)⟩⟩, .support 67 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [40, 57] ⟨areaIndex (0,1,9),true,(29783/200000)⟩,
   .support 68 ⟨areaIndex (3,4,7), areaIndex (2,4,7), areaIndex (2,3,4), (1023/1000)⟩ [344, 50] ⟨areaIndex (2,3,4),true,(143377/1000000)⟩, .regular ⟨.polynomial 94,[46],⟨areaIndex (0,1,2),false,(310177/500000)⟩⟩,
   .regular ⟨.polynomial 39,[16],⟨areaIndex (1,2,5),true,(127339/1000000)⟩⟩, .regular ⟨.polynomial 40,[7],⟨areaIndex (2,3,5),false,(634517/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(634517/1000000)⟩, ⟨areaIndex (1,2,5),true,(127339/1000000)⟩, ⟨areaIndex (0,1,2),false,(310177/500000)⟩,
   ⟨areaIndex (2,3,4),true,(143377/1000000)⟩, ⟨areaIndex (0,1,9),true,(29783/200000)⟩, ⟨areaIndex (5,8,9),true,(394447/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(371571/1000000)⟩, ⟨areaIndex (3,5,9),true,(462693/1000000)⟩, ⟨areaIndex (3,4,5),true,(365483/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(413821/1000000)⟩, ⟨areaIndex (2,4,7),true,(88217/250000)⟩, ⟨areaIndex (2,3,5),true,(49297/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 40,[11],⟨areaIndex (3,4,5),false,(50703/100000)⟩⟩, .regular ⟨.polynomial 69,[4],⟨areaIndex (2,4,5),false,(856623/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[49],⟨areaIndex (2,3,4),false,(134537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[338, 364, 27, 53, 38, 367, 35],⟨areaIndex (2,7,9),true,(100657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 25, 378, 59, 61, 13, 349],⟨areaIndex (5,7,8),true,(67327/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,9, true⟩,[339, 15, 29, 60, 40, 337],⟨areaIndex (0,7,9),false,(28337/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,5,9, true⟩,[340, 16, 30, 61, 43, 39, 330],⟨areaIndex (5,7,9),false,(229919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,1,2, true⟩,[20, 27, 65, 62, 9, 68],⟨areaIndex (1,2,7),false,(494813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[70, 27, 33, 66, 380, 36, 54],⟨areaIndex (4,5,7),true,(47059/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[9, 32, 24, 30, 9],⟨areaIndex (2,3,7),false,(381711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[10, 33, 25, 31, 13, 8],⟨areaIndex (2,4,7),false,(244571/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[11, 34, 26, 32, 8, 10],⟨areaIndex (3,4,7),false,(90771/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(90771/250000)⟩, ⟨areaIndex (2,4,7),false,(244571/500000)⟩, ⟨areaIndex (2,3,7),false,(381711/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(47059/200000)⟩, ⟨areaIndex (1,2,7),false,(494813/1000000)⟩, ⟨areaIndex (5,7,9),false,(229919/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(28337/100000)⟩, ⟨areaIndex (5,7,8),true,(67327/500000)⟩, ⟨areaIndex (2,7,9),true,(100657/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(134537/500000)⟩, ⟨areaIndex (2,4,5),false,(856623/1000000)⟩, ⟨areaIndex (3,4,5),false,(50703/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 3, 27, 22, 367, 358, 19],⟨areaIndex (3,7,9),true,(245287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,9, true⟩,[2, 353, 33, 365, 48, 345, 7],⟨areaIndex (0,8,9),false,(579987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,1,2, true⟩,[3, 354, 34, 366, 345, 6],⟨areaIndex (1,2,8),false,(574361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[4, 355, 35, 367, 62, 6],⟨areaIndex (4,5,8),true,(91853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,5,9, true⟩,[5, 356, 36, 368, 49, 340, 9],⟨areaIndex (5,8,9),false,(3417/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[16, 1, 362, 364, 391, 41, 387],⟨areaIndex (0,7,8),true,(116111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[6, 358, 361, 365, 44, 390, 388],⟨areaIndex (0,5,8),true,(49413/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,9, false⟩,[7, 359, 362, 366, 365, 71],⟨areaIndex (4,8,9),false,(115601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[344, 357, 26, 11, 34, 58, 55],⟨areaIndex (0,2,7),true,(164843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[345, 358, 27, 12, 19, 53],⟨areaIndex (2,4,7),false,(487493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[346, 359, 28, 13, 346],⟨areaIndex (4,5,7),false,(380107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[347, 360, 29, 14, 347],⟨areaIndex (4,7,9),false,(516383/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(516383/1000000)⟩, ⟨areaIndex (4,5,7),false,(380107/1000000)⟩, ⟨areaIndex (2,4,7),false,(487493/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(164843/1000000)⟩, ⟨areaIndex (4,8,9),false,(115601/500000)⟩, ⟨areaIndex (0,5,8),true,(49413/500000)⟩,
   ⟨areaIndex (0,7,8),true,(116111/1000000)⟩, ⟨areaIndex (5,8,9),false,(3417/6250)⟩, ⟨areaIndex (4,5,8),true,(91853/500000)⟩,
   ⟨areaIndex (1,2,8),false,(574361/1000000)⟩, ⟨areaIndex (0,8,9),false,(579987/1000000)⟩, ⟨areaIndex (3,7,9),true,(245287/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[348, 29, 41, 8, 67, 25, 388],⟨areaIndex (1,2,8),true,(126091/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[8, 44, 362, 20, 406, 70, 29],⟨areaIndex (0,1,7),true,(75569/500000)⟩⟩,
   .support 87 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1385329/1000000)⟩ [16, 18] ⟨areaIndex (1,2,3),false,(37113/62500)⟩, .regular ⟨.polynomial 43,[367, 22],⟨areaIndex (2,4,5),true,(91813/125000)⟩⟩,
   .regular ⟨.polynomial 44,[368, 23],⟨areaIndex (4,5,9),true,(91813/125000)⟩⟩, .regular ⟨.polynomial 45,[3, 53, 390],⟨areaIndex (0,1,4),true,(23157/50000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 12, 388],⟨areaIndex (0,1,8),true,(360249/1000000)⟩⟩, .regular ⟨.polynomial 95,[10, 405, 52],⟨areaIndex (0,2,3),true,(498007/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 56, 42],⟨areaIndex (0,2,4),true,(736713/1000000)⟩⟩, .regular ⟨.polynomial 96,[407, 58, 20],⟨areaIndex (0,3,9),true,(471281/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[58, 59, 40],⟨areaIndex (0,4,9),true,(723567/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 395, 387],⟨areaIndex (1,2,4),true,(219091/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(219091/500000)⟩, ⟨areaIndex (0,4,9),true,(723567/1000000)⟩, ⟨areaIndex (0,3,9),true,(471281/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(736713/1000000)⟩, ⟨areaIndex (0,2,3),true,(498007/1000000)⟩, ⟨areaIndex (0,1,8),true,(360249/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(23157/50000)⟩, ⟨areaIndex (4,5,9),true,(91813/125000)⟩, ⟨areaIndex (2,4,5),true,(91813/125000)⟩,
   ⟨areaIndex (1,2,3),false,(37113/62500)⟩, ⟨areaIndex (0,1,7),true,(75569/500000)⟩, ⟨areaIndex (1,2,8),true,(126091/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 49,[383, 381, 20],⟨areaIndex (3,4,5),true,(184853/500000)⟩⟩, .regular ⟨.polynomial 50,[60, 24, 374],⟨areaIndex (3,5,9),true,(29701/62500)⟩⟩,
   .regular ⟨.polynomial 88,[421, 410, 419, 5, 373],⟨areaIndex (0,2,5),true,(95467/1000000)⟩⟩, .regular ⟨.polynomial 51,[420, 4, 43, 411, 374],⟨areaIndex (0,5,9),true,(25097/250000)⟩⟩,
   .regular ⟨.polynomial 4,[423, 72, 7, 404, 371],⟨areaIndex (0,2,9),true,(13/125)⟩⟩, .regular ⟨.polynomial 89,[5, 396, 405, 44, 70],⟨areaIndex (1,2,3),true,(135981/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[43, 74, 406, 14, 373],⟨areaIndex (2,5,9),true,(27373/250000)⟩⟩, .regular ⟨.polynomial 53,[46, 0, 398, 15, 43],⟨areaIndex (2,4,9),true,(26479/200000)⟩⟩,
   .regular ⟨.polynomial 98,[2, 6, 407, 399, 44],⟨areaIndex (1,3,9),true,(162809/1000000)⟩⟩, .regular ⟨.polynomial 74,[12, 385, 69, 397, 23],⟨areaIndex (0,4,8),true,(182323/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[43, 22, 56, 392, 394],⟨areaIndex (2,4,9),false,(380389/1000000)⟩⟩, .regular ⟨.polynomial 56,[19, 387, 399, 38, 25],⟨areaIndex (4,5,8),true,(18501/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(18501/100000)⟩, ⟨areaIndex (2,4,9),false,(380389/1000000)⟩, ⟨areaIndex (0,4,8),true,(182323/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(162809/1000000)⟩, ⟨areaIndex (2,4,9),true,(26479/200000)⟩, ⟨areaIndex (2,5,9),true,(27373/250000)⟩,
   ⟨areaIndex (1,2,3),true,(135981/1000000)⟩, ⟨areaIndex (0,2,9),true,(13/125)⟩, ⟨areaIndex (0,5,9),true,(25097/250000)⟩,
   ⟨areaIndex (0,2,5),true,(95467/1000000)⟩, ⟨areaIndex (3,5,9),true,(29701/62500)⟩, ⟨areaIndex (3,4,5),true,(184853/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 57,[400, 19, 4, 0, 46],⟨areaIndex (4,8,9),true,(6771/62500)⟩⟩, .regular ⟨.polynomial 82,[421, 72, 419, 12, 26],⟨areaIndex (0,3,5),true,(123957/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[74, 387, 420, 56, 27],⟨areaIndex (0,7,9),true,(72247/500000)⟩⟩, .regular ⟨.polynomial 60,[54, 421, 14, 30, 23, 425, 51],⟨areaIndex (0,4,7),true,(56179/250000)⟩⟩,
   .regular ⟨.polynomial 99,[389, 6, 58, 33, 23, 34, 38],⟨areaIndex (4,5,7),true,(239593/1000000)⟩⟩, .regular ⟨.polynomial 100,[65, 2, 401, 57, 414, 19, 385],⟨areaIndex (1,3,7),true,(30379/200000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 64, 424, 57, 428, 26, 388],⟨areaIndex (3,5,7),true,(142373/1000000)⟩⟩, .regular ⟨.polynomial 101,[5, 407, 400, 22, 36, 58, 53],⟨areaIndex (0,3,8),true,(5499/50000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 52, 18, 66, 402, 71, 380],⟨areaIndex (2,3,7),true,(127669/500000)⟩⟩, .regular ⟨.polynomial 102,[21, 19, 13, 420, 421, 20, 57],⟨areaIndex (1,4,9),true,(14661/31250)⟩⟩,
   .regular ⟨.polynomial 18,[68, 403, 398, 69, 410, 3, 57],⟨areaIndex (2,7,8),true,(90629/500000)⟩⟩, .regular ⟨.polynomial 19,[399, 21, 10, 4, 65, 404, 58],⟨areaIndex (7,8,9),true,(185739/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(185739/1000000)⟩, ⟨areaIndex (2,7,8),true,(90629/500000)⟩, ⟨areaIndex (1,4,9),true,(14661/31250)⟩,
   ⟨areaIndex (2,3,7),true,(127669/500000)⟩, ⟨areaIndex (0,3,8),true,(5499/50000)⟩, ⟨areaIndex (3,5,7),true,(142373/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(30379/200000)⟩, ⟨areaIndex (4,5,7),true,(239593/1000000)⟩, ⟨areaIndex (0,4,7),true,(56179/250000)⟩,
   ⟨areaIndex (0,7,9),true,(72247/500000)⟩, ⟨areaIndex (0,3,5),true,(123957/1000000)⟩, ⟨areaIndex (4,8,9),true,(6771/62500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 103,[28, 400, 434, 412, 39, 407, 50],⟨areaIndex (0,4,8),true,(36831/200000)⟩⟩, .regular ⟨.polynomial 92,[416, 421, 16, 413, 425, 408, 41],⟨areaIndex (1,2,3),true,(70153/500000)⟩⟩,
   .regular ⟨.polynomial 93,[24, 414, 19, 409, 417, 14, 62],⟨areaIndex (4,8,9),true,(7051/62500)⟩⟩, .regular ⟨.polynomial 84,[63, 395, 13, 19, 24, 409, 34],⟨areaIndex (0,2,3),false,(725773/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[34, 401, 6, 434, 68, 11, 396],⟨areaIndex (1,5,7),true,(139071/1000000)⟩⟩, .regular ⟨.polynomial 23,[32, 402, 21, 435, 24, 12, 397],⟨areaIndex (2,5,7),true,(30041/250000)⟩⟩,
   .regular ⟨.polynomial 64,[45, 14, 76],⟨areaIndex (0,2,4),true,(742427/1000000)⟩⟩, .regular ⟨.polynomial 79,[401, 6, 419],⟨areaIndex (0,2,8),false,(603511/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[16, 400, 17],⟨areaIndex (4,7,9),false,(255393/500000)⟩⟩, .regular ⟨.polynomial 105,[15, 4, 14],⟨areaIndex (1,3,5),true,(433339/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 4, 15],⟨areaIndex (2,3,5),true,(4143/8000)⟩⟩, .regular ⟨.polynomial 31,[423, 12, 411],⟨areaIndex (2,4,7),true,(183629/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(183629/500000)⟩, ⟨areaIndex (2,3,5),true,(4143/8000)⟩, ⟨areaIndex (1,3,5),true,(433339/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(255393/500000)⟩, ⟨areaIndex (0,2,8),false,(603511/1000000)⟩, ⟨areaIndex (0,2,4),true,(742427/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(30041/250000)⟩, ⟨areaIndex (1,5,7),true,(139071/1000000)⟩, ⟨areaIndex (0,2,3),false,(725773/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(7051/62500)⟩, ⟨areaIndex (1,2,3),true,(70153/500000)⟩, ⟨areaIndex (0,4,8),true,(36831/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 32,[6, 13, 67],⟨areaIndex (2,5,8),true,(109019/250000)⟩⟩, .regular ⟨.polynomial 33,[420, 418, 25],⟨areaIndex (3,4,5),true,(37101/100000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 61, 411],⟨areaIndex (3,5,9),true,(24033/50000)⟩⟩, .regular ⟨.polynomial 35,[415, 12, 15],⟨areaIndex (4,7,9),true,(78311/200000)⟩⟩,
   .regular ⟨.polynomial 36,[71, 413, 16],⟨areaIndex (5,8,9),true,(413393/1000000)⟩⟩, .support 67 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [46, 63] ⟨areaIndex (0,1,9),true,(78003/500000)⟩,
   .support 68 ⟨areaIndex (3,4,7), areaIndex (2,4,7), areaIndex (2,3,4), (1023/1000)⟩ [426, 56] ⟨areaIndex (2,3,4),true,(146047/1000000)⟩, .regular ⟨.polynomial 94,[52],⟨areaIndex (0,1,2),false,(37113/62500)⟩⟩,
   .regular ⟨.polynomial 39,[18],⟨areaIndex (1,2,5),true,(70153/500000)⟩⟩, .regular ⟨.polynomial 40,[7],⟨areaIndex (2,3,5),false,(62899/100000)⟩⟩,
   .regular ⟨.polynomial 40,[11],⟨areaIndex (3,4,5),false,(3857/8000)⟩⟩, .regular ⟨.polynomial 69,[4],⟨areaIndex (2,4,5),false,(853953/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(853953/1000000)⟩, ⟨areaIndex (3,4,5),false,(3857/8000)⟩, ⟨areaIndex (2,3,5),false,(62899/100000)⟩,
   ⟨areaIndex (1,2,5),true,(70153/500000)⟩, ⟨areaIndex (0,1,2),false,(37113/62500)⟩, ⟨areaIndex (2,3,4),true,(146047/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(78003/500000)⟩, ⟨areaIndex (5,8,9),true,(413393/1000000)⟩, ⟨areaIndex (4,7,9),true,(78311/200000)⟩,
   ⟨areaIndex (3,5,9),true,(24033/50000)⟩, ⟨areaIndex (3,4,5),true,(37101/100000)⟩, ⟨areaIndex (2,5,8),true,(109019/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 69,[56],⟨areaIndex (2,3,4),false,(33187/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[420, 446, 33, 59, 44, 449, 41],⟨areaIndex (2,7,9),true,(1588/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[22, 29, 460, 65, 67, 13, 431],⟨areaIndex (5,7,8),true,(139011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[421, 15, 35, 66, 421],⟨areaIndex (0,2,7),false,(72173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,9, true⟩,[422, 16, 36, 67, 47, 420],⟨areaIndex (0,7,9),false,(16371/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,5,9, true⟩,[423, 17, 37, 68, 49, 46, 413],⟨areaIndex (5,7,9),false,(51773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,1,2, true⟩,[22, 31, 72, 69, 10, 75],⟨areaIndex (1,2,7),false,(474253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[77, 31, 40, 73, 463, 43, 62],⟨areaIndex (4,5,7),true,(244349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[10, 37, 26, 35, 10],⟨areaIndex (2,3,7),false,(366453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[11, 38, 27, 36, 14, 9],⟨areaIndex (2,4,7),false,(469617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[12, 39, 28, 37, 9, 11],⟨areaIndex (3,4,7),false,(68197/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 3, 29, 23, 450, 441, 20],⟨areaIndex (3,7,9),true,(6493/25000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(6493/25000)⟩, ⟨areaIndex (3,4,7),false,(68197/200000)⟩, ⟨areaIndex (2,4,7),false,(469617/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(366453/1000000)⟩, ⟨areaIndex (4,5,7),true,(244349/1000000)⟩, ⟨areaIndex (1,2,7),false,(474253/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(51773/250000)⟩, ⟨areaIndex (0,7,9),false,(16371/62500)⟩, ⟨areaIndex (0,2,7),false,(72173/250000)⟩,
   ⟨areaIndex (5,7,8),true,(139011/1000000)⟩, ⟨areaIndex (2,7,9),true,(1588/15625)⟩, ⟨areaIndex (2,3,4),false,(33187/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,0,2, true⟩,[2, 436, 37, 448, 430, 8],⟨areaIndex (0,2,8),false,(294517/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[3, 437, 38, 449, 30, 45],⟨areaIndex (0,4,8),true,(95763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,9, true⟩,[4, 438, 39, 450, 57, 430, 9],⟨areaIndex (0,8,9),false,(112547/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,1,2, true⟩,[5, 439, 40, 451, 430, 8],⟨areaIndex (1,2,8),false,(561949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[6, 440, 41, 452, 72, 8],⟨areaIndex (4,5,8),true,(38769/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,5,9, true⟩,[7, 441, 42, 453, 58, 425, 11],⟨areaIndex (5,8,9),false,(529457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[19, 1, 447, 449, 476, 50, 472],⟨areaIndex (0,7,8),true,(118407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[8, 443, 446, 450, 53, 475, 473],⟨areaIndex (0,5,8),true,(101443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,9, false⟩,[9, 444, 447, 451, 450, 35],⟨areaIndex (4,8,9),false,(206799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[429, 442, 29, 13, 38, 66, 64],⟨areaIndex (0,2,7),true,(84583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[430, 443, 30, 14, 478, 438],⟨areaIndex (0,4,7),false,(33207/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[431, 444, 31, 15, 431],⟨areaIndex (4,5,7),false,(360123/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(360123/1000000)⟩, ⟨areaIndex (0,4,7),false,(33207/100000)⟩, ⟨areaIndex (0,2,7),true,(84583/500000)⟩,
   ⟨areaIndex (4,8,9),false,(206799/1000000)⟩, ⟨areaIndex (0,5,8),true,(101443/1000000)⟩, ⟨areaIndex (0,7,8),true,(118407/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(529457/1000000)⟩, ⟨areaIndex (4,5,8),true,(38769/200000)⟩, ⟨areaIndex (1,2,8),false,(561949/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(112547/200000)⟩, ⟨areaIndex (0,4,8),true,(95763/500000)⟩, ⟨areaIndex (0,2,8),false,(294517/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[432, 31, 45, 7, 72, 27, 472],⟨areaIndex (1,2,8),true,(268253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,1, false⟩,[7, 49, 446, 22, 490, 78, 31],⟨areaIndex (0,1,7),true,(31297/200000)⟩⟩,
   .support 87 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1385329/1000000)⟩ [17, 19] ⟨areaIndex (1,2,3),false,(69651/125000)⟩, .regular ⟨.polynomial 43,[451, 24],⟨areaIndex (2,4,5),true,(738861/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[452, 25],⟨areaIndex (4,5,9),true,(738861/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 61, 41],⟨areaIndex (0,2,4),true,(38057/50000)⟩⟩,
   .regular ⟨.polynomial 48,[58, 16, 461],⟨areaIndex (0,3,4),true,(197253/500000)⟩⟩, .regular ⟨.polynomial 97,[63, 64, 39],⟨areaIndex (0,4,9),true,(152153/200000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 476, 468],⟨areaIndex (1,2,4),true,(454253/1000000)⟩⟩, .regular ⟨.polynomial 49,[464, 462, 16],⟨areaIndex (3,4,5),true,(75969/200000)⟩⟩,
   .regular ⟨.polynomial 50,[63, 22, 455],⟨areaIndex (3,5,9),true,(495093/1000000)⟩⟩, .regular ⟨.polynomial 88,[502, 491, 500, 5, 454],⟨areaIndex (0,2,5),true,(98277/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(98277/1000000)⟩, ⟨areaIndex (3,5,9),true,(495093/1000000)⟩, ⟨areaIndex (3,4,5),true,(75969/200000)⟩,
   ⟨areaIndex (1,2,4),true,(454253/1000000)⟩, ⟨areaIndex (0,4,9),true,(152153/200000)⟩, ⟨areaIndex (0,3,4),true,(197253/500000)⟩,
   ⟨areaIndex (0,2,4),true,(38057/50000)⟩, ⟨areaIndex (4,5,9),true,(738861/1000000)⟩, ⟨areaIndex (2,4,5),true,(738861/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(69651/125000)⟩, ⟨areaIndex (0,1,7),true,(31297/200000)⟩, ⟨areaIndex (1,2,8),true,(268253/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 52,[5, 490, 494, 492, 13],⟨areaIndex (0,3,5),true,(136531/1000000)⟩⟩, .regular ⟨.polynomial 89,[4, 476, 485, 42, 74],⟨areaIndex (1,2,3),true,(29353/200000)⟩⟩,
   .regular ⟨.polynomial 5,[41, 78, 486, 10, 453],⟨areaIndex (2,5,9),true,(28159/250000)⟩⟩, .regular ⟨.polynomial 53,[44, 0, 478, 11, 41],⟨areaIndex (2,4,9),true,(67699/500000)⟩⟩,
   .regular ⟨.polynomial 98,[2, 5, 54, 479, 42],⟨areaIndex (1,3,9),true,(89797/500000)⟩⟩, .regular ⟨.polynomial 74,[11, 465, 73, 477, 31],⟨areaIndex (0,4,8),true,(6101/31250)⟩⟩,
   .regular ⟨.polynomial 106,[74, 60, 496, 54, 18],⟨areaIndex (0,2,7),true,(5307/31250)⟩⟩, .regular ⟨.polynomial 91,[75, 464, 497, 51, 19],⟨areaIndex (0,7,9),true,(39787/250000)⟩⟩,
   .regular ⟨.polynomial 107,[50, 4, 12, 492, 456],⟨areaIndex (0,2,9),true,(27133/250000)⟩⟩, .regular ⟨.polynomial 60,[50, 499, 11, 2, 17, 503, 47],⟨areaIndex (0,4,7),true,(46679/200000)⟩⟩,
   .regular ⟨.polynomial 99,[467, 4, 54, 26, 17, 27, 31],⟨areaIndex (4,5,7),true,(51663/200000)⟩⟩, .regular ⟨.polynomial 15,[10, 59, 501, 52, 505, 19, 465],⟨areaIndex (3,5,7),true,(9399/62500)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(9399/62500)⟩, ⟨areaIndex (4,5,7),true,(51663/200000)⟩, ⟨areaIndex (0,4,7),true,(46679/200000)⟩,
   ⟨areaIndex (0,2,9),true,(27133/250000)⟩, ⟨areaIndex (0,7,9),true,(39787/250000)⟩, ⟨areaIndex (0,2,7),true,(5307/31250)⟩,
   ⟨areaIndex (0,4,8),true,(6101/31250)⟩, ⟨areaIndex (1,3,9),true,(89797/500000)⟩, ⟨areaIndex (2,4,9),true,(67699/500000)⟩,
   ⟨areaIndex (2,5,9),true,(28159/250000)⟩, ⟨areaIndex (1,2,3),true,(29353/200000)⟩, ⟨areaIndex (0,3,5),true,(136531/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 62,[14, 46, 13, 60, 478, 66, 456],⟨areaIndex (2,3,7),true,(54839/200000)⟩⟩, .regular ⟨.polynomial 18,[61, 478, 473, 62, 485, 1, 50],⟨areaIndex (2,7,8),true,(199747/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[474, 15, 71, 2, 58, 479, 51],⟨areaIndex (7,8,9),true,(10311/50000)⟩⟩, .regular ⟨.polynomial 92,[490, 495, 10, 487, 499, 482, 30],⟨areaIndex (1,2,3),true,(41103/250000)⟩⟩,
   .regular ⟨.polynomial 108,[65, 476, 4, 488, 70, 483, 43],⟨areaIndex (4,5,8),true,(200089/1000000)⟩⟩, .regular ⟨.polynomial 93,[18, 489, 14, 484, 492, 0, 55],⟨areaIndex (4,8,9),true,(1493/12500)⟩⟩,
   .regular ⟨.polynomial 84,[56, 470, 17, 14, 18, 484, 25],⟨areaIndex (0,2,3),false,(711749/1000000)⟩⟩, .regular ⟨.polynomial 23,[25, 476, 15, 509, 10, 8, 471],⟨areaIndex (2,5,7),true,(63303/500000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 10, 68],⟨areaIndex (0,2,4),true,(770477/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 1, 9],⟨areaIndex (2,3,5),true,(110237/200000)⟩⟩,
   .regular ⟨.polynomial 109,[70, 2, 11],⟨areaIndex (2,4,5),true,(752179/1000000)⟩⟩, .regular ⟨.polynomial 109,[59, 3, 12],⟨areaIndex (2,4,7),false,(58629/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(58629/125000)⟩, ⟨areaIndex (2,4,5),true,(752179/1000000)⟩, ⟨areaIndex (2,3,5),true,(110237/200000)⟩,
   ⟨areaIndex (0,2,4),true,(770477/1000000)⟩, ⟨areaIndex (2,5,7),true,(63303/500000)⟩, ⟨areaIndex (0,2,3),false,(711749/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(1493/12500)⟩, ⟨areaIndex (4,5,8),true,(200089/1000000)⟩, ⟨areaIndex (1,2,3),true,(41103/250000)⟩,
   ⟨areaIndex (7,8,9),true,(10311/50000)⟩, ⟨areaIndex (2,7,8),true,(199747/1000000)⟩, ⟨areaIndex (2,3,7),true,(54839/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 31,[496, 10, 484],⟨areaIndex (2,4,7),true,(385747/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 11, 58],⟨areaIndex (2,5,8),true,(116341/250000)⟩⟩,
   .regular ⟨.polynomial 33,[493, 491, 9],⟨areaIndex (3,4,5),true,(386089/1000000)⟩⟩, .regular ⟨.polynomial 34,[15, 51, 484],⟨areaIndex (3,5,9),true,(7861/15625)⟩⟩,
   .regular ⟨.polynomial 35,[488, 10, 13],⟨areaIndex (4,7,9),true,(20933/50000)⟩⟩, .support 68 ⟨areaIndex (3,4,7), areaIndex (2,4,7), areaIndex (2,3,4), (1023/1000)⟩ [497, 5] ⟨areaIndex (2,3,4),true,(75541/500000)⟩,
   .regular ⟨.polynomial 94,[39],⟨areaIndex (0,1,2),false,(69651/125000)⟩⟩, .regular ⟨.polynomial 39,[15],⟨areaIndex (1,2,5),true,(41103/250000)⟩⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (2,3,5),false,(613911/1000000)⟩⟩, .regular ⟨.polynomial 40,[11],⟨areaIndex (3,4,5),false,(89763/200000)⟩⟩,
   .regular ⟨.polynomial 69,[4],⟨areaIndex (2,4,5),false,(424459/500000)⟩⟩, .regular ⟨.polynomial 69,[12],⟨areaIndex (2,3,4),false,(247821/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(247821/1000000)⟩, ⟨areaIndex (2,4,5),false,(424459/500000)⟩, ⟨areaIndex (3,4,5),false,(89763/200000)⟩,
   ⟨areaIndex (2,3,5),false,(613911/1000000)⟩, ⟨areaIndex (1,2,5),true,(41103/250000)⟩, ⟨areaIndex (0,1,2),false,(69651/125000)⟩,
   ⟨areaIndex (2,3,4),true,(75541/500000)⟩, ⟨areaIndex (4,7,9),true,(20933/50000)⟩, ⟨areaIndex (3,5,9),true,(7861/15625)⟩,
   ⟨areaIndex (3,4,5),true,(386089/1000000)⟩, ⟨areaIndex (2,5,8),true,(116341/250000)⟩, ⟨areaIndex (2,4,7),true,(385747/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[491, 517, 26, 46, 27, 520, 32],⟨areaIndex (2,7,9),true,(20599/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[18, 24, 531, 30, 53, 11, 502],⟨areaIndex (5,7,8),true,(144907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,1,2, true⟩,[61, 24, 55, 31, 7, 58],⟨areaIndex (1,2,7),false,(447379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,9, true⟩,[491, 10, 31, 29, 491],⟨areaIndex (0,7,9),false,(227941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[7, 28, 20, 27, 7],⟨areaIndex (2,3,7),false,(336921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[8, 29, 21, 28, 11, 6],⟨areaIndex (2,4,7),false,(217369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[9, 30, 22, 29, 6, 8],⟨areaIndex (3,4,7),false,(307021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[10, 31, 23, 30, 20, 16],⟨areaIndex (4,5,7),true,(65969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 0, 24, 19, 519, 510, 16],⟨areaIndex (3,7,9),true,(5587/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 1, 25, 20, 10],⟨areaIndex (4,5,7),false,(67313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, true⟩,[11, 2, 26, 21, 43, 490],⟨areaIndex (5,7,9),false,(163289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,9, true⟩,[5, 507, 33, 519, 38, 499, 7],⟨areaIndex (0,8,9),false,(6613/12500)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(6613/12500)⟩, ⟨areaIndex (5,7,9),false,(163289/1000000)⟩, ⟨areaIndex (4,5,7),false,(67313/200000)⟩,
   ⟨areaIndex (3,7,9),true,(5587/20000)⟩, ⟨areaIndex (4,5,7),true,(65969/250000)⟩, ⟨areaIndex (3,4,7),false,(307021/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(217369/500000)⟩, ⟨areaIndex (2,3,7),false,(336921/1000000)⟩, ⟨areaIndex (0,7,9),false,(227941/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(447379/1000000)⟩, ⟨areaIndex (5,7,8),true,(144907/1000000)⟩, ⟨areaIndex (2,7,9),true,(20599/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[6, 508, 34, 520, 25, 4],⟨areaIndex (4,5,8),true,(54339/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,5,7, true⟩,[7, 509, 35, 521, 29, 3],⟨areaIndex (5,7,8),false,(41371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,5,9, true⟩,[8, 510, 36, 522, 47, 494, 3],⟨areaIndex (5,8,9),false,(123531/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[17, 2, 516, 518, 545, 41, 541],⟨areaIndex (0,7,8),true,(122091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, true⟩,[9, 512, 515, 519, 16, 11],⟨areaIndex (2,3,8),false,(1663/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,7, true⟩,[10, 513, 516, 520, 40, 28],⟨areaIndex (2,7,8),true,(199903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,7,9, false⟩,[11, 514, 517, 521, 9, 25],⟨areaIndex (7,8,9),true,(105717/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[499, 512, 26, 11, 34, 55, 46],⟨areaIndex (0,2,7),true,(17549/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[500, 513, 27, 12, 548, 508],⟨areaIndex (0,4,7),false,(18803/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[501, 514, 28, 13, 501],⟨areaIndex (4,5,7),false,(166509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,2,3, true⟩,[7, 3, 515, 20, 25, 5, 533],⟨areaIndex (2,3,7),false,(165091/500000)⟩⟩, .support 87 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1385329/1000000)⟩ [0, 20] ⟨areaIndex (1,2,3),false,(487671/1000000)⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(487671/1000000)⟩, ⟨areaIndex (2,3,7),false,(165091/500000)⟩, ⟨areaIndex (4,5,7),false,(166509/500000)⟩,
   ⟨areaIndex (0,4,7),false,(18803/62500)⟩, ⟨areaIndex (0,2,7),true,(17549/100000)⟩, ⟨areaIndex (7,8,9),true,(105717/500000)⟩,
   ⟨areaIndex (2,7,8),true,(199903/1000000)⟩, ⟨areaIndex (2,3,8),false,(1663/8000)⟩, ⟨areaIndex (0,7,8),true,(122091/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(123531/250000)⟩, ⟨areaIndex (5,7,8),false,(41371/250000)⟩, ⟨areaIndex (4,5,8),true,(54339/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 110,[12, 8, 5],⟨areaIndex (0,7,9),false,(39103/200000)⟩⟩, .regular ⟨.polynomial 111,[36, 41, 17],⟨areaIndex (2,4,5),true,(776229/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[534, 8, 522],⟨areaIndex (2,4,7),true,(385903/1000000)⟩⟩, .regular ⟨.polynomial 49,[530, 528, 14],⟨areaIndex (3,4,5),true,(100839/250000)⟩⟩,
   .regular ⟨.polynomial 113,[32, 539, 548, 42, 4],⟨areaIndex (2,5,9),true,(68233/500000)⟩⟩, .regular ⟨.polynomial 114,[3, 53, 45, 1, 32],⟨areaIndex (4,5,7),true,(273329/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 523, 1, 0, 510],⟨areaIndex (2,5,7),true,(64811/500000)⟩⟩, .regular ⟨.polynomial 115,[11, 535, 561, 4, 8],⟨areaIndex (0,4,7),true,(256981/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[11, 9, 562, 5, 536],⟨areaIndex (0,2,7),false,(56851/250000)⟩⟩, .regular ⟨.polynomial 106,[1, 2, 559, 6, 11],⟨areaIndex (0,2,7),true,(103897/500000)⟩⟩,
   .regular ⟨.polynomial 116,[0, 530, 18, 7, 13],⟨areaIndex (2,7,8),true,(110421/500000)⟩⟩, .regular ⟨.polynomial 117,[561, 0, 19, 4, 21],⟨areaIndex (0,2,7),true,(219743/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(219743/1000000)⟩, ⟨areaIndex (2,7,8),true,(110421/500000)⟩, ⟨areaIndex (0,2,7),true,(103897/500000)⟩,
   ⟨areaIndex (0,2,7),false,(56851/250000)⟩, ⟨areaIndex (0,4,7),true,(256981/1000000)⟩, ⟨areaIndex (2,5,7),true,(64811/500000)⟩,
   ⟨areaIndex (4,5,7),true,(273329/1000000)⟩, ⟨areaIndex (2,5,9),true,(68233/500000)⟩, ⟨areaIndex (3,4,5),true,(100839/250000)⟩,
   ⟨areaIndex (2,4,7),true,(385903/1000000)⟩, ⟨areaIndex (2,4,5),true,(776229/1000000)⟩, ⟨areaIndex (0,7,9),false,(39103/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 117,[3, 22, 562, 1, 20],⟨areaIndex (2,5,7),false,(70003/500000)⟩⟩, .regular ⟨.polynomial 118,[1, 530, 563, 36, 0],⟨areaIndex (0,7,9),true,(214381/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(214381/1000000)⟩, ⟨areaIndex (2,5,7),false,(70003/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  exact false_of_endpoints (l := 0) (u := 13)
    (index := areaIndex (0,7,9)) (low := (214381/1000000))
    (high := (39103/200000)) hb44
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmmpmmStage0
