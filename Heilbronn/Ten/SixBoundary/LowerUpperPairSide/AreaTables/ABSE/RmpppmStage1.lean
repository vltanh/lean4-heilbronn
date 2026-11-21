module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((19953/50000),(7689/10000)), ((154757/1000000),(201211/500000)), ((118809/200000),(4403/5000)), ((64171/100000),(907/1000)), ((118809/200000),(4403/5000)), ((64171/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((202237/1000000),(297933/500000)), ((228699/1000000),(75207/125000)), ((22263/40000),(787657/1000000)), ((64987/200000),(5697/10000)), ((74949/100000),(1)), ((128109/1000000),(121691/250000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(34755736019/50000000000)⟩, ⟨areaIndex (2,4,5),false,(4403/5000)⟩, ⟨areaIndex (1,4,5),false,(4403/5000)⟩,
   ⟨areaIndex (1,2,9),false,(88328560513/250000000000)⟩, ⟨areaIndex (1,2,4),false,(725843/1000000)⟩, ⟨areaIndex (1,2,3),false,(658339601/1000000000)⟩,
   ⟨areaIndex (0,2,8),false,(4872957033/10000000000)⟩, ⟨areaIndex (0,2,4),false,(4403/5000)⟩, ⟨areaIndex (0,2,3),false,(44525543/50000000)⟩,
   ⟨areaIndex (0,1,8),false,(5748018729/10000000000)⟩, ⟨areaIndex (0,1,4),false,(3850465321/5000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(597/5000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(64171/100000)⟩, ⟨areaIndex (1,3,4),true,(81935277/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(5474457/50000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(8732235721/20000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (34755736019/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (4403/5000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (4403/5000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (88328560513/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (725843/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (658339601/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (4872957033/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (4403/5000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (44525543/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (5748018729/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (3850465321/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (597/5000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (64171/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (81935277/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (5474457/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (8732235721/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 2 1 3 4 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 2 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 3 0 1 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 1 3 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 0 2 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 0 2 4 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 0 2 4 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,7,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,3,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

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

def terms22 : SignedPoly := [((1),[(1,2,7),(1,2,9)]), ((-20164/15625),[(1,2,7)]), ((-20164/15625),[(1,7,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 7) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,3,7) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 7) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,1,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,2,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,2,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,3,9) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,3,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,5,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,7,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 4 0 1 8 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 5 0 1 7 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 5 1 3 4 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 1 3 7 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 9 0 1 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,1,7,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,2,3,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,2,4,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,1,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,5,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 4 0 1 3 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,3,9) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 5 0 3 7 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,1,3,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 8 1 2 5 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,3,8,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,3,8,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def terms59 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   clause59_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 43, 24],⟨areaIndex (0,4,7),false,(2543/5000)⟩⟩, .regular ⟨.polynomial 1,[2, 24, 22],⟨areaIndex (4,5,8),false,(2543/5000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 41, 51, 46, 12],⟨areaIndex (0,2,5),true,(95041/1000000)⟩⟩, .regular ⟨.polynomial 3,[48, 26, 45, 31, 10],⟨areaIndex (2,3,8),true,(55561/500000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 26, 1, 28, 5],⟨areaIndex (0,2,7),true,(25851/250000)⟩⟩, .regular ⟨.polynomial 5,[0, 18, 42, 29, 4],⟨areaIndex (2,7,9),true,(5387/50000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 48, 23, 57, 37, 50, 14],⟨areaIndex (1,4,8),true,(133531/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 38, 30, 57, 49, 41, 12],⟨areaIndex (0,4,8),true,(114581/500000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 39, 29, 42, 31, 41, 13],⟨areaIndex (4,5,8),true,(51627/200000)⟩⟩, .regular ⟨.polynomial 8,[34, 40, 30, 43, 32, 42, 7],⟨areaIndex (1,2,3),true,(167067/500000)⟩⟩,
   .regular ⟨.polynomial 9,[57, 36, 46, 0, 56, 6, 18],⟨areaIndex (1,8,9),true,(98847/1000000)⟩⟩, .regular ⟨.polynomial 10,[44, 34, 41, 39, 42, 36, 15],⟨areaIndex (3,5,8),true,(43407/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(43407/200000)⟩, ⟨areaIndex (1,8,9),true,(98847/1000000)⟩, ⟨areaIndex (1,2,3),true,(167067/500000)⟩,
   ⟨areaIndex (4,5,8),true,(51627/200000)⟩, ⟨areaIndex (0,4,8),true,(114581/500000)⟩, ⟨areaIndex (1,4,8),true,(133531/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(5387/50000)⟩, ⟨areaIndex (0,2,7),true,(25851/250000)⟩, ⟨areaIndex (2,3,8),true,(55561/500000)⟩,
   ⟨areaIndex (0,2,5),true,(95041/1000000)⟩, ⟨areaIndex (4,5,8),false,(2543/5000)⟩, ⟨areaIndex (0,4,7),false,(2543/5000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[40, 50, 53, 32, 56, 27, 20],⟨areaIndex (4,7,8),true,(96381/1000000)⟩⟩, .regular ⟨.polynomial 12,[38, 51, 52, 33, 10, 0, 20],⟨areaIndex (5,7,8),true,(93517/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[39, 51, 53, 8, 11, 27, 21],⟨areaIndex (5,7,9),true,(114783/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 53, 35],⟨areaIndex (0,2,8),true,(72351/250000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 53, 10],⟨areaIndex (0,2,9),true,(19009/62500)⟩⟩, .regular ⟨.polynomial 16,[13, 37, 32],⟨areaIndex (2,3,7),true,(148561/500000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 41, 9],⟨areaIndex (2,5,8),false,(105893/200000)⟩⟩, .regular ⟨.polynomial 18,[42, 39, 6],⟨areaIndex (2,4,7),true,(282381/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[42, 40, 6],⟨areaIndex (2,5,8),true,(279517/1000000)⟩⟩, .regular ⟨.polynomial 20,[11],⟨areaIndex (1,2,5),true,(167067/500000)⟩⟩,
   .regular ⟨.polynomial 21,[40],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[32, 52, 61, 71, 6, 58, 42],⟨areaIndex (2,7,9),true,(63581/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(63581/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(167067/500000)⟩,
   ⟨areaIndex (2,5,8),true,(279517/1000000)⟩, ⟨areaIndex (2,4,7),true,(282381/1000000)⟩, ⟨areaIndex (2,5,8),false,(105893/200000)⟩,
   ⟨areaIndex (2,3,7),true,(148561/500000)⟩, ⟨areaIndex (0,2,9),true,(19009/62500)⟩, ⟨areaIndex (0,2,8),true,(72351/250000)⟩,
   ⟨areaIndex (5,7,9),true,(114783/1000000)⟩, ⟨areaIndex (5,7,8),true,(93517/1000000)⟩, ⟨areaIndex (4,7,8),true,(96381/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[31, 47, 16, 8, 69, 52],⟨areaIndex (2,3,8),true,(112533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[31, 45, 63, 20, 65, 52, 13],⟨areaIndex (3,5,7),true,(11701/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[32, 46, 64, 21, 65, 51, 17],⟨areaIndex (4,5,7),true,(242741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[4, 1, 49, 9, 78, 77, 76],⟨areaIndex (0,1,7),true,(16029/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[5, 2, 50, 10, 18, 6],⟨areaIndex (1,2,7),true,(71859/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[6, 17, 8, 4, 19, 7],⟨areaIndex (1,2,8),true,(144429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[31, 3, 52, 10, 74, 27],⟨areaIndex (0,2,7),true,(103769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[32, 4, 53, 11, 39, 72, 71],⟨areaIndex (0,3,7),false,(5869/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[33, 5, 54, 12, 33],⟨areaIndex (2,4,7),false,(544859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[0, 20, 53, 56, 59, 49, 47],⟨areaIndex (3,8,9),true,(124747/1000000)⟩⟩,
   .support 22 ⟨areaIndex (1,2,7), areaIndex (1,2,9), areaIndex (1,7,9), (20164/15625)⟩ [5, 37] ⟨areaIndex (1,7,9),true,(10437/100000)⟩, .regular ⟨.polynomial 23,[73, 22],⟨areaIndex (0,2,4),true,(696231/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(696231/1000000)⟩, ⟨areaIndex (1,7,9),true,(10437/100000)⟩, ⟨areaIndex (3,8,9),true,(124747/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(544859/1000000)⟩, ⟨areaIndex (0,3,7),false,(5869/12500)⟩, ⟨areaIndex (0,2,7),true,(103769/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(144429/1000000)⟩, ⟨areaIndex (1,2,7),true,(71859/500000)⟩, ⟨areaIndex (0,1,7),true,(16029/125000)⟩,
   ⟨areaIndex (4,5,7),true,(242741/1000000)⟩, ⟨areaIndex (3,5,7),true,(11701/50000)⟩, ⟨areaIndex (2,3,8),true,(112533/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[23, 22],⟨areaIndex (2,4,5),true,(174187/250000)⟩⟩, .regular ⟨.polynomial 25,[9, 75, 66],⟨areaIndex (0,1,8),true,(39279/125000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 75, 3],⟨areaIndex (0,1,9),true,(162801/500000)⟩⟩, .regular ⟨.polynomial 27,[8, 77, 59],⟨areaIndex (0,2,8),true,(289769/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 77, 16],⟨areaIndex (0,2,9),true,(323931/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 34, 64],⟨areaIndex (1,2,4),true,(4637/12500)⟩⟩,
   .regular ⟨.polynomial 30,[73, 31, 8],⟨areaIndex (1,3,9),true,(158297/500000)⟩⟩, .regular ⟨.polynomial 31,[18, 63, 58],⟨areaIndex (2,3,7),true,(298533/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[66, 20, 29],⟨areaIndex (2,5,9),true,(66989/200000)⟩⟩, .regular ⟨.polynomial 33,[60, 11, 57],⟨areaIndex (3,7,9),true,(310747/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[97, 85, 95, 10, 56],⟨areaIndex (0,2,5),true,(95311/1000000)⟩⟩, .regular ⟨.polynomial 3,[92, 70, 7, 75, 54],⟨areaIndex (2,3,8),true,(56291/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(56291/500000)⟩, ⟨areaIndex (0,2,5),true,(95311/1000000)⟩, ⟨areaIndex (3,7,9),true,(310747/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(66989/200000)⟩, ⟨areaIndex (2,3,7),true,(298533/1000000)⟩, ⟨areaIndex (1,3,9),true,(158297/500000)⟩,
   ⟨areaIndex (1,2,4),true,(4637/12500)⟩, ⟨areaIndex (0,2,9),true,(323931/1000000)⟩, ⟨areaIndex (0,2,8),true,(289769/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(162801/500000)⟩, ⟨areaIndex (0,1,8),true,(39279/125000)⟩, ⟨areaIndex (2,4,5),true,(174187/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[12, 74, 7, 76, 56],⟨areaIndex (2,4,9),true,(116143/1000000)⟩⟩, .regular ⟨.polynomial 4,[13, 71, 2, 29, 50],⟨areaIndex (0,2,7),true,(26023/250000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 29, 28, 73, 51],⟨areaIndex (1,2,8),true,(38259/250000)⟩⟩, .regular ⟨.polynomial 36,[100, 14, 90, 29, 53],⟨areaIndex (0,2,5),true,(108871/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 6, 89, 8, 20],⟨areaIndex (2,7,9),true,(16003/125000)⟩⟩, .regular ⟨.polynomial 7,[17, 84, 76, 103, 13, 87, 58],⟨areaIndex (0,4,8),true,(116079/500000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 85, 33, 88, 77, 87, 59],⟨areaIndex (4,5,8),true,(64663/250000)⟩⟩, .regular ⟨.polynomial 38,[17, 6, 91, 13, 16, 78, 62],⟨areaIndex (1,8,9),true,(1797/15625)⟩⟩,
   .regular ⟨.polynomial 39,[85, 4, 94, 34, 18, 78, 37],⟨areaIndex (0,1,7),true,(133007/1000000)⟩⟩, .regular ⟨.polynomial 40,[91, 36, 74, 35, 88, 20, 34],⟨areaIndex (1,4,8),true,(156203/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[90, 13, 12, 36, 15, 80, 35],⟨areaIndex (1,7,9),true,(181283/1000000)⟩⟩, .regular ⟨.polynomial 11,[87, 97, 100, 79, 23, 74, 67],⟨areaIndex (4,7,8),true,(48307/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(48307/500000)⟩, ⟨areaIndex (1,7,9),true,(181283/1000000)⟩, ⟨areaIndex (1,4,8),true,(156203/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(133007/1000000)⟩, ⟨areaIndex (1,8,9),true,(1797/15625)⟩, ⟨areaIndex (4,5,8),true,(64663/250000)⟩,
   ⟨areaIndex (0,4,8),true,(116079/500000)⟩, ⟨areaIndex (2,7,9),true,(16003/125000)⟩, ⟨areaIndex (0,2,5),true,(108871/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(38259/250000)⟩, ⟨areaIndex (0,2,7),true,(26023/250000)⟩, ⟨areaIndex (2,4,9),true,(116143/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[23, 98, 99, 80, 8, 0, 67],⟨areaIndex (5,7,8),true,(95349/1000000)⟩⟩, .regular ⟨.polynomial 42,[94, 98, 101, 2, 110, 15, 72],⟨areaIndex (5,7,9),true,(31971/250000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 99, 3],⟨areaIndex (0,1,9),true,(40729/100000)⟩⟩, .regular ⟨.polynomial 14,[13, 101, 83],⟨areaIndex (0,2,8),true,(72523/250000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 101, 11],⟨areaIndex (0,2,9),true,(81279/250000)⟩⟩, .regular ⟨.polynomial 44,[14, 96, 17],⟨areaIndex (1,2,3),true,(179309/500000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 8, 89],⟨areaIndex (1,2,4),true,(402239/1000000)⟩⟩, .regular ⟨.polynomial 17,[68, 90, 12],⟨areaIndex (2,5,8),false,(132237/250000)⟩⟩,
   .regular ⟨.polynomial 18,[91, 88, 8],⟨areaIndex (2,4,7),true,(141307/500000)⟩⟩, .regular ⟨.polynomial 19,[91, 89, 8],⟨areaIndex (2,5,8),true,(281349/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(179309/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[80, 100, 109, 14, 6, 106, 90],⟨areaIndex (2,7,9),true,(26111/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(26111/200000)⟩, ⟨areaIndex (1,2,5),true,(179309/500000)⟩, ⟨areaIndex (2,5,8),true,(281349/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(141307/500000)⟩, ⟨areaIndex (2,5,8),false,(132237/250000)⟩, ⟨areaIndex (1,2,4),true,(402239/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(179309/500000)⟩, ⟨areaIndex (0,2,9),true,(81279/250000)⟩, ⟨areaIndex (0,2,8),true,(72523/250000)⟩,
   ⟨areaIndex (0,1,9),true,(40729/100000)⟩, ⟨areaIndex (5,7,9),true,(31971/250000)⟩, ⟨areaIndex (5,7,8),true,(95349/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[79, 95, 18, 8, 117, 100],⟨areaIndex (2,3,8),true,(56313/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[79, 93, 111, 23, 112, 36, 18],⟨areaIndex (4,5,7),true,(24361/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[75, 0, 96, 5, 38, 22],⟨areaIndex (0,2,7),true,(108469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[76, 1, 97, 6, 76],⟨areaIndex (2,4,7),false,(54399/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[77, 2, 98, 7, 53, 94],⟨areaIndex (3,5,7),false,(15947/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[78, 22, 7, 100, 10, 6],⟨areaIndex (1,2,8),true,(166387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[2, 18, 98, 101, 104, 94, 32],⟨areaIndex (3,8,9),true,(5209/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[79, 17, 7, 101, 130, 128, 16],⟨areaIndex (0,1,7),true,(135049/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[118, 20],⟨areaIndex (0,2,4),true,(43529/62500)⟩⟩, .regular ⟨.polynomial 24,[21, 20],⟨areaIndex (2,4,5),true,(698813/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 120, 111],⟨areaIndex (0,1,8),true,(321049/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 120, 24],⟨areaIndex (0,1,9),true,(102333/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(102333/250000)⟩, ⟨areaIndex (0,1,8),true,(321049/1000000)⟩, ⟨areaIndex (2,4,5),true,(698813/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(43529/62500)⟩, ⟨areaIndex (0,1,7),true,(135049/1000000)⟩, ⟨areaIndex (3,8,9),true,(5209/40000)⟩,
   ⟨areaIndex (1,2,8),true,(166387/1000000)⟩, ⟨areaIndex (3,5,7),false,(15947/31250)⟩, ⟨areaIndex (2,4,7),false,(54399/100000)⟩,
   ⟨areaIndex (0,2,7),true,(108469/1000000)⟩, ⟨areaIndex (4,5,7),true,(24361/100000)⟩, ⟨areaIndex (2,3,8),true,(56313/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[9, 122, 104],⟨areaIndex (0,2,8),true,(294469/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 27, 108],⟨areaIndex (1,2,4),true,(41559/100000)⟩⟩,
   .regular ⟨.polynomial 30,[117, 30, 7],⟨areaIndex (1,3,9),true,(338233/1000000)⟩⟩, .regular ⟨.polynomial 31,[14, 107, 102],⟨areaIndex (2,3,7),true,(149313/500000)⟩⟩,
   .regular ⟨.polynomial 32,[110, 16, 26],⟨areaIndex (2,5,9),true,(351439/1000000)⟩⟩, .regular ⟨.polynomial 33,[104, 10, 101],⟨areaIndex (3,7,9),true,(12649/40000)⟩⟩,
   .regular ⟨.polynomial 3,[135, 113, 5, 118, 97],⟨areaIndex (2,3,8),true,(5661/50000)⟩⟩, .regular ⟨.polynomial 4,[10, 113, 39, 22, 92],⟨areaIndex (0,2,7),true,(108493/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 22, 21, 115, 93],⟨areaIndex (1,2,8),true,(170653/1000000)⟩⟩, .regular ⟨.polynomial 46,[121, 4, 119, 11, 70],⟨areaIndex (2,4,9),true,(117917/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[143, 12, 133, 23, 96],⟨areaIndex (0,2,5),true,(4467/40000)⟩⟩, .regular ⟨.polynomial 47,[7, 33, 117, 5, 18],⟨areaIndex (2,7,9),true,(66233/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(66233/500000)⟩, ⟨areaIndex (0,2,5),true,(4467/40000)⟩, ⟨areaIndex (2,4,9),true,(117917/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(170653/1000000)⟩, ⟨areaIndex (0,2,7),true,(108493/1000000)⟩, ⟨areaIndex (2,3,8),true,(5661/50000)⟩,
   ⟨areaIndex (3,7,9),true,(12649/40000)⟩, ⟨areaIndex (2,5,9),true,(351439/1000000)⟩, ⟨areaIndex (2,3,7),true,(149313/500000)⟩,
   ⟨areaIndex (1,3,9),true,(338233/1000000)⟩, ⟨areaIndex (1,2,4),true,(41559/100000)⟩, ⟨areaIndex (0,2,8),true,(294469/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 7,[15, 127, 119, 146, 11, 130, 101],⟨areaIndex (0,4,8),true,(233361/1000000)⟩⟩, .regular ⟨.polynomial 8,[15, 128, 27, 131, 120, 130, 102],⟨areaIndex (4,5,8),true,(1297/5000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 4, 134, 12, 14, 121, 105],⟨areaIndex (1,8,9),true,(13011/100000)⟩⟩, .regular ⟨.polynomial 39,[128, 4, 137, 28, 16, 121, 31],⟨areaIndex (0,1,7),true,(69567/500000)⟩⟩,
   .regular ⟨.polynomial 40,[134, 30, 117, 29, 131, 18, 77],⟨areaIndex (1,4,8),true,(19907/125000)⟩⟩, .regular ⟨.polynomial 41,[133, 12, 11, 30, 14, 123, 78],⟨areaIndex (1,7,9),true,(48937/250000)⟩⟩,
   .regular ⟨.polynomial 11,[130, 140, 143, 122, 21, 117, 110],⟨areaIndex (4,7,8),true,(48319/500000)⟩⟩, .regular ⟨.polynomial 12,[21, 141, 142, 123, 8, 0, 110],⟨areaIndex (5,7,8),true,(47939/500000)⟩⟩,
   .regular ⟨.polynomial 42,[137, 141, 144, 2, 153, 14, 115],⟨areaIndex (5,7,9),true,(65067/500000)⟩⟩, .regular ⟨.polynomial 48,[5, 143, 134],⟨areaIndex (0,1,8),true,(162567/500000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 143, 4],⟨areaIndex (0,1,9),true,(213941/500000)⟩⟩, .regular ⟨.polynomial 14,[15, 145, 127],⟨areaIndex (0,2,8),true,(294493/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(294493/1000000)⟩, ⟨areaIndex (0,1,9),true,(213941/500000)⟩, ⟨areaIndex (0,1,8),true,(162567/500000)⟩,
   ⟨areaIndex (5,7,9),true,(65067/500000)⟩, ⟨areaIndex (5,7,8),true,(47939/500000)⟩, ⟨areaIndex (4,7,8),true,(48319/500000)⟩,
   ⟨areaIndex (1,7,9),true,(48937/250000)⟩, ⟨areaIndex (1,4,8),true,(19907/125000)⟩, ⟨areaIndex (0,1,7),true,(69567/500000)⟩,
   ⟨areaIndex (1,8,9),true,(13011/100000)⟩, ⟨areaIndex (4,5,8),true,(1297/5000)⟩, ⟨areaIndex (0,4,8),true,(233361/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 44,[15, 139, 17],⟨areaIndex (1,2,3),true,(376873/1000000)⟩⟩, .regular ⟨.polynomial 45,[16, 8, 132],⟨areaIndex (1,2,4),true,(422909/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[133, 130, 7],⟨areaIndex (2,4,7),true,(141319/500000)⟩⟩, .regular ⟨.polynomial 19,[133, 131, 7],⟨areaIndex (2,5,8),true,(140939/500000)⟩⟩,
   .regular ⟨.polynomial 49,[134, 16, 7],⟨areaIndex (2,5,9),true,(889/2500)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(376873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[121, 137, 17, 6, 159, 142],⟨areaIndex (2,3,8),true,(113223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[121, 135, 153, 23, 154, 33, 17],⟨areaIndex (4,5,7),true,(122833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[120, 139, 15, 23, 2, 117],⟨areaIndex (2,5,8),false,(526273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[118, 1, 139, 6, 36, 22],⟨areaIndex (0,2,7),true,(27349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[119, 2, 140, 7, 119],⟨areaIndex (2,4,7),false,(270967/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[120, 3, 141, 8, 96, 137],⟨areaIndex (3,5,7),false,(510279/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(510279/1000000)⟩, ⟨areaIndex (2,4,7),false,(270967/500000)⟩, ⟨areaIndex (0,2,7),true,(27349/250000)⟩,
   ⟨areaIndex (2,5,8),false,(526273/1000000)⟩, ⟨areaIndex (4,5,7),true,(122833/500000)⟩, ⟨areaIndex (2,3,8),true,(113223/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(376873/1000000)⟩, ⟨areaIndex (2,5,9),true,(889/2500)⟩, ⟨areaIndex (2,5,8),true,(140939/500000)⟩,
   ⟨areaIndex (2,4,7),true,(141319/500000)⟩, ⟨areaIndex (1,2,4),true,(422909/1000000)⟩, ⟨areaIndex (1,2,3),true,(376873/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[121, 22, 8, 143, 10, 6],⟨areaIndex (1,2,8),true,(175173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[2, 18, 141, 144, 147, 137, 31],⟨areaIndex (3,8,9),true,(131307/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[160, 19],⟨areaIndex (0,2,4),true,(87061/125000)⟩⟩, .regular ⟨.polynomial 24,[20, 19],⟨areaIndex (2,4,5),true,(349683/500000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 162, 144],⟨areaIndex (0,2,8),true,(73849/250000)⟩⟩, .regular ⟨.polynomial 29,[4, 24, 148],⟨areaIndex (1,2,4),true,(427429/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[157, 27, 4],⟨areaIndex (1,3,9),true,(354417/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 147, 142],⟨areaIndex (2,3,7),true,(299223/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[143, 6, 140],⟨areaIndex (3,7,9),true,(317307/1000000)⟩⟩, .regular ⟨.polynomial 3,[174, 152, 4, 157, 136],⟨areaIndex (2,3,8),true,(22669/200000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 152, 35, 19, 131],⟨areaIndex (0,2,7),true,(109399/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 19, 17, 154, 132],⟨areaIndex (1,2,8),true,(8831/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(8831/50000)⟩, ⟨areaIndex (0,2,7),true,(109399/1000000)⟩, ⟨areaIndex (2,3,8),true,(22669/200000)⟩,
   ⟨areaIndex (3,7,9),true,(317307/1000000)⟩, ⟨areaIndex (2,3,7),true,(299223/1000000)⟩, ⟨areaIndex (1,3,9),true,(354417/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(427429/1000000)⟩, ⟨areaIndex (0,2,8),true,(73849/250000)⟩, ⟨areaIndex (2,4,5),true,(349683/500000)⟩,
   ⟨areaIndex (0,2,4),true,(87061/125000)⟩, ⟨areaIndex (3,8,9),true,(131307/1000000)⟩, ⟨areaIndex (1,2,8),true,(175173/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[160, 19, 158, 8, 109],⟨areaIndex (2,4,9),true,(59261/500000)⟩⟩, .regular ⟨.polynomial 36,[182, 9, 172, 19, 135],⟨areaIndex (0,2,5),true,(113661/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 29, 156, 5, 14],⟨areaIndex (2,7,9),true,(134139/1000000)⟩⟩, .regular ⟨.polynomial 7,[12, 166, 158, 185, 10, 169, 140],⟨areaIndex (0,4,8),true,(46719/200000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 167, 24, 170, 159, 169, 141],⟨areaIndex (4,5,8),true,(25961/100000)⟩⟩, .regular ⟨.polynomial 50,[187, 160, 168, 14, 31, 165, 141],⟨areaIndex (0,3,8),true,(24833/125000)⟩⟩,
   .regular ⟨.polynomial 38,[32, 5, 174, 12, 31, 161, 145],⟨areaIndex (1,8,9),true,(134089/1000000)⟩⟩, .regular ⟨.polynomial 39,[168, 5, 177, 25, 33, 161, 22],⟨areaIndex (0,1,7),true,(7207/50000)⟩⟩,
   .regular ⟨.polynomial 40,[174, 28, 157, 26, 171, 16, 117],⟨areaIndex (1,4,8),true,(504/3125)⟩⟩, .regular ⟨.polynomial 41,[173, 28, 12, 27, 14, 163, 118],⟨areaIndex (1,7,9),true,(25581/125000)⟩⟩,
   .regular ⟨.polynomial 11,[170, 180, 183, 162, 19, 157, 150],⟨areaIndex (4,7,8),true,(96641/1000000)⟩⟩, .regular ⟨.polynomial 12,[19, 181, 182, 163, 9, 0, 150],⟨areaIndex (5,7,8),true,(19231/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(19231/200000)⟩, ⟨areaIndex (4,7,8),true,(96641/1000000)⟩, ⟨areaIndex (1,7,9),true,(25581/125000)⟩,
   ⟨areaIndex (1,4,8),true,(504/3125)⟩, ⟨areaIndex (0,1,7),true,(7207/50000)⟩, ⟨areaIndex (1,8,9),true,(134089/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(24833/125000)⟩, ⟨areaIndex (4,5,8),true,(25961/100000)⟩, ⟨areaIndex (0,4,8),true,(46719/200000)⟩,
   ⟨areaIndex (2,7,9),true,(134139/1000000)⟩, ⟨areaIndex (0,2,5),true,(113661/1000000)⟩, ⟨areaIndex (2,4,9),true,(59261/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[177, 181, 184, 2, 193, 15, 155],⟨areaIndex (5,7,9),true,(6563/50000)⟩⟩, .regular ⟨.polynomial 48,[5, 183, 174],⟨areaIndex (0,1,8),true,(16507/50000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 183, 4],⟨areaIndex (0,1,9),true,(110447/250000)⟩⟩, .regular ⟨.polynomial 14,[16, 185, 167],⟨areaIndex (0,2,8),true,(295399/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 179, 18],⟨areaIndex (1,2,3),true,(76593/200000)⟩⟩, .regular ⟨.polynomial 45,[17, 8, 172],⟨areaIndex (1,2,4),true,(4309/10000)⟩⟩,
   .regular ⟨.polynomial 18,[173, 170, 7],⟨areaIndex (2,4,7),true,(282641/1000000)⟩⟩, .regular ⟨.polynomial 19,[173, 171, 7],⟨areaIndex (2,5,8),true,(56431/200000)⟩⟩,
   .regular ⟨.polynomial 49,[174, 17, 7],⟨areaIndex (2,5,9),true,(358399/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(76593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[161, 177, 18, 6, 199, 182],⟨areaIndex (2,3,8),true,(56673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[161, 175, 193, 24, 194, 31, 18],⟨areaIndex (4,5,7),true,(15383/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(15383/62500)⟩, ⟨areaIndex (2,3,8),true,(56673/500000)⟩, ⟨areaIndex (1,2,5),true,(76593/200000)⟩,
   ⟨areaIndex (2,5,9),true,(358399/1000000)⟩, ⟨areaIndex (2,5,8),true,(56431/200000)⟩, ⟨areaIndex (2,4,7),true,(282641/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(4309/10000)⟩, ⟨areaIndex (1,2,3),true,(76593/200000)⟩, ⟨areaIndex (0,2,8),true,(295399/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(110447/250000)⟩, ⟨areaIndex (0,1,8),true,(16507/50000)⟩, ⟨areaIndex (5,7,9),true,(6563/50000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[160, 179, 15, 24, 2, 157],⟨areaIndex (2,5,8),false,(523037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[158, 1, 179, 6, 34, 23],⟨areaIndex (0,2,7),true,(110037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[159, 2, 180, 7, 159],⟨areaIndex (2,4,7),false,(16921/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[160, 3, 181, 8, 136, 177],⟨areaIndex (3,5,7),false,(127569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[161, 23, 8, 183, 10, 6],⟨areaIndex (1,2,8),true,(17851/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[2, 18, 181, 184, 187, 177, 32],⟨areaIndex (3,8,9),true,(5261/40000)⟩⟩,
   .regular ⟨.polynomial 23,[200, 19],⟨areaIndex (0,2,4),true,(696491/1000000)⟩⟩, .regular ⟨.polynomial 51,[178, 19],⟨areaIndex (2,3,5),true,(139201/200000)⟩⟩,
   .regular ⟨.polynomial 24,[21, 20],⟨areaIndex (2,4,5),true,(349823/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 203, 185],⟨areaIndex (0,2,8),true,(296037/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[28, 202, 4],⟨areaIndex (0,3,9),true,(423189/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 26, 190],⟨areaIndex (1,2,4),true,(43279/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(43279/100000)⟩, ⟨areaIndex (0,3,9),true,(423189/1000000)⟩, ⟨areaIndex (0,2,8),true,(296037/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(349823/500000)⟩, ⟨areaIndex (2,3,5),true,(139201/200000)⟩, ⟨areaIndex (0,2,4),true,(696491/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(5261/40000)⟩, ⟨areaIndex (1,2,8),true,(17851/100000)⟩, ⟨areaIndex (3,5,7),false,(127569/250000)⟩,
   ⟨areaIndex (2,4,7),false,(16921/31250)⟩, ⟨areaIndex (0,2,7),true,(110037/1000000)⟩, ⟨areaIndex (2,5,8),false,(523037/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[199, 29, 6],⟨areaIndex (1,3,9),true,(179307/500000)⟩⟩, .regular ⟨.polynomial 31,[14, 189, 184],⟨areaIndex (2,3,7),true,(149673/500000)⟩⟩,
   .regular ⟨.polynomial 33,[185, 8, 182],⟨areaIndex (3,7,9),true,(12701/40000)⟩⟩, .regular ⟨.polynomial 3,[216, 194, 5, 199, 178],⟨areaIndex (2,3,8),true,(14179/125000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 20, 18, 195, 173],⟨areaIndex (1,2,8),true,(44779/250000)⟩⟩, .regular ⟨.polynomial 46,[201, 20, 199, 8, 150],⟨areaIndex (2,4,9),true,(118919/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[223, 9, 213, 20, 176],⟨areaIndex (0,2,5),true,(57167/500000)⟩⟩, .regular ⟨.polynomial 47,[5, 30, 197, 4, 15],⟨areaIndex (2,7,9),true,(16859/125000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 207, 24, 210, 199, 209, 181],⟨areaIndex (4,5,8),true,(129859/500000)⟩⟩, .regular ⟨.polynomial 38,[31, 3, 213, 9, 30, 200, 184],⟨areaIndex (1,8,9),true,(136947/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[207, 3, 216, 24, 32, 200, 21],⟨areaIndex (0,1,7),true,(1177/8000)⟩⟩, .regular ⟨.polynomial 53,[8, 4, 216, 15, 12, 201, 179],⟨areaIndex (0,3,7),true,(40393/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(40393/200000)⟩, ⟨areaIndex (0,1,7),true,(1177/8000)⟩, ⟨areaIndex (1,8,9),true,(136947/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(129859/500000)⟩, ⟨areaIndex (2,7,9),true,(16859/125000)⟩, ⟨areaIndex (0,2,5),true,(57167/500000)⟩,
   ⟨areaIndex (2,4,9),true,(118919/1000000)⟩, ⟨areaIndex (1,2,8),true,(44779/250000)⟩, ⟨areaIndex (2,3,8),true,(14179/125000)⟩,
   ⟨areaIndex (3,7,9),true,(12701/40000)⟩, ⟨areaIndex (2,3,7),true,(149673/500000)⟩, ⟨areaIndex (1,3,9),true,(179307/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[214, 28, 197, 26, 211, 15, 157],⟨areaIndex (1,4,8),true,(2531/15625)⟩⟩, .regular ⟨.polynomial 41,[213, 28, 10, 27, 12, 203, 158],⟨areaIndex (1,7,9),true,(51897/250000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 220, 221, 202, 7, 39, 189],⟨areaIndex (5,7,8),true,(48129/500000)⟩⟩, .regular ⟨.polynomial 42,[216, 220, 223, 1, 232, 12, 194],⟨areaIndex (5,7,9),true,(4113/31250)⟩⟩,
   .regular ⟨.polynomial 54,[5, 4, 216],⟨areaIndex (0,1,3),true,(44209/100000)⟩⟩, .regular ⟨.polynomial 48,[6, 223, 214],⟨areaIndex (0,1,8),true,(533/1600)⟩⟩,
   .regular ⟨.polynomial 43,[7, 223, 4],⟨areaIndex (0,1,9),true,(447713/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 218, 15],⟨areaIndex (1,2,3),true,(96387/250000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 7, 211],⟨areaIndex (1,2,4),true,(4341/10000)⟩⟩, .regular ⟨.polynomial 16,[17, 209, 204],⟨areaIndex (2,3,7),true,(37429/125000)⟩⟩,
   .regular ⟨.polynomial 19,[212, 210, 7],⟨areaIndex (2,5,8),true,(141129/500000)⟩⟩, .regular ⟨.polynomial 49,[213, 15, 7],⟨areaIndex (2,5,9),true,(5617/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(5617/15625)⟩, ⟨areaIndex (2,5,8),true,(141129/500000)⟩, ⟨areaIndex (2,3,7),true,(37429/125000)⟩,
   ⟨areaIndex (1,2,4),true,(4341/10000)⟩, ⟨areaIndex (1,2,3),true,(96387/250000)⟩, ⟨areaIndex (0,1,9),true,(447713/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(533/1600)⟩, ⟨areaIndex (0,1,3),true,(44209/100000)⟩, ⟨areaIndex (5,7,9),true,(4113/31250)⟩,
   ⟨areaIndex (5,7,8),true,(48129/500000)⟩, ⟨areaIndex (1,7,9),true,(51897/250000)⟩, ⟨areaIndex (1,4,8),true,(2531/15625)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(96387/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[199, 213, 231, 35, 232, 28, 16],⟨areaIndex (4,5,7),true,(30803/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[198, 217, 13, 21, 1, 195],⟨areaIndex (2,5,8),false,(130463/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[196, 1, 217, 44, 32, 20],⟨areaIndex (0,2,7),true,(110253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[197, 2, 218, 45, 197],⟨areaIndex (2,4,7),false,(67647/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[198, 20, 6, 220, 8, 4],⟨areaIndex (1,2,8),true,(179859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 55, 218, 221, 224, 214, 27],⟨areaIndex (3,8,9),true,(2056/15625)⟩⟩, .regular ⟨.polynomial 24,[56, 16],⟨areaIndex (2,4,5),true,(699749/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 238, 220],⟨areaIndex (0,2,8),true,(296253/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 20, 224],⟨areaIndex (1,2,4),true,(434843/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[233, 24, 3],⟨areaIndex (1,3,9),true,(361531/1000000)⟩⟩, .regular ⟨.polynomial 33,[218, 4, 215],⟨areaIndex (3,7,9),true,(19849/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(19849/62500)⟩, ⟨areaIndex (1,3,9),true,(361531/1000000)⟩, ⟨areaIndex (1,2,4),true,(434843/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(296253/1000000)⟩, ⟨areaIndex (2,4,5),true,(699749/1000000)⟩, ⟨areaIndex (3,8,9),true,(2056/15625)⟩,
   ⟨areaIndex (1,2,8),true,(179859/1000000)⟩, ⟨areaIndex (2,4,7),false,(67647/125000)⟩, ⟨areaIndex (0,2,7),true,(110253/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(130463/250000)⟩, ⟨areaIndex (4,5,7),true,(30803/125000)⟩, ⟨areaIndex (1,2,5),true,(96387/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 3,[249, 227, 3, 232, 211],⟨areaIndex (2,3,8),true,(113461/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 14, 12, 228, 206],⟨areaIndex (1,2,8),true,(180097/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[234, 14, 232, 6, 183],⟨areaIndex (2,4,9),true,(119073/1000000)⟩⟩, .regular ⟨.polynomial 36,[256, 7, 246, 14, 209],⟨areaIndex (0,2,5),true,(57309/500000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 24, 230, 4, 48],⟨areaIndex (2,7,9),true,(135113/1000000)⟩⟩, .regular ⟨.polynomial 8,[9, 240, 18, 243, 232, 242, 214],⟨areaIndex (4,5,8),true,(129879/500000)⟩⟩,
   .regular ⟨.polynomial 50,[25, 233, 241, 47, 24, 238, 214],⟨areaIndex (0,3,8),true,(200681/1000000)⟩⟩, .regular ⟨.polynomial 38,[25, 4, 247, 9, 24, 234, 218],⟨areaIndex (1,8,9),true,(138251/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[241, 4, 250, 19, 26, 234, 17],⟨areaIndex (0,1,7),true,(148501/1000000)⟩⟩, .regular ⟨.polynomial 40,[247, 22, 230, 20, 244, 13, 190],⟨areaIndex (1,4,8),true,(81139/500000)⟩⟩,
   .regular ⟨.polynomial 41,[246, 22, 10, 21, 11, 236, 191],⟨areaIndex (1,7,9),true,(208929/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 253, 254, 235, 7, 72, 222],⟨areaIndex (5,7,8),true,(963/10000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(963/10000)⟩, ⟨areaIndex (1,7,9),true,(208929/1000000)⟩, ⟨areaIndex (1,4,8),true,(81139/500000)⟩,
   ⟨areaIndex (0,1,7),true,(148501/1000000)⟩, ⟨areaIndex (1,8,9),true,(138251/1000000)⟩, ⟨areaIndex (0,3,8),true,(200681/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(129879/500000)⟩, ⟨areaIndex (2,7,9),true,(135113/1000000)⟩, ⟨areaIndex (0,2,5),true,(57309/500000)⟩,
   ⟨areaIndex (2,4,9),true,(119073/1000000)⟩, ⟨areaIndex (1,2,8),true,(180097/1000000)⟩, ⟨areaIndex (2,3,8),true,(113461/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[249, 253, 256, 1, 265, 12, 227],⟨areaIndex (5,7,9),true,(65887/500000)⟩⟩, .regular ⟨.polynomial 48,[4, 255, 246],⟨areaIndex (0,1,8),true,(334501/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 255, 3],⟨areaIndex (0,1,9),true,(45043/100000)⟩⟩, .regular ⟨.polynomial 44,[13, 250, 14],⟨areaIndex (1,2,3),true,(193279/500000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 6, 243],⟨areaIndex (1,2,4),true,(3483/8000)⟩⟩, .regular ⟨.polynomial 16,[16, 241, 236],⟨areaIndex (2,3,7),true,(299461/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[244, 242, 6],⟨areaIndex (2,5,8),true,(2823/10000)⟩⟩, .regular ⟨.polynomial 49,[245, 14, 6],⟨areaIndex (2,5,9),true,(359887/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(193279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[231, 245, 263, 29, 264, 25, 15],⟨areaIndex (4,5,7),true,(246527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[230, 249, 12, 20, 1, 227],⟨areaIndex (2,5,8),false,(260683/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[228, 1, 249, 76, 64, 19],⟨areaIndex (0,2,7),true,(13793/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(13793/125000)⟩, ⟨areaIndex (2,5,8),false,(260683/500000)⟩, ⟨areaIndex (4,5,7),true,(246527/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(193279/500000)⟩, ⟨areaIndex (2,5,9),true,(359887/1000000)⟩, ⟨areaIndex (2,5,8),true,(2823/10000)⟩,
   ⟨areaIndex (2,3,7),true,(299461/1000000)⟩, ⟨areaIndex (1,2,4),true,(3483/8000)⟩, ⟨areaIndex (1,2,3),true,(193279/500000)⟩,
   ⟨areaIndex (0,1,9),true,(45043/100000)⟩, ⟨areaIndex (0,1,8),true,(334501/1000000)⟩, ⟨areaIndex (5,7,9),true,(65887/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[229, 2, 250, 77, 229],⟨areaIndex (2,4,7),false,(541073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[230, 19, 6, 252, 8, 4],⟨areaIndex (1,2,8),true,(36079/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 87, 250, 253, 256, 246, 26],⟨areaIndex (3,8,9),true,(131601/1000000)⟩⟩, .regular ⟨.polynomial 51,[246, 15],⟨areaIndex (2,3,5),true,(13923/20000)⟩⟩,
   .regular ⟨.polynomial 24,[89, 16],⟨areaIndex (2,4,5),true,(699791/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 271, 253],⟨areaIndex (0,2,8),true,(37043/125000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 270, 3],⟨areaIndex (0,3,9),true,(212641/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 21, 258],⟨areaIndex (1,2,4),true,(435673/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[267, 24, 5],⟨areaIndex (1,3,9),true,(90713/250000)⟩⟩, .regular ⟨.polynomial 33,[252, 6, 249],⟨areaIndex (3,7,9),true,(317601/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[283, 261, 4, 266, 245],⟨areaIndex (2,3,8),true,(56737/500000)⟩⟩, .regular ⟨.polynomial 35,[3, 16, 14, 262, 240],⟨areaIndex (1,2,8),true,(180491/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(180491/1000000)⟩, ⟨areaIndex (2,3,8),true,(56737/500000)⟩, ⟨areaIndex (3,7,9),true,(317601/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(90713/250000)⟩, ⟨areaIndex (1,2,4),true,(435673/1000000)⟩, ⟨areaIndex (0,3,9),true,(212641/500000)⟩,
   ⟨areaIndex (0,2,8),true,(37043/125000)⟩, ⟨areaIndex (2,4,5),true,(699791/1000000)⟩, ⟨areaIndex (2,3,5),true,(13923/20000)⟩,
   ⟨areaIndex (3,8,9),true,(131601/1000000)⟩, ⟨areaIndex (1,2,8),true,(36079/200000)⟩, ⟨areaIndex (2,4,7),false,(541073/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 46,[268, 16, 266, 7, 217],⟨areaIndex (2,4,9),true,(11913/100000)⟩⟩, .regular ⟨.polynomial 36,[290, 8, 280, 16, 243],⟨areaIndex (0,2,5),true,(114729/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 25, 264, 4, 82],⟨areaIndex (2,7,9),true,(135217/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 274, 20, 277, 266, 276, 248],⟨areaIndex (4,5,8),true,(10391/40000)⟩⟩,
   .regular ⟨.polynomial 38,[26, 3, 280, 8, 25, 267, 251],⟨areaIndex (1,8,9),true,(138833/1000000)⟩⟩, .regular ⟨.polynomial 39,[274, 3, 283, 20, 27, 267, 18],⟨areaIndex (0,1,7),true,(29817/200000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 4, 283, 14, 11, 268, 246],⟨areaIndex (0,3,7),true,(202457/1000000)⟩⟩, .regular ⟨.polynomial 40,[281, 24, 264, 22, 278, 14, 224],⟨areaIndex (1,4,8),true,(162393/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[280, 24, 10, 23, 11, 270, 225],⟨areaIndex (1,7,9),true,(104733/500000)⟩⟩, .regular ⟨.polynomial 12,[16, 287, 288, 269, 7, 106, 256],⟨areaIndex (5,7,8),true,(96317/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[283, 287, 290, 1, 299, 12, 261],⟨areaIndex (5,7,9),true,(131837/1000000)⟩⟩, .regular ⟨.polynomial 54,[5, 4, 283],⟨areaIndex (0,1,3),true,(222271/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(222271/500000)⟩, ⟨areaIndex (5,7,9),true,(131837/1000000)⟩, ⟨areaIndex (5,7,8),true,(96317/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(104733/500000)⟩, ⟨areaIndex (1,4,8),true,(162393/1000000)⟩, ⟨areaIndex (0,3,7),true,(202457/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(29817/200000)⟩, ⟨areaIndex (1,8,9),true,(138833/1000000)⟩, ⟨areaIndex (4,5,8),true,(10391/40000)⟩,
   ⟨areaIndex (2,7,9),true,(135217/1000000)⟩, ⟨areaIndex (0,2,5),true,(114729/1000000)⟩, ⟨areaIndex (2,4,9),true,(11913/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 48,[6, 290, 281],⟨areaIndex (0,1,8),true,(67017/200000)⟩⟩, .regular ⟨.polynomial 43,[7, 290, 4],⟨areaIndex (0,1,9),true,(451551/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 285, 15],⟨areaIndex (1,2,3),true,(77393/200000)⟩⟩, .regular ⟨.polynomial 45,[15, 7, 278],⟨areaIndex (1,2,4),true,(108971/250000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 276, 271],⟨areaIndex (2,3,7),true,(149737/500000)⟩⟩, .regular ⟨.polynomial 19,[279, 277, 7],⟨areaIndex (2,5,8),true,(282317/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[280, 15, 7],⟨areaIndex (2,5,9),true,(180027/500000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(77393/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[266, 280, 298, 32, 299, 27, 16],⟨areaIndex (4,5,7),true,(24657/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[265, 284, 13, 21, 1, 262],⟨areaIndex (2,5,8),false,(20847/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[263, 1, 284, 111, 99, 20],⟨areaIndex (0,2,7),true,(5519/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[264, 2, 285, 112, 264],⟨areaIndex (2,4,7),false,(54103/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(54103/100000)⟩, ⟨areaIndex (0,2,7),true,(5519/50000)⟩, ⟨areaIndex (2,5,8),false,(20847/40000)⟩,
   ⟨areaIndex (4,5,7),true,(24657/100000)⟩, ⟨areaIndex (1,2,5),true,(77393/200000)⟩, ⟨areaIndex (2,5,9),true,(180027/500000)⟩,
   ⟨areaIndex (2,5,8),true,(282317/1000000)⟩, ⟨areaIndex (2,3,7),true,(149737/500000)⟩, ⟨areaIndex (1,2,4),true,(108971/250000)⟩,
   ⟨areaIndex (1,2,3),true,(77393/200000)⟩, ⟨areaIndex (0,1,9),true,(451551/1000000)⟩, ⟨areaIndex (0,1,8),true,(67017/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[265, 20, 6, 287, 8, 4],⟨areaIndex (1,2,8),true,(18061/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 122, 285, 288, 291, 281, 27],⟨areaIndex (3,8,9),true,(131607/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[123, 16],⟨areaIndex (2,4,5),true,(21869/31250)⟩⟩, .regular ⟨.polynomial 27,[4, 305, 287],⟨areaIndex (0,2,8),true,(14819/50000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 20, 291],⟨areaIndex (1,2,4),true,(436003/1000000)⟩⟩, .regular ⟨.polynomial 30,[300, 24, 3],⟨areaIndex (1,3,9),true,(4543/12500)⟩⟩,
   .regular ⟨.polynomial 33,[285, 4, 282],⟨areaIndex (3,7,9),true,(317607/1000000)⟩⟩, .regular ⟨.polynomial 3,[316, 294, 3, 299, 278],⟨areaIndex (2,3,8),true,(113479/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 14, 12, 295, 273],⟨areaIndex (1,2,8),true,(22581/125000)⟩⟩, .regular ⟨.polynomial 46,[301, 14, 299, 6, 250],⟨areaIndex (2,4,9),true,(119153/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[323, 7, 313, 14, 276],⟨areaIndex (0,2,5),true,(114773/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 24, 297, 4, 115],⟨areaIndex (2,7,9),true,(67629/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(67629/500000)⟩, ⟨areaIndex (0,2,5),true,(114773/1000000)⟩, ⟨areaIndex (2,4,9),true,(119153/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(22581/125000)⟩, ⟨areaIndex (2,3,8),true,(113479/1000000)⟩, ⟨areaIndex (3,7,9),true,(317607/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(4543/12500)⟩, ⟨areaIndex (1,2,4),true,(436003/1000000)⟩, ⟨areaIndex (0,2,8),true,(14819/50000)⟩,
   ⟨areaIndex (2,4,5),true,(21869/31250)⟩, ⟨areaIndex (3,8,9),true,(131607/1000000)⟩, ⟨areaIndex (1,2,8),true,(18061/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 8,[9, 307, 18, 310, 299, 309, 281],⟨areaIndex (4,5,8),true,(259781/1000000)⟩⟩, .regular ⟨.polynomial 50,[25, 300, 308, 114, 24, 305, 281],⟨areaIndex (0,3,8),true,(201317/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 4, 314, 9, 24, 301, 285],⟨areaIndex (1,8,9),true,(69537/500000)⟩⟩, .regular ⟨.polynomial 39,[308, 4, 317, 19, 26, 301, 17],⟨areaIndex (0,1,7),true,(5973/40000)⟩⟩,
   .regular ⟨.polynomial 40,[314, 22, 297, 20, 311, 13, 257],⟨areaIndex (1,4,8),true,(4061/25000)⟩⟩, .regular ⟨.polynomial 41,[313, 22, 10, 21, 11, 303, 258],⟨areaIndex (1,7,9),true,(26211/125000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 320, 321, 302, 7, 139, 289],⟨areaIndex (5,7,8),true,(24081/250000)⟩⟩, .regular ⟨.polynomial 42,[316, 320, 323, 1, 332, 12, 294],⟨areaIndex (5,7,9),true,(65931/500000)⟩⟩,
   .regular ⟨.polynomial 48,[4, 322, 313],⟨areaIndex (0,1,8),true,(13413/40000)⟩⟩, .regular ⟨.polynomial 43,[5, 322, 3],⟨areaIndex (0,1,9),true,(452013/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 317, 14],⟨areaIndex (1,2,3),true,(387127/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 6, 310],⟨areaIndex (1,2,4),true,(54511/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(54511/125000)⟩, ⟨areaIndex (1,2,3),true,(387127/1000000)⟩, ⟨areaIndex (0,1,9),true,(452013/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(13413/40000)⟩, ⟨areaIndex (5,7,9),true,(65931/500000)⟩, ⟨areaIndex (5,7,8),true,(24081/250000)⟩,
   ⟨areaIndex (1,7,9),true,(26211/125000)⟩, ⟨areaIndex (1,4,8),true,(4061/25000)⟩, ⟨areaIndex (0,1,7),true,(5973/40000)⟩,
   ⟨areaIndex (1,8,9),true,(69537/500000)⟩, ⟨areaIndex (0,3,8),true,(201317/1000000)⟩, ⟨areaIndex (4,5,8),true,(259781/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 16,[16, 308, 303],⟨areaIndex (2,3,7),true,(299479/1000000)⟩⟩, .regular ⟨.polynomial 19,[311, 309, 6],⟨areaIndex (2,5,8),true,(70581/250000)⟩⟩,
   .regular ⟨.polynomial 49,[312, 14, 6],⟨areaIndex (2,5,9),true,(9003/25000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (1,2,5),true,(387127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[298, 312, 330, 29, 331, 25, 15],⟨areaIndex (4,5,7),true,(246587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[297, 316, 12, 20, 1, 294],⟨areaIndex (2,5,8),false,(521097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[295, 1, 316, 143, 131, 19],⟨areaIndex (0,2,7),true,(55197/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[296, 2, 317, 144, 296],⟨areaIndex (2,4,7),false,(541013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[297, 19, 6, 319, 8, 4],⟨areaIndex (1,2,8),true,(22587/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 154, 317, 320, 323, 313, 26],⟨areaIndex (3,8,9),true,(131609/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[313, 15],⟨areaIndex (2,3,5),true,(348087/500000)⟩⟩, .regular ⟨.polynomial 24,[156, 16],⟨areaIndex (2,4,5),true,(139963/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(139963/200000)⟩, ⟨areaIndex (2,3,5),true,(348087/500000)⟩, ⟨areaIndex (3,8,9),true,(131609/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(22587/125000)⟩, ⟨areaIndex (2,4,7),false,(541013/1000000)⟩, ⟨areaIndex (0,2,7),true,(55197/500000)⟩,
   ⟨areaIndex (2,5,8),false,(521097/1000000)⟩, ⟨areaIndex (4,5,7),true,(246587/1000000)⟩, ⟨areaIndex (1,2,5),true,(387127/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(9003/25000)⟩, ⟨areaIndex (2,5,8),true,(70581/250000)⟩, ⟨areaIndex (2,3,7),true,(299479/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 27,[5, 338, 320],⟨areaIndex (0,2,8),true,(148197/500000)⟩⟩, .regular ⟨.polynomial 52,[23, 337, 3],⟨areaIndex (0,3,9),true,(212963/500000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 21, 325],⟨areaIndex (1,2,4),true,(54517/125000)⟩⟩, .regular ⟨.polynomial 30,[334, 24, 5],⟨areaIndex (1,3,9),true,(363683/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[319, 6, 316],⟨areaIndex (3,7,9),true,(317609/1000000)⟩⟩, .regular ⟨.polynomial 3,[350, 328, 4, 333, 312],⟨areaIndex (2,3,8),true,(113481/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 16, 14, 329, 307],⟨areaIndex (1,2,8),true,(180711/1000000)⟩⟩, .regular ⟨.polynomial 46,[335, 16, 333, 7, 284],⟨areaIndex (2,4,9),true,(119163/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[357, 8, 347, 16, 310],⟨areaIndex (0,2,5),true,(114791/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 25, 331, 4, 149],⟨areaIndex (2,7,9),true,(67637/500000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 341, 20, 344, 333, 343, 315],⟨areaIndex (4,5,8),true,(32473/125000)⟩⟩, .regular ⟨.polynomial 38,[26, 3, 347, 8, 25, 334, 318],⟨areaIndex (1,8,9),true,(139173/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(139173/1000000)⟩, ⟨areaIndex (4,5,8),true,(32473/125000)⟩, ⟨areaIndex (2,7,9),true,(67637/500000)⟩,
   ⟨areaIndex (0,2,5),true,(114791/1000000)⟩, ⟨areaIndex (2,4,9),true,(119163/1000000)⟩, ⟨areaIndex (1,2,8),true,(180711/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(113481/1000000)⟩, ⟨areaIndex (3,7,9),true,(317609/1000000)⟩, ⟨areaIndex (1,3,9),true,(363683/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(54517/125000)⟩, ⟨areaIndex (0,3,9),true,(212963/500000)⟩, ⟨areaIndex (0,2,8),true,(148197/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 39,[341, 3, 350, 20, 27, 334, 18],⟨areaIndex (0,1,7),true,(74711/500000)⟩⟩, .regular ⟨.polynomial 53,[8, 4, 350, 14, 11, 335, 313],⟨areaIndex (0,3,7),true,(12661/62500)⟩⟩,
   .regular ⟨.polynomial 40,[348, 24, 331, 22, 345, 14, 291],⟨areaIndex (1,4,8),true,(81229/500000)⟩⟩, .regular ⟨.polynomial 41,[347, 24, 10, 23, 11, 337, 292],⟨areaIndex (1,7,9),true,(104889/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 354, 355, 336, 7, 173, 323],⟨areaIndex (5,7,8),true,(48163/500000)⟩⟩, .regular ⟨.polynomial 42,[350, 354, 357, 1, 366, 12, 328],⟨areaIndex (5,7,9),true,(131873/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 4, 350],⟨areaIndex (0,1,3),true,(222499/500000)⟩⟩, .regular ⟨.polynomial 48,[6, 357, 348],⟨areaIndex (0,1,8),true,(167711/500000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 357, 4],⟨areaIndex (0,1,9),true,(2261/5000)⟩⟩, .regular ⟨.polynomial 44,[14, 352, 15],⟨areaIndex (1,2,3),true,(48399/125000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 7, 345],⟨areaIndex (1,2,4),true,(436169/1000000)⟩⟩, .regular ⟨.polynomial 19,[345, 343, 6],⟨areaIndex (2,5,8),true,(141163/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(141163/500000)⟩, ⟨areaIndex (1,2,4),true,(436169/1000000)⟩, ⟨areaIndex (1,2,3),true,(48399/125000)⟩,
   ⟨areaIndex (0,1,9),true,(2261/5000)⟩, ⟨areaIndex (0,1,8),true,(167711/500000)⟩, ⟨areaIndex (0,1,3),true,(222499/500000)⟩,
   ⟨areaIndex (5,7,9),true,(131873/1000000)⟩, ⟨areaIndex (5,7,8),true,(48163/500000)⟩, ⟨areaIndex (1,7,9),true,(104889/500000)⟩,
   ⟨areaIndex (1,4,8),true,(81229/500000)⟩, ⟨areaIndex (0,3,7),true,(12661/62500)⟩, ⟨areaIndex (0,1,7),true,(74711/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 49,[346, 14, 6],⟨areaIndex (2,5,9),true,(360147/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(48399/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[332, 346, 364, 31, 365, 26, 15],⟨areaIndex (4,5,7),true,(123297/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,5, true⟩,[331, 350, 12, 20, 376, 18, 366],⟨areaIndex (0,5,8),true,(97877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[332, 351, 13, 21, 2, 329],⟨areaIndex (2,5,8),false,(521067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[330, 2, 351, 178, 166, 20],⟨areaIndex (0,2,7),true,(69/625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[331, 3, 352, 179, 331],⟨areaIndex (2,4,7),false,(270503/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[332, 20, 7, 354, 8, 5],⟨areaIndex (1,2,8),true,(180729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[1, 189, 352, 355, 358, 348, 27],⟨areaIndex (3,8,9),true,(13161/100000)⟩⟩, .regular ⟨.polynomial 24,[190, 16],⟨areaIndex (2,4,5),true,(699817/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 19, 357],⟨areaIndex (1,2,4),true,(436187/1000000)⟩⟩, .regular ⟨.polynomial 30,[366, 23, 2],⟨areaIndex (1,3,9),true,(363783/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(363783/1000000)⟩, ⟨areaIndex (1,2,4),true,(436187/1000000)⟩, ⟨areaIndex (2,4,5),true,(699817/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(13161/100000)⟩, ⟨areaIndex (1,2,8),true,(180729/1000000)⟩, ⟨areaIndex (2,4,7),false,(270503/500000)⟩,
   ⟨areaIndex (0,2,7),true,(69/625)⟩, ⟨areaIndex (2,5,8),false,(521067/1000000)⟩, ⟨areaIndex (0,5,8),true,(97877/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(123297/500000)⟩, ⟨areaIndex (1,2,5),true,(48399/125000)⟩, ⟨areaIndex (2,5,9),true,(360147/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 33,[351, 3, 348],⟨areaIndex (3,7,9),true,(31761/100000)⟩⟩, .regular ⟨.polynomial 55,[2, 359, 11, 186, 338],⟨areaIndex (1,2,7),true,(8517/50000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 14, 12, 361, 339],⟨areaIndex (1,2,8),true,(36147/200000)⟩⟩, .regular ⟨.polynomial 46,[367, 14, 365, 5, 316],⟨areaIndex (2,4,9),true,(119167/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[389, 6, 379, 14, 342],⟨areaIndex (0,2,5),true,(57399/500000)⟩⟩, .regular ⟨.polynomial 56,[15, 379, 363, 21, 3, 13, 347],⟨areaIndex (1,5,7),true,(43031/250000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 373, 18, 376, 365, 375, 347],⟨areaIndex (4,5,8),true,(51957/200000)⟩⟩, .regular ⟨.polynomial 50,[24, 366, 374, 180, 23, 371, 347],⟨areaIndex (0,3,8),true,(201431/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 4, 380, 9, 23, 367, 351],⟨areaIndex (1,8,9),true,(139213/1000000)⟩⟩, .regular ⟨.polynomial 39,[374, 4, 383, 19, 25, 367, 16],⟨areaIndex (0,1,7),true,(149461/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[380, 22, 363, 20, 377, 12, 323],⟨areaIndex (1,4,8),true,(81233/500000)⟩⟩, .regular ⟨.polynomial 41,[379, 22, 10, 21, 11, 369, 324],⟨areaIndex (1,7,9),true,(104907/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(104907/500000)⟩, ⟨areaIndex (1,4,8),true,(81233/500000)⟩, ⟨areaIndex (0,1,7),true,(149461/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(139213/1000000)⟩, ⟨areaIndex (0,3,8),true,(201431/1000000)⟩, ⟨areaIndex (4,5,8),true,(51957/200000)⟩,
   ⟨areaIndex (1,5,7),true,(43031/250000)⟩, ⟨areaIndex (0,2,5),true,(57399/500000)⟩, ⟨areaIndex (2,4,9),true,(119167/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(36147/200000)⟩, ⟨areaIndex (1,2,7),true,(8517/50000)⟩, ⟨areaIndex (3,7,9),true,(31761/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 43,[2, 385, 0],⟨areaIndex (0,1,9),true,(18091/40000)⟩⟩, .regular ⟨.polynomial 57,[5, 385, 16],⟨areaIndex (0,3,9),true,(426041/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 381, 44],⟨areaIndex (1,2,3),true,(24201/62500)⟩⟩, .regular ⟨.polynomial 45,[12, 4, 374],⟨areaIndex (1,2,4),true,(436201/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[383, 7, 19],⟨areaIndex (1,3,9),true,(363823/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (1,2,5),true,(24201/62500)⟩⟩,
   .regular ⟨.polynomial 59,[20],⟨areaIndex (2,3,4),false,(300183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[361, 375, 393, 25, 394, 21, 12],⟨areaIndex (4,5,7),true,(61649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[357, 0, 378, 205, 4, 2],⟨areaIndex (1,2,7),true,(170349/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(170349/1000000)⟩, ⟨areaIndex (4,5,7),true,(61649/250000)⟩, ⟨areaIndex (2,3,4),false,(300183/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(24201/62500)⟩, ⟨areaIndex (1,3,9),true,(363823/1000000)⟩, ⟨areaIndex (1,2,4),true,(436201/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(24201/62500)⟩, ⟨areaIndex (0,3,9),true,(426041/1000000)⟩, ⟨areaIndex (0,1,9),true,(18091/40000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(18091/40000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,3,9),true,(426041/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(436201/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(170349/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(363823/1000000)⟩, ⟨areaIndex (1,5,7),true,(43031/250000)⟩, ⟨areaIndex (2,3,4),false,(300183/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(699817/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(31761/100000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpppmStage1
