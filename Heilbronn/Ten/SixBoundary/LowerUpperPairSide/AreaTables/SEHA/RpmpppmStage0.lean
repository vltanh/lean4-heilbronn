module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((16283/125000),(153/500)), ((10397/62500),(144087/250000)), ((348611/500000),(880269/1000000)), ((112223/200000),(907/1000)), ((348611/500000),(880269/1000000)), ((103033/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((432891/1000000),(358751/500000)), ((17159/40000),(385221/500000)), ((146819/1000000),(252459/500000)), ((472521/1000000),(823439/1000000)), ((843241/1000000),(1)), ((130259/1000000),(33239/62500))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (1,4,7) true,
   Bracket.fact (5,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(21049293529/31250000000)⟩, ⟨areaIndex (2,5,7),false,(139362278031/250000000000)⟩, ⟨areaIndex (2,4,5),false,(880269/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(467579177/500000000)⟩, ⟨areaIndex (1,4,8),false,(679789404319/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(880269/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(184608595557/250000000000)⟩, ⟨areaIndex (0,4,5),false,(95700204873/125000000000)⟩, ⟨areaIndex (0,3,8),false,(629917887031/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(108717/125000)⟩, ⟨areaIndex (0,2,9),false,(15774558333/31250000000)⟩, ⟨areaIndex (0,2,4),false,(880269/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(334673913/500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(348611/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(119731/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(147995653/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(60437/500000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(22584066413/62500000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(22584066413/62500000000)⟩, ⟨areaIndex (0,2,4),true,(348611/500000)⟩,
   ⟨areaIndex (0,2,3),true,(215331397961/500000000000)⟩, ⟨areaIndex (0,1,7),true,(13260160687/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (21049293529/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (139362278031/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880269/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467579177/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) true false
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (679789404319/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (880269/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (184608595557/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (95700204873/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (629917887031/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (108717/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (15774558333/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (880269/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (334673913/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (348611/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119731/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (147995653/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (60437/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (22584066413/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (22584066413/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (348611/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (215331397961/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (13260160687/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 2 3 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 4 3 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 0 1 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 1 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 2 3 4 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (4,5,7,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (2,4,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (3,8,9) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (4,5,9) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (2,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (0,5,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,5,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,5,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,3,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[46, 39, 32],⟨areaIndex (0,1,4),true,(292081/1000000)⟩⟩, .regular ⟨.polynomial 1,[49, 27, 44, 37, 12],⟨areaIndex (1,2,5),true,(123279/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 27, 46, 37, 12],⟨areaIndex (1,2,4),true,(145587/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 30, 38, 31, 3],⟨areaIndex (1,2,3),true,(2821/25000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 22, 45, 23, 12],⟨areaIndex (3,5,7),true,(116191/1000000)⟩⟩, .regular ⟨.polynomial 5,[49, 37, 44, 2, 17],⟨areaIndex (2,4,7),true,(1171/10000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 38, 45, 39, 18],⟨areaIndex (4,5,7),true,(14663/100000)⟩⟩, .regular ⟨.polynomial 7,[35, 22, 30, 2, 8],⟨areaIndex (3,5,8),true,(27033/200000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 23, 31, 1, 9],⟨areaIndex (4,5,8),true,(7039/50000)⟩⟩, .regular ⟨.polynomial 9,[33, 47, 24, 53, 32, 48, 16],⟨areaIndex (2,7,8),true,(129881/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 42, 5, 7, 34, 44, 15],⟨areaIndex (2,3,7),true,(34861/250000)⟩⟩, .regular ⟨.polynomial 11,[26, 45, 29, 44, 3, 43, 15],⟨areaIndex (3,5,7),true,(66841/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(66841/500000)⟩, ⟨areaIndex (2,3,7),true,(34861/250000)⟩, ⟨areaIndex (2,7,8),true,(129881/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(7039/50000)⟩, ⟨areaIndex (3,5,8),true,(27033/200000)⟩, ⟨areaIndex (4,5,7),true,(14663/100000)⟩,
   ⟨areaIndex (2,4,7),true,(1171/10000)⟩, ⟨areaIndex (3,5,7),true,(116191/1000000)⟩, ⟨areaIndex (1,2,3),true,(2821/25000)⟩,
   ⟨areaIndex (1,2,4),true,(145587/1000000)⟩, ⟨areaIndex (1,2,5),true,(123279/1000000)⟩, ⟨areaIndex (0,1,4),true,(292081/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[11, 36, 44, 55, 51, 10, 14],⟨areaIndex (0,1,7),true,(71887/500000)⟩⟩, .regular ⟨.polynomial 13,[47, 37, 34, 11, 45, 41, 15],⟨areaIndex (1,3,7),true,(33313/250000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 29, 36, 4, 40, 32, 17],⟨areaIndex (4,7,8),true,(94161/1000000)⟩⟩, .regular ⟨.polynomial 15,[2, 54, 47],⟨areaIndex (0,1,4),true,(164887/500000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 6, 34],⟨areaIndex (2,3,8),true,(14493/40000)⟩⟩, .regular ⟨.polynomial 17,[19, 40, 8],⟨areaIndex (2,4,8),false,(646489/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[41, 8, 33],⟨areaIndex (2,5,7),true,(315881/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 35, 33],⟨areaIndex (4,5,9),true,(33263/100000)⟩⟩,
   .regular ⟨.polynomial 20,[0],⟨areaIndex (2,5,9),false,(66737/100000)⟩⟩, .regular ⟨.polynomial 21,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 21,[50],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[29, 41, 53, 9, 56, 45, 14],⟨areaIndex (4,5,7),true,(177313/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(177313/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,5,9),false,(66737/100000)⟩, ⟨areaIndex (4,5,9),true,(33263/100000)⟩, ⟨areaIndex (2,5,7),true,(315881/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(646489/1000000)⟩, ⟨areaIndex (2,3,8),true,(14493/40000)⟩, ⟨areaIndex (0,1,4),true,(164887/500000)⟩,
   ⟨areaIndex (4,7,8),true,(94161/1000000)⟩, ⟨areaIndex (1,3,7),true,(33313/250000)⟩, ⟨areaIndex (0,1,7),true,(71887/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[29, 0, 55, 56, 20, 53, 52],⟨areaIndex (2,3,7),true,(176423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[3, 17, 48, 8, 70, 34],⟨areaIndex (0,3,8),false,(293383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[4, 18, 49, 9, 4],⟨areaIndex (2,3,8),false,(135767/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[0, 45, 17, 2, 72, 1],⟨areaIndex (0,3,7),false,(167557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[1, 46, 18, 3, 54, 50, 19],⟨areaIndex (4,5,7),true,(37639/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[31, 0, 10, 23, 77, 13, 76],⟨areaIndex (0,1,7),true,(35593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, true⟩,[32, 1, 11, 24, 27, 35],⟨areaIndex (1,4,7),false,(86267/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 16, 21, 25, 58, 51, 48],⟨areaIndex (3,7,9),true,(12669/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[33, 47, 22, 55, 77, 41, 4],⟨areaIndex (0,3,8),false,(563597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[34, 48, 23, 56, 30, 38, 2],⟨areaIndex (1,4,8),false,(154959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[35, 49, 24, 57, 62, 22],⟨areaIndex (3,5,8),true,(138083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[36, 50, 25, 58, 61, 6],⟨areaIndex (4,5,8),true,(29543/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(29543/200000)⟩, ⟨areaIndex (3,5,8),true,(138083/1000000)⟩, ⟨areaIndex (1,4,8),false,(154959/250000)⟩,
   ⟨areaIndex (0,3,8),false,(563597/1000000)⟩, ⟨areaIndex (3,7,9),true,(12669/100000)⟩, ⟨areaIndex (1,4,7),false,(86267/250000)⟩,
   ⟨areaIndex (0,1,7),true,(35593/200000)⟩, ⟨areaIndex (4,5,7),true,(37639/200000)⟩, ⟨areaIndex (0,3,7),false,(167557/500000)⟩,
   ⟨areaIndex (2,3,8),false,(135767/200000)⟩, ⟨areaIndex (0,3,8),false,(293383/500000)⟩, ⟨areaIndex (2,3,7),true,(176423/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[21, 51],⟨areaIndex (1,4,5),true,(694011/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 76, 69],⟨areaIndex (0,1,4),true,(72793/200000)⟩⟩,
   .regular ⟨.polynomial 23,[40, 61, 2],⟨areaIndex (2,4,8),false,(319777/500000)⟩⟩, .regular ⟨.polynomial 24,[57, 7, 52],⟨areaIndex (3,8,9),true,(31269/100000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 56, 54],⟨areaIndex (4,5,9),true,(74839/200000)⟩⟩, .regular ⟨.polynomial 1,[89, 67, 84, 38, 52],⟨areaIndex (1,2,5),true,(133423/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 69, 77, 70, 21],⟨areaIndex (1,2,3),true,(115303/1000000)⟩⟩, .regular ⟨.polynomial 4,[85, 61, 84, 8, 10],⟨areaIndex (3,5,7),true,(137303/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[87, 9, 86, 67, 22],⟨areaIndex (0,5,8),true,(126171/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 9, 8, 68, 47],⟨areaIndex (1,5,8),true,(95711/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[74, 61, 69, 2, 47],⟨areaIndex (3,5,8),true,(138687/1000000)⟩⟩, .regular ⟨.polynomial 9,[28, 85, 62, 91, 70, 86, 54],⟨areaIndex (2,7,8),true,(134361/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(134361/1000000)⟩, ⟨areaIndex (3,5,8),true,(138687/1000000)⟩, ⟨areaIndex (1,5,8),true,(95711/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(126171/1000000)⟩, ⟨areaIndex (3,5,7),true,(137303/1000000)⟩, ⟨areaIndex (1,2,3),true,(115303/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(133423/1000000)⟩, ⟨areaIndex (4,5,9),true,(74839/200000)⟩, ⟨areaIndex (3,8,9),true,(31269/100000)⟩,
   ⟨areaIndex (2,4,8),false,(319777/500000)⟩, ⟨areaIndex (0,1,4),true,(72793/200000)⟩, ⟨areaIndex (1,4,5),true,(694011/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[63, 82, 66, 11, 1, 80, 14],⟨areaIndex (3,5,7),true,(73571/500000)⟩⟩, .regular ⟨.polynomial 12,[11, 30, 81, 92, 88, 7, 51],⟨areaIndex (0,1,7),true,(182879/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[84, 31, 71, 8, 82, 78, 52],⟨areaIndex (1,3,7),true,(35131/250000)⟩⟩, .regular ⟨.polynomial 14,[80, 66, 73, 3, 77, 69, 29],⟨areaIndex (4,7,8),true,(97543/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 91, 84],⟨areaIndex (0,1,4),true,(368879/1000000)⟩⟩, .regular ⟨.polynomial 28,[91, 8, 17],⟨areaIndex (0,4,5),true,(183443/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 84, 69],⟨areaIndex (1,5,7),true,(281711/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 78, 8],⟨areaIndex (2,3,8),false,(675313/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[50, 8, 4],⟨areaIndex (2,4,8),true,(87251/250000)⟩⟩, .regular ⟨.polynomial 18,[80, 9, 72],⟨areaIndex (2,5,7),true,(320361/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[17],⟨areaIndex (2,5,9),false,(125161/200000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (0,2,5),true,(183443/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(183443/500000)⟩, ⟨areaIndex (2,5,9),false,(125161/200000)⟩, ⟨areaIndex (2,5,7),true,(320361/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(87251/250000)⟩, ⟨areaIndex (2,3,8),false,(675313/1000000)⟩, ⟨areaIndex (1,5,7),true,(281711/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(183443/500000)⟩, ⟨areaIndex (0,1,4),true,(368879/1000000)⟩, ⟨areaIndex (4,7,8),true,(97543/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(35131/250000)⟩, ⟨areaIndex (0,1,7),true,(182879/1000000)⟩, ⟨areaIndex (3,5,7),true,(73571/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[65, 31, 5, 92, 17, 89, 88],⟨areaIndex (2,3,7),true,(177859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[39, 12, 3, 0, 39],⟨areaIndex (3,5,7),false,(20439/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[6, 80, 14, 1, 88, 84, 26],⟨areaIndex (4,5,7),true,(9531/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[65, 0, 5, 57, 111, 10, 110],⟨areaIndex (0,1,7),true,(96701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[66, 28, 87, 7, 61, 69],⟨areaIndex (1,4,8),false,(153781/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[26, 13, 17, 59, 92, 85, 25],⟨areaIndex (3,7,9),true,(16653/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[67, 81, 18, 89, 94, 17],⟨areaIndex (3,5,8),true,(17541/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[68, 82, 19, 90, 93, 4],⟨areaIndex (4,5,8),true,(148119/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 83],⟨areaIndex (1,4,5),true,(697393/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 84],⟨areaIndex (2,4,5),true,(697393/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 109, 102],⟨areaIndex (0,1,4),true,(189701/500000)⟩⟩, .regular ⟨.polynomial 34,[49, 94, 4],⟨areaIndex (2,3,8),false,(84209/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(84209/125000)⟩, ⟨areaIndex (0,1,4),true,(189701/500000)⟩, ⟨areaIndex (2,4,5),true,(697393/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(697393/1000000)⟩, ⟨areaIndex (4,5,8),true,(148119/1000000)⟩, ⟨areaIndex (3,5,8),true,(17541/125000)⟩,
   ⟨areaIndex (3,7,9),true,(16653/125000)⟩, ⟨areaIndex (1,4,8),false,(153781/250000)⟩, ⟨areaIndex (0,1,7),true,(96701/500000)⟩,
   ⟨areaIndex (4,5,7),true,(9531/50000)⟩, ⟨areaIndex (3,5,7),false,(20439/50000)⟩, ⟨areaIndex (2,3,7),true,(177859/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[90, 6, 85],⟨areaIndex (3,8,9),true,(39903/125000)⟩⟩, .regular ⟨.polynomial 25,[10, 89, 87],⟨areaIndex (4,5,9),true,(18831/50000)⟩⟩,
   .regular ⟨.polynomial 1,[122, 4, 14, 71, 85],⟨areaIndex (1,2,5),true,(67179/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 102, 110, 103, 16],⟨areaIndex (1,2,3),true,(123101/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 9, 118, 99, 54],⟨areaIndex (0,5,8),true,(127923/1000000)⟩⟩, .regular ⟨.polynomial 35,[2, 14, 8, 19, 79],⟨areaIndex (1,5,7),true,(2829/10000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 10, 9, 101, 80],⟨areaIndex (1,5,8),true,(96287/1000000)⟩⟩, .regular ⟨.polynomial 8,[9, 94, 102, 16, 80],⟨areaIndex (4,5,8),true,(37037/250000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 95, 2, 98, 18],⟨areaIndex (1,7,8),true,(96331/1000000)⟩⟩, .regular ⟨.polynomial 9,[23, 119, 96, 125, 104, 120, 88],⟨areaIndex (2,7,8),true,(26981/200000)⟩⟩,
   .regular ⟨.polynomial 11,[97, 116, 100, 13, 15, 114, 17],⟨areaIndex (3,5,7),true,(149029/1000000)⟩⟩, .regular ⟨.polynomial 13,[117, 25, 104, 8, 115, 111, 85],⟨areaIndex (1,3,7),true,(2209/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(2209/15625)⟩, ⟨areaIndex (3,5,7),true,(149029/1000000)⟩, ⟨areaIndex (2,7,8),true,(26981/200000)⟩,
   ⟨areaIndex (1,7,8),true,(96331/1000000)⟩, ⟨areaIndex (4,5,8),true,(37037/250000)⟩, ⟨areaIndex (1,5,8),true,(96287/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(2829/10000)⟩, ⟨areaIndex (0,5,8),true,(127923/1000000)⟩, ⟨areaIndex (1,2,3),true,(123101/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(67179/500000)⟩, ⟨areaIndex (4,5,9),true,(18831/50000)⟩, ⟨areaIndex (3,8,9),true,(39903/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[113, 99, 106, 2, 14, 102, 62],⟨areaIndex (4,7,8),true,(97617/1000000)⟩⟩, .regular ⟨.polynomial 28,[123, 8, 5],⟨areaIndex (0,4,5),true,(369071/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 5, 101],⟨areaIndex (1,5,7),true,(142809/500000)⟩⟩, .regular ⟨.polynomial 16,[26, 5, 105],⟨areaIndex (2,3,8),true,(101441/250000)⟩⟩,
   .regular ⟨.polynomial 17,[90, 111, 8],⟨areaIndex (2,4,8),false,(639121/1000000)⟩⟩, .regular ⟨.polynomial 31,[83, 7, 4],⟨areaIndex (2,4,8),true,(174811/500000)⟩⟩,
   .regular ⟨.polynomial 18,[113, 8, 105],⟨areaIndex (2,5,7),true,(64181/200000)⟩⟩, .regular ⟨.polynomial 20,[17],⟨areaIndex (2,5,9),false,(31169/50000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (0,2,5),true,(369071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[98, 30, 6, 125, 17, 122, 121],⟨areaIndex (2,3,7),true,(45283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[72, 11, 3, 0, 72],⟨areaIndex (3,5,7),false,(404963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[73, 28, 118, 7, 2, 137],⟨areaIndex (0,5,8),true,(128261/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(128261/1000000)⟩, ⟨areaIndex (3,5,7),false,(404963/1000000)⟩, ⟨areaIndex (2,3,7),true,(45283/250000)⟩,
   ⟨areaIndex (0,2,5),true,(369071/1000000)⟩, ⟨areaIndex (2,5,9),false,(31169/50000)⟩, ⟨areaIndex (2,5,7),true,(64181/200000)⟩,
   ⟨areaIndex (2,4,8),true,(174811/500000)⟩, ⟨areaIndex (2,4,8),false,(639121/1000000)⟩, ⟨areaIndex (2,3,8),true,(101441/250000)⟩,
   ⟨areaIndex (1,5,7),true,(142809/500000)⟩, ⟨areaIndex (0,4,5),true,(369071/1000000)⟩, ⟨areaIndex (4,7,8),true,(97617/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[24, 114, 14, 2, 26, 118, 16],⟨areaIndex (4,5,7),true,(191263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[99, 0, 6, 91, 145, 26, 144],⟨areaIndex (0,1,7),true,(6169/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[100, 18, 121, 8, 95, 103],⟨areaIndex (1,4,8),false,(614619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[101, 19, 122, 9, 24, 30],⟨areaIndex (1,5,8),true,(96291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[11, 15, 18, 94, 127, 120, 27],⟨areaIndex (3,7,9),true,(8403/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[102, 116, 19, 124, 129, 18],⟨areaIndex (3,5,8),true,(140643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[103, 117, 20, 125, 32, 5],⟨areaIndex (4,5,8),true,(29651/200000)⟩⟩, .regular ⟨.polynomial 22,[18, 118],⟨areaIndex (1,4,5),true,(697467/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 119],⟨areaIndex (2,4,5),true,(697467/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 144, 137],⟨areaIndex (0,1,4),true,(23963/62500)⟩⟩,
   .regular ⟨.polynomial 37,[10, 143, 121],⟨areaIndex (0,5,7),true,(314261/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 26, 122],⟨areaIndex (1,5,7),true,(142811/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(142811/500000)⟩, ⟨areaIndex (0,5,7),true,(314261/1000000)⟩, ⟨areaIndex (0,1,4),true,(23963/62500)⟩,
   ⟨areaIndex (2,4,5),true,(697467/1000000)⟩, ⟨areaIndex (1,4,5),true,(697467/1000000)⟩, ⟨areaIndex (4,5,8),true,(29651/200000)⟩,
   ⟨areaIndex (3,5,8),true,(140643/1000000)⟩, ⟨areaIndex (3,7,9),true,(8403/62500)⟩, ⟨areaIndex (1,5,8),true,(96291/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(614619/1000000)⟩, ⟨areaIndex (0,1,7),true,(6169/31250)⟩, ⟨areaIndex (4,5,7),true,(191263/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[86, 131, 6],⟨areaIndex (2,3,8),false,(673357/1000000)⟩⟩, .regular ⟨.polynomial 24,[127, 8, 122],⟨areaIndex (3,8,9),true,(5007/15625)⟩⟩,
   .regular ⟨.polynomial 25,[13, 126, 124],⟨areaIndex (4,5,9),true,(377263/1000000)⟩⟩, .regular ⟨.polynomial 1,[159, 6, 18, 108, 122],⟨areaIndex (1,2,5),true,(134727/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 139, 147, 140, 20],⟨areaIndex (1,2,3),true,(24727/200000)⟩⟩, .regular ⟨.polynomial 26,[20, 11, 155, 136, 91],⟨areaIndex (0,5,8),true,(128389/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 11, 10, 137, 116],⟨areaIndex (1,5,8),true,(96377/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 130, 138, 18, 116],⟨areaIndex (4,5,8),true,(37067/250000)⟩⟩,
   .regular ⟨.polynomial 39,[157, 131, 9, 134, 21],⟨areaIndex (0,7,8),true,(93527/1000000)⟩⟩, .regular ⟨.polynomial 36,[33, 132, 9, 135, 22],⟨areaIndex (1,7,8),true,(4903/50000)⟩⟩,
   .regular ⟨.polynomial 9,[27, 156, 133, 162, 141, 157, 125],⟨areaIndex (2,7,8),true,(33743/250000)⟩⟩, .regular ⟨.polynomial 11,[134, 153, 137, 15, 17, 151, 20],⟨areaIndex (3,5,7),true,(14921/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(14921/100000)⟩, ⟨areaIndex (2,7,8),true,(33743/250000)⟩, ⟨areaIndex (1,7,8),true,(4903/50000)⟩,
   ⟨areaIndex (0,7,8),true,(93527/1000000)⟩, ⟨areaIndex (4,5,8),true,(37067/250000)⟩, ⟨areaIndex (1,5,8),true,(96377/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(128389/1000000)⟩, ⟨areaIndex (1,2,3),true,(24727/200000)⟩, ⟨areaIndex (1,2,5),true,(134727/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(377263/1000000)⟩, ⟨areaIndex (3,8,9),true,(5007/15625)⟩, ⟨areaIndex (2,3,8),false,(673357/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[154, 29, 141, 8, 152, 148, 122],⟨areaIndex (1,3,7),true,(70753/500000)⟩⟩, .regular ⟨.polynomial 14,[150, 136, 143, 2, 16, 139, 99],⟨areaIndex (4,7,8),true,(97631/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[160, 8, 6],⟨areaIndex (0,4,5),true,(369657/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 5, 138],⟨areaIndex (1,5,7),true,(287437/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[30, 5, 142],⟨areaIndex (2,3,8),true,(25569/62500)⟩⟩, .regular ⟨.polynomial 17,[127, 148, 9],⟨areaIndex (2,4,8),false,(639001/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[120, 7, 4],⟨areaIndex (2,4,8),true,(349703/1000000)⟩⟩, .regular ⟨.polynomial 18,[150, 8, 142],⟨areaIndex (2,5,7),true,(80243/250000)⟩⟩,
   .regular ⟨.polynomial 20,[17],⟨areaIndex (2,5,9),false,(622737/1000000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (0,2,5),true,(369657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[135, 33, 6, 162, 17, 159, 158],⟨areaIndex (2,3,7),true,(29/160)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[109, 11, 3, 0, 109],⟨areaIndex (3,5,7),false,(202389/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(202389/500000)⟩, ⟨areaIndex (2,3,7),true,(29/160)⟩, ⟨areaIndex (0,2,5),true,(369657/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(622737/1000000)⟩, ⟨areaIndex (2,5,7),true,(80243/250000)⟩, ⟨areaIndex (2,4,8),true,(349703/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(639001/1000000)⟩, ⟨areaIndex (2,3,8),true,(25569/62500)⟩, ⟨areaIndex (1,5,7),true,(287437/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(369657/1000000)⟩, ⟨areaIndex (4,7,8),true,(97631/1000000)⟩, ⟨areaIndex (1,3,7),true,(70753/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[110, 30, 155, 7, 2, 174],⟨areaIndex (0,5,8),true,(803/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[24, 151, 14, 2, 28, 155, 17],⟨areaIndex (4,5,7),true,(95681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[136, 0, 6, 128, 182, 28, 181],⟨areaIndex (0,1,7),true,(198891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[137, 19, 158, 8, 132, 140],⟨areaIndex (1,4,8),false,(7681/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[138, 20, 159, 9, 24, 32],⟨areaIndex (1,5,8),true,(96379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[11, 15, 18, 131, 164, 157, 27],⟨areaIndex (3,7,9),true,(3367/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[139, 153, 19, 161, 166, 18],⟨areaIndex (3,5,8),true,(140673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[140, 154, 20, 162, 34, 5],⟨areaIndex (4,5,8),true,(37071/250000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 155],⟨areaIndex (1,4,5),true,(697481/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 156],⟨areaIndex (2,4,5),true,(697481/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 181, 174],⟨areaIndex (0,1,4),true,(384891/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 26, 158],⟨areaIndex (0,5,7),true,(315007/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(315007/1000000)⟩, ⟨areaIndex (0,1,4),true,(384891/1000000)⟩, ⟨areaIndex (2,4,5),true,(697481/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(697481/1000000)⟩, ⟨areaIndex (4,5,8),true,(37071/250000)⟩, ⟨areaIndex (3,5,8),true,(140673/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(3367/25000)⟩, ⟨areaIndex (1,5,8),true,(96379/1000000)⟩, ⟨areaIndex (1,4,8),false,(7681/12500)⟩,
   ⟨areaIndex (0,1,7),true,(198891/1000000)⟩, ⟨areaIndex (4,5,7),true,(95681/500000)⟩, ⟨areaIndex (0,5,8),true,(803/6250)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 38,[7, 26, 159],⟨areaIndex (1,5,7),true,(287439/1000000)⟩⟩, .regular ⟨.polynomial 34,[123, 168, 6],⟨areaIndex (2,3,8),false,(673327/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[164, 8, 159],⟨areaIndex (3,8,9),true,(8017/25000)⟩⟩, .regular ⟨.polynomial 25,[13, 163, 161],⟨areaIndex (4,5,9),true,(188681/500000)⟩⟩,
   .regular ⟨.polynomial 1,[196, 6, 18, 145, 159],⟨areaIndex (1,2,5),true,(5393/40000)⟩⟩, .regular ⟨.polynomial 3,[0, 176, 184, 177, 20],⟨areaIndex (1,2,3),true,(123777/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 11, 192, 173, 128],⟨areaIndex (0,5,8),true,(32123/250000)⟩⟩, .regular ⟨.polynomial 27,[2, 11, 10, 174, 153],⟨areaIndex (1,5,8),true,(241/2500)⟩⟩,
   .regular ⟨.polynomial 8,[10, 167, 175, 18, 153],⟨areaIndex (4,5,8),true,(74143/500000)⟩⟩, .regular ⟨.polynomial 39,[194, 168, 9, 171, 21],⟨areaIndex (0,7,8),true,(93741/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[33, 169, 9, 172, 22],⟨areaIndex (1,7,8),true,(12319/125000)⟩⟩, .regular ⟨.polynomial 9,[27, 193, 170, 199, 178, 194, 162],⟨areaIndex (2,7,8),true,(6749/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(6749/50000)⟩, ⟨areaIndex (1,7,8),true,(12319/125000)⟩, ⟨areaIndex (0,7,8),true,(93741/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(74143/500000)⟩, ⟨areaIndex (1,5,8),true,(241/2500)⟩, ⟨areaIndex (0,5,8),true,(32123/250000)⟩,
   ⟨areaIndex (1,2,3),true,(123777/1000000)⟩, ⟨areaIndex (1,2,5),true,(5393/40000)⟩, ⟨areaIndex (4,5,9),true,(188681/500000)⟩,
   ⟨areaIndex (3,8,9),true,(8017/25000)⟩, ⟨areaIndex (2,3,8),false,(673327/1000000)⟩, ⟨areaIndex (1,5,7),true,(287439/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 11,[171, 190, 174, 15, 17, 188, 20],⟨areaIndex (3,5,7),true,(149251/1000000)⟩⟩, .regular ⟨.polynomial 13,[191, 29, 178, 8, 189, 185, 159],⟨areaIndex (1,3,7),true,(17691/125000)⟩⟩,
   .regular ⟨.polynomial 14,[187, 173, 180, 2, 16, 176, 136],⟨areaIndex (4,7,8),true,(97633/1000000)⟩⟩, .regular ⟨.polynomial 28,[197, 8, 6],⟨areaIndex (0,4,5),true,(184889/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 5, 175],⟨areaIndex (1,5,7),true,(17997/62500)⟩⟩, .regular ⟨.polynomial 16,[30, 5, 179],⟨areaIndex (2,3,8),true,(40923/100000)⟩⟩,
   .regular ⟨.polynomial 17,[164, 185, 9],⟨areaIndex (2,4,8),false,(638983/1000000)⟩⟩, .regular ⟨.polynomial 31,[157, 7, 4],⟨areaIndex (2,4,8),true,(349713/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[187, 8, 179],⟨areaIndex (2,5,7),true,(16049/50000)⟩⟩, .regular ⟨.polynomial 20,[17],⟨areaIndex (2,5,9),false,(311319/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (0,2,5),true,(184889/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[172, 33, 6, 199, 17, 196, 195],⟨areaIndex (2,3,7),true,(181281/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(181281/1000000)⟩, ⟨areaIndex (0,2,5),true,(184889/500000)⟩, ⟨areaIndex (2,5,9),false,(311319/500000)⟩,
   ⟨areaIndex (2,5,7),true,(16049/50000)⟩, ⟨areaIndex (2,4,8),true,(349713/1000000)⟩, ⟨areaIndex (2,4,8),false,(638983/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(40923/100000)⟩, ⟨areaIndex (1,5,7),true,(17997/62500)⟩, ⟨areaIndex (0,4,5),true,(184889/500000)⟩,
   ⟨areaIndex (4,7,8),true,(97633/1000000)⟩, ⟨areaIndex (1,3,7),true,(17691/125000)⟩, ⟨areaIndex (3,5,7),true,(149251/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[146, 11, 3, 0, 146],⟨areaIndex (3,5,7),false,(404739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[147, 30, 192, 7, 2, 211],⟨areaIndex (0,5,8),true,(128511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[24, 188, 14, 2, 28, 192, 17],⟨areaIndex (4,5,7),true,(1531/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[173, 0, 6, 165, 219, 28, 218],⟨areaIndex (0,1,7),true,(99717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[174, 19, 195, 8, 169, 177],⟨areaIndex (1,4,8),false,(614459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[10, 14, 17, 167, 200, 193, 26],⟨areaIndex (3,7,9),true,(33681/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[175, 189, 18, 197, 202, 17],⟨areaIndex (3,5,8),true,(3517/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[176, 190, 19, 198, 33, 4],⟨areaIndex (4,5,8),true,(148289/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 191],⟨areaIndex (1,4,5),true,(697483/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 192],⟨areaIndex (2,4,5),true,(697483/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 217, 210],⟨areaIndex (0,1,4),true,(192717/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 25, 194],⟨areaIndex (0,5,7),true,(78813/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(78813/250000)⟩, ⟨areaIndex (0,1,4),true,(192717/500000)⟩, ⟨areaIndex (2,4,5),true,(697483/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(697483/1000000)⟩, ⟨areaIndex (4,5,8),true,(148289/1000000)⟩, ⟨areaIndex (3,5,8),true,(3517/25000)⟩,
   ⟨areaIndex (3,7,9),true,(33681/250000)⟩, ⟨areaIndex (1,4,8),false,(614459/1000000)⟩, ⟨areaIndex (0,1,7),true,(99717/500000)⟩,
   ⟨areaIndex (4,5,7),true,(1531/8000)⟩, ⟨areaIndex (0,5,8),true,(128511/1000000)⟩, ⟨areaIndex (3,5,7),false,(404739/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[158, 203, 5],⟨areaIndex (2,3,8),false,(16833/25000)⟩⟩, .regular ⟨.polynomial 23,[183, 204, 5],⟨areaIndex (2,4,8),false,(31949/50000)⟩⟩,
   .regular ⟨.polynomial 24,[200, 8, 195],⟨areaIndex (3,8,9),true,(80181/250000)⟩⟩, .regular ⟨.polynomial 25,[12, 199, 197],⟨areaIndex (4,5,9),true,(3019/8000)⟩⟩,
   .regular ⟨.polynomial 1,[232, 6, 17, 181, 195],⟨areaIndex (1,2,5),true,(67423/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 212, 220, 213, 19],⟨areaIndex (1,2,3),true,(619/5000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 11, 228, 209, 164],⟨areaIndex (0,5,8),true,(64257/500000)⟩⟩, .regular ⟨.polynomial 27,[2, 11, 10, 210, 189],⟨areaIndex (1,5,8),true,(24101/250000)⟩⟩,
   .regular ⟨.polynomial 39,[229, 203, 8, 206, 19],⟨areaIndex (0,7,8),true,(93807/1000000)⟩⟩, .regular ⟨.polynomial 36,[31, 204, 28, 207, 20],⟨areaIndex (1,7,8),true,(24671/250000)⟩⟩,
   .regular ⟨.polynomial 9,[25, 228, 205, 234, 213, 229, 197],⟨areaIndex (2,7,8),true,(134981/1000000)⟩⟩, .regular ⟨.polynomial 11,[206, 225, 209, 14, 16, 223, 18],⟨areaIndex (3,5,7),true,(149257/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(149257/1000000)⟩, ⟨areaIndex (2,7,8),true,(134981/1000000)⟩, ⟨areaIndex (1,7,8),true,(24671/250000)⟩,
   ⟨areaIndex (0,7,8),true,(93807/1000000)⟩, ⟨areaIndex (1,5,8),true,(24101/250000)⟩, ⟨areaIndex (0,5,8),true,(64257/500000)⟩,
   ⟨areaIndex (1,2,3),true,(619/5000)⟩, ⟨areaIndex (1,2,5),true,(67423/500000)⟩, ⟨areaIndex (4,5,9),true,(3019/8000)⟩,
   ⟨areaIndex (3,8,9),true,(80181/250000)⟩, ⟨areaIndex (2,4,8),false,(31949/50000)⟩, ⟨areaIndex (2,3,8),false,(16833/25000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[226, 27, 213, 7, 224, 220, 194],⟨areaIndex (1,3,7),true,(35383/250000)⟩⟩, .regular ⟨.polynomial 14,[222, 208, 215, 2, 15, 211, 171],⟨areaIndex (4,7,8),true,(48817/500000)⟩⟩,
   .regular ⟨.polynomial 28,[232, 7, 18],⟨areaIndex (0,4,5),true,(369803/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 5, 210],⟨areaIndex (1,5,7),true,(36011/125000)⟩⟩,
   .regular ⟨.polynomial 16,[28, 5, 214],⟨areaIndex (2,3,8),true,(204631/500000)⟩⟩, .regular ⟨.polynomial 31,[191, 6, 3],⟨areaIndex (2,4,8),true,(69943/200000)⟩⟩,
   .regular ⟨.polynomial 18,[221, 7, 213],⟨areaIndex (2,5,7),true,(320981/1000000)⟩⟩, .regular ⟨.polynomial 20,[15],⟨areaIndex (2,5,9),false,(4981/8000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (0,2,5),true,(369803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[206, 30, 5, 233, 15, 230, 229],⟨areaIndex (2,3,7),true,(90643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[180, 10, 3, 0, 180],⟨areaIndex (3,5,7),false,(404733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[181, 28, 226, 6, 2, 245],⟨areaIndex (0,5,8),true,(64259/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(64259/500000)⟩, ⟨areaIndex (3,5,7),false,(404733/1000000)⟩, ⟨areaIndex (2,3,7),true,(90643/500000)⟩,
   ⟨areaIndex (0,2,5),true,(369803/1000000)⟩, ⟨areaIndex (2,5,9),false,(4981/8000)⟩, ⟨areaIndex (2,5,7),true,(320981/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(69943/200000)⟩, ⟨areaIndex (2,3,8),true,(204631/500000)⟩, ⟨areaIndex (1,5,7),true,(36011/125000)⟩,
   ⟨areaIndex (0,4,5),true,(369803/1000000)⟩, ⟨areaIndex (4,7,8),true,(48817/500000)⟩, ⟨areaIndex (1,3,7),true,(35383/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[23, 222, 13, 2, 26, 226, 28],⟨areaIndex (4,5,7),true,(95689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[207, 0, 6, 199, 253, 26, 252],⟨areaIndex (0,1,7),true,(199633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, true⟩,[208, 30, 229, 8, 203, 211],⟨areaIndex (1,4,8),false,(122891/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[25, 13, 16, 201, 234, 227, 24],⟨areaIndex (3,7,9),true,(33683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[209, 223, 17, 231, 236, 16],⟨areaIndex (3,5,8),true,(140681/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 224],⟨areaIndex (1,4,5),true,(174371/250000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 225],⟨areaIndex (2,4,5),true,(174371/250000)⟩⟩, .regular ⟨.polynomial 0,[5, 250, 243],⟨areaIndex (0,1,4),true,(385633/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 23, 227],⟨areaIndex (0,5,7),true,(12613/40000)⟩⟩, .regular ⟨.polynomial 40,[11, 22, 231],⟨areaIndex (2,3,8),true,(409267/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[232, 6, 227],⟨areaIndex (3,8,9),true,(80183/250000)⟩⟩, .regular ⟨.polynomial 1,[263, 4, 14, 212, 226],⟨areaIndex (1,2,5),true,(2697/20000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(2697/20000)⟩, ⟨areaIndex (3,8,9),true,(80183/250000)⟩, ⟨areaIndex (2,3,8),true,(409267/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(12613/40000)⟩, ⟨areaIndex (0,1,4),true,(385633/1000000)⟩, ⟨areaIndex (2,4,5),true,(174371/250000)⟩,
   ⟨areaIndex (1,4,5),true,(174371/250000)⟩, ⟨areaIndex (3,5,8),true,(140681/1000000)⟩, ⟨areaIndex (3,7,9),true,(33683/250000)⟩,
   ⟨areaIndex (1,4,8),false,(122891/200000)⟩, ⟨areaIndex (0,1,7),true,(199633/1000000)⟩, ⟨areaIndex (4,5,7),true,(95689/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 3,[0, 243, 251, 244, 16],⟨areaIndex (1,2,3),true,(123803/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 41, 7, 240, 219],⟨areaIndex (1,5,8),true,(19281/200000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 233, 241, 13, 219],⟨areaIndex (4,5,8),true,(14829/100000)⟩⟩, .regular ⟨.polynomial 39,[260, 234, 6, 237, 16],⟨areaIndex (0,7,8),true,(3753/40000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 235, 24, 238, 17],⟨areaIndex (1,7,8),true,(49359/500000)⟩⟩, .regular ⟨.polynomial 11,[236, 255, 239, 11, 12, 253, 14],⟨areaIndex (3,5,7),true,(149259/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[260, 18, 3],⟨areaIndex (0,4,5),true,(23113/62500)⟩⟩, .regular ⟨.polynomial 29,[5, 2, 238],⟨areaIndex (1,5,7),true,(288123/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[226, 247, 5],⟨areaIndex (2,4,8),false,(638979/1000000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (0,2,5),true,(23113/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[231, 21, 2, 258, 9, 255, 254],⟨areaIndex (2,3,7),true,(181287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[205, 5, 28, 0, 205],⟨areaIndex (3,5,7),false,(101183/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(101183/250000)⟩, ⟨areaIndex (2,3,7),true,(181287/1000000)⟩, ⟨areaIndex (0,2,5),true,(23113/62500)⟩,
   ⟨areaIndex (2,4,8),false,(638979/1000000)⟩, ⟨areaIndex (1,5,7),true,(288123/1000000)⟩, ⟨areaIndex (0,4,5),true,(23113/62500)⟩,
   ⟨areaIndex (3,5,7),true,(149259/1000000)⟩, ⟨areaIndex (1,7,8),true,(49359/500000)⟩, ⟨areaIndex (0,7,8),true,(3753/40000)⟩,
   ⟨areaIndex (4,5,8),true,(14829/100000)⟩, ⟨areaIndex (1,5,8),true,(19281/200000)⟩, ⟨areaIndex (1,2,3),true,(123803/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[206, 19, 251, 14, 2, 270],⟨areaIndex (0,5,8),true,(128519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[231, 24, 30, 223, 277, 17, 276],⟨areaIndex (0,1,7),true,(39941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[5, 36, 39, 224, 257, 250, 15],⟨areaIndex (3,7,9),true,(67367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[232, 246, 40, 254, 259, 9],⟨areaIndex (3,5,8),true,(70341/500000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 271, 264],⟨areaIndex (0,1,4),true,(77141/200000)⟩⟩, .regular ⟨.polynomial 37,[4, 13, 248],⟨areaIndex (0,5,7),true,(19709/62500)⟩⟩,
   .regular ⟨.polynomial 34,[212, 257, 2],⟨areaIndex (2,3,8),false,(336659/500000)⟩⟩, .regular ⟨.polynomial 24,[253, 4, 248],⟨areaIndex (3,8,9),true,(160367/500000)⟩⟩,
   .regular ⟨.polynomial 39,[277, 251, 2, 254, 8],⟨areaIndex (0,7,8),true,(93829/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 0, 252],⟨areaIndex (0,5,7),true,(78837/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[3, 256, 47, 11, 27, 260, 19],⟨areaIndex (4,5,7),true,(191379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[241, 0, 40, 233, 287, 6, 286],⟨areaIndex (0,1,7),true,(199731/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(199731/1000000)⟩, ⟨areaIndex (4,5,7),true,(191379/1000000)⟩, ⟨areaIndex (0,5,7),true,(78837/250000)⟩,
   ⟨areaIndex (0,7,8),true,(93829/1000000)⟩, ⟨areaIndex (3,8,9),true,(160367/500000)⟩, ⟨areaIndex (2,3,8),false,(336659/500000)⟩,
   ⟨areaIndex (0,5,7),true,(19709/62500)⟩, ⟨areaIndex (0,1,4),true,(77141/200000)⟩, ⟨areaIndex (3,5,8),true,(70341/500000)⟩,
   ⟨areaIndex (3,7,9),true,(67367/500000)⟩, ⟨areaIndex (0,1,7),true,(39941/200000)⟩, ⟨areaIndex (0,5,8),true,(128519/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 0,[0, 279, 272],⟨areaIndex (0,1,4),true,(385731/1000000)⟩⟩, .regular ⟨.polynomial 39,[282, 256, 3, 259, 13],⟨areaIndex (0,7,8),true,(9383/100000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 0, 257],⟨areaIndex (0,5,7),true,(315349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[245, 4, 44, 237, 291, 2, 290],⟨areaIndex (0,1,7),true,(199741/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 283, 276],⟨areaIndex (0,1,4),true,(385741/1000000)⟩⟩, .regular ⟨.polynomial 39,[286, 260, 2, 263, 17],⟨areaIndex (0,7,8),true,(93831/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[287, 0, 264],⟨areaIndex (0,3,8),true,(279831/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(279831/1000000)⟩, ⟨areaIndex (0,7,8),true,(93831/1000000)⟩, ⟨areaIndex (0,1,4),true,(385741/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(199741/1000000)⟩, ⟨areaIndex (0,5,7),true,(315349/1000000)⟩, ⟨areaIndex (0,7,8),true,(9383/100000)⟩,
   ⟨areaIndex (0,1,4),true,(385731/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(385741/1000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(108717/125000)⟩, ⟨areaIndex (0,3,8),true,(279831/1000000)⟩, ⟨areaIndex (0,5,8),true,(128519/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(93831/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(174371/250000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(320981/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(160367/500000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpppmStage0
