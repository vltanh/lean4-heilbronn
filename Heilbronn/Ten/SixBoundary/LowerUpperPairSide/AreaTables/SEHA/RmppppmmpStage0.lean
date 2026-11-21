module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(38561/62500)), ((21139/200000),(562119/1000000)), ((28597/50000),(881577/1000000)), ((238133/500000),(907/1000)), ((28597/50000),(881577/1000000)), ((502887/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((72067/200000),(788577/1000000)), ((258329/1000000),(752683/1000000)), ((113867/1000000),(538171/1000000)), ((84759/250000),(418073/500000)), ((146209/200000),(1)), ((119863/1000000),(546699/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(37036951303/50000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(47340479/50000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(109081810981/125000000000)⟩, ⟨areaIndex (0,1,4),false,(23725528719/31250000000)⟩, ⟨areaIndex (0,1,3),false,(97500500107/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(15918189019/125000000000)⟩, ⟨areaIndex (0,2,4),true,(28597/50000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (37036951303/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (47340479/50000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (109081810981/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (23725528719/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (97500500107/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (15918189019/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (28597/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 1 2 3 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 2 4 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 2 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 7 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 1 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 3 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 5 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,5,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (4,5,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,1,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,5,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,5,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,8,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 4 3 5 7 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 0 1 3 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 5 0 3 4 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 0 3 8 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 1 3 8 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 3 8 2 4 5 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 5 9 1 2 4 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 9 0 2 4 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,5,8,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,5,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,4,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (0,5,9) 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (1,5,9) 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (2,4,8) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 4 7 2 3 5 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 5 9 2 3 4 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 5 9 2 4 7 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,3,5,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (0,2,3) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 7 9 0 2 3 5

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 5 0 3 4 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 3 7 0 2 4 5

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 5 9 0 2 4 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,2,3,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 2 5 0 4 7 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (0,3,4,7)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,5,7,8)

def clause77 : Clause := [(relation77.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 30, 29],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[58, 50, 56, 54, 11],⟨areaIndex (0,2,5),true,(20847/200000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 33, 0, 44, 10],⟨areaIndex (1,2,5),true,(531/5000)⟩⟩, .regular ⟨.polynomial 3,[56, 32, 1, 33, 4],⟨areaIndex (0,2,7),true,(96001/500000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 33, 37, 34, 5],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩, .regular ⟨.polynomial 5,[39, 32, 37, 36, 7],⟨areaIndex (2,4,9),true,(12883/125000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 44, 56, 45, 17],⟨areaIndex (3,5,7),true,(11601/100000)⟩⟩, .regular ⟨.polynomial 7,[40, 20, 35, 29, 7],⟨areaIndex (3,5,8),true,(1527/12500)⟩⟩,
   .regular ⟨.polynomial 8,[39, 21, 36, 26, 8],⟨areaIndex (4,5,8),true,(1527/12500)⟩⟩, .regular ⟨.polynomial 9,[46, 38, 45, 39, 8],⟨areaIndex (1,2,7),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 67, 39, 66, 5, 65, 12],⟨areaIndex (0,1,7),true,(104481/1000000)⟩⟩, .regular ⟨.polynomial 11,[42, 61, 40, 63, 41, 62, 20],⟨areaIndex (4,5,7),true,(18051/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(18051/125000)⟩, ⟨areaIndex (0,1,7),true,(104481/1000000)⟩, ⟨areaIndex (1,2,7),true,(101837/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(1527/12500)⟩, ⟨areaIndex (3,5,8),true,(1527/12500)⟩, ⟨areaIndex (3,5,7),true,(11601/100000)⟩,
   ⟨areaIndex (2,4,9),true,(12883/125000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (0,2,7),true,(96001/500000)⟩,
   ⟨areaIndex (1,2,5),true,(531/5000)⟩, ⟨areaIndex (0,2,5),true,(20847/200000)⟩, ⟨areaIndex (4,5,7),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 59, 27, 65, 40, 60, 17],⟨areaIndex (2,7,8),true,(5657/50000)⟩⟩, .regular ⟨.polynomial 13,[41, 59, 26, 66, 40, 60, 18],⟨areaIndex (2,8,9),true,(67717/500000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 59, 40, 10, 45, 64, 16],⟨areaIndex (0,4,7),true,(121923/1000000)⟩⟩, .regular ⟨.polynomial 15,[55, 59, 41, 69, 54, 62, 18],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩,
   .regular ⟨.polynomial 16,[67, 46, 61, 50, 66, 47, 24],⟨areaIndex (3,5,7),true,(70061/500000)⟩⟩, .regular ⟨.polynomial 17,[62, 11, 31, 70, 60, 47, 18],⟨areaIndex (0,7,9),true,(24477/200000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 68, 56],⟨areaIndex (0,1,3),true,(290481/1000000)⟩⟩, .regular ⟨.polynomial 19,[69, 1, 39],⟨areaIndex (0,3,9),true,(61677/200000)⟩⟩,
   .regular ⟨.polynomial 20,[67, 64, 11],⟨areaIndex (0,4,5),true,(963/3125)⟩⟩, .regular ⟨.polynomial 21,[11, 58, 51],⟨areaIndex (1,2,4),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 9, 43],⟨areaIndex (2,3,8),true,(31683/100000)⟩⟩, .regular ⟨.polynomial 23,[51, 10, 38],⟨areaIndex (2,5,7),true,(14957/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(14957/50000)⟩, ⟨areaIndex (2,3,8),true,(31683/100000)⟩, ⟨areaIndex (1,2,4),true,(287837/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(963/3125)⟩, ⟨areaIndex (0,3,9),true,(61677/200000)⟩, ⟨areaIndex (0,1,3),true,(290481/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(24477/200000)⟩, ⟨areaIndex (3,5,7),true,(70061/500000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩,
   ⟨areaIndex (0,4,7),true,(121923/1000000)⟩, ⟨areaIndex (2,8,9),true,(67717/500000)⟩, ⟨areaIndex (2,7,8),true,(5657/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52, 10, 37],⟨areaIndex (2,5,9),true,(160717/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 45, 39],⟨areaIndex (3,5,9),true,(163061/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 43, 40],⟨areaIndex (4,5,9),true,(41301/125000)⟩⟩, .regular ⟨.polynomial 27,[58],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(83699/125000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (4,5,9),false,(339283/500000)⟩⟩,
   .regular ⟨.polynomial 29,[9],⟨areaIndex (0,2,5),true,(963/3125)⟩⟩, .regular ⟨.polynomial 30,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[63],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[44, 71, 83, 22, 88, 37],⟨areaIndex (1,5,7),false,(371483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[43, 29, 84, 30, 13, 65, 60],⟨areaIndex (4,5,7),true,(9217/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[43, 65, 20, 31, 15, 67, 58],⟨areaIndex (3,7,9),true,(115721/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(115721/1000000)⟩, ⟨areaIndex (4,5,7),true,(9217/50000)⟩, ⟨areaIndex (1,5,7),false,(371483/500000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(963/3125)⟩,
   ⟨areaIndex (4,5,9),false,(339283/500000)⟩, ⟨areaIndex (2,5,9),false,(83699/125000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (4,5,9),true,(41301/125000)⟩, ⟨areaIndex (3,5,9),true,(163061/500000)⟩, ⟨areaIndex (2,5,9),true,(160717/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[42, 0, 18, 86, 83, 60, 52],⟨areaIndex (4,7,8),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[42, 28, 81, 84, 94, 15, 34],⟨areaIndex (1,2,8),true,(23587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[43, 29, 82, 85, 19, 78, 77],⟨areaIndex (1,3,8),true,(330549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[44, 30, 83, 86, 28, 76, 75],⟨areaIndex (1,7,8),true,(117101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[45, 31, 84, 87, 90, 65, 23],⟨areaIndex (3,7,8),true,(12331/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[45, 24, 77, 79, 82, 73, 16],⟨areaIndex (2,7,9),true,(22891/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[46, 34, 77, 3, 83, 74, 17],⟨areaIndex (2,8,9),true,(84629/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[9, 58, 3, 78, 83, 69, 68],⟨areaIndex (3,4,8),true,(58141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 27, 20, 39, 101, 25, 99],⟨areaIndex (0,1,7),true,(158131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 37, 73, 22, 79, 46],⟨areaIndex (2,4,8),false,(330153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[47, 11, 22, 76, 99, 15],⟨areaIndex (0,2,7),true,(226581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 10, 34, 77, 79, 70, 66],⟨areaIndex (3,7,9),true,(29799/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(29799/250000)⟩, ⟨areaIndex (0,2,7),true,(226581/1000000)⟩, ⟨areaIndex (2,4,8),false,(330153/500000)⟩,
   ⟨areaIndex (0,1,7),true,(158131/1000000)⟩, ⟨areaIndex (3,4,8),true,(58141/500000)⟩, ⟨areaIndex (2,8,9),true,(84629/500000)⟩,
   ⟨areaIndex (2,7,9),true,(22891/200000)⟩, ⟨areaIndex (3,7,8),true,(12331/125000)⟩, ⟨areaIndex (1,7,8),true,(117101/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(330549/1000000)⟩, ⟨areaIndex (1,2,8),true,(23587/200000)⟩, ⟨areaIndex (4,7,8),true,(4599/40000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[19, 61, 5, 76, 16, 80],⟨areaIndex (2,3,8),false,(80267/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[20, 62, 6, 77, 50, 43],⟨areaIndex (2,4,8),false,(622377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[21, 63, 7, 78, 83, 24],⟨areaIndex (3,5,8),true,(28337/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[22, 64, 8, 79, 82, 24],⟨areaIndex (4,5,8),true,(3557/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[23, 65, 9, 80, 24, 22],⟨areaIndex (4,8,9),false,(266287/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 65, 70, 16, 31, 15, 94],⟨areaIndex (1,2,7),true,(131377/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 69],⟨areaIndex (1,3,5),true,(349249/500000)⟩⟩, .regular ⟨.polynomial 33,[14, 70],⟨areaIndex (2,3,5),true,(349249/500000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 71],⟨areaIndex (2,4,5),true,(28593/40000)⟩⟩, .regular ⟨.polynomial 35,[12, 107, 95],⟨areaIndex (0,1,3),true,(344131/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[42, 102, 7],⟨areaIndex (0,3,5),true,(17357/50000)⟩⟩, .regular ⟨.polynomial 37,[109, 41, 11],⟨areaIndex (0,3,9),true,(334581/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(334581/1000000)⟩, ⟨areaIndex (0,3,5),true,(17357/50000)⟩, ⟨areaIndex (0,1,3),true,(344131/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(28593/40000)⟩, ⟨areaIndex (2,3,5),true,(349249/500000)⟩, ⟨areaIndex (1,3,5),true,(349249/500000)⟩,
   ⟨areaIndex (1,2,7),true,(131377/1000000)⟩, ⟨areaIndex (4,8,9),false,(266287/500000)⟩, ⟨areaIndex (4,5,8),true,(3557/25000)⟩,
   ⟨areaIndex (3,5,8),true,(28337/200000)⟩, ⟨areaIndex (2,4,8),false,(622377/1000000)⟩, ⟨areaIndex (2,3,8),false,(80267/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[107, 104, 8],⟨areaIndex (0,4,5),true,(8207/25000)⟩⟩, .regular ⟨.polynomial 39,[7, 98, 91],⟨areaIndex (1,2,4),true,(317377/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[90, 19, 75],⟨areaIndex (2,5,9),true,(177629/500000)⟩⟩, .regular ⟨.polynomial 41,[46, 15, 77],⟨areaIndex (3,5,9),true,(176159/500000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 16, 76],⟨areaIndex (3,8,9),true,(77711/250000)⟩⟩, .regular ⟨.polynomial 43,[30, 82, 79],⟨areaIndex (4,5,9),true,(18517/50000)⟩⟩,
   .regular ⟨.polynomial 2,[123, 9, 35, 4, 74],⟨areaIndex (1,2,5),true,(186349/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 99, 108, 101, 39],⟨areaIndex (1,2,3),true,(132449/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[102, 44, 12, 98, 69],⟨areaIndex (2,3,7),true,(11387/100000)⟩⟩, .regular ⟨.polynomial 5,[103, 6, 101, 12, 37],⟨areaIndex (2,4,9),true,(119679/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 96, 11, 110, 74],⟨areaIndex (0,3,4),true,(26027/200000)⟩⟩, .regular ⟨.polynomial 46,[3, 94, 111, 103, 38],⟨areaIndex (1,3,9),true,(15631/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(15631/125000)⟩, ⟨areaIndex (0,3,4),true,(26027/200000)⟩, ⟨areaIndex (2,4,9),true,(119679/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(11387/100000)⟩, ⟨areaIndex (1,2,3),true,(132449/1000000)⟩, ⟨areaIndex (1,2,5),true,(186349/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(18517/50000)⟩, ⟨areaIndex (3,8,9),true,(77711/250000)⟩, ⟨areaIndex (3,5,9),true,(176159/500000)⟩,
   ⟨areaIndex (2,5,9),true,(177629/500000)⟩, ⟨areaIndex (1,2,4),true,(317377/1000000)⟩, ⟨areaIndex (0,4,5),true,(8207/25000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[5, 21, 17, 100, 40],⟨areaIndex (1,5,8),true,(100731/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 9, 18, 10, 41],⟨areaIndex (1,5,9),true,(43247/125000)⟩⟩,
   .regular ⟨.polynomial 7,[18, 87, 102, 10, 45],⟨areaIndex (3,5,8),true,(36487/250000)⟩⟩, .regular ⟨.polynomial 8,[18, 88, 103, 9, 46],⟨areaIndex (4,5,8),true,(150719/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[52, 123, 91, 129, 104, 61, 81],⟨areaIndex (2,7,8),true,(5951/50000)⟩⟩, .regular ⟨.polynomial 49,[92, 111, 36, 20, 2, 107, 27],⟨areaIndex (3,5,7),true,(30561/200000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 54, 116, 47, 128, 11, 46],⟨areaIndex (0,1,7),true,(164203/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 107, 35, 48, 126, 23, 80],⟨areaIndex (0,3,8),true,(128061/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 17, 15, 49, 20, 108, 48],⟨areaIndex (0,8,9),true,(190077/1000000)⟩⟩, .regular ⟨.polynomial 53,[42, 18, 16, 14, 9, 109, 49],⟨areaIndex (1,8,9),true,(206157/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[25, 41, 58, 38, 112, 7, 33],⟨areaIndex (4,5,7),true,(92561/500000)⟩⟩, .regular ⟨.polynomial 55,[21, 97, 113, 9, 120, 20, 53],⟨areaIndex (1,2,7),true,(34901/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(34901/250000)⟩, ⟨areaIndex (4,5,7),true,(92561/500000)⟩, ⟨areaIndex (1,8,9),true,(206157/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(190077/1000000)⟩, ⟨areaIndex (0,3,8),true,(128061/1000000)⟩, ⟨areaIndex (0,1,7),true,(164203/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(30561/200000)⟩, ⟨areaIndex (2,7,8),true,(5951/50000)⟩, ⟨areaIndex (4,5,8),true,(150719/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(36487/250000)⟩, ⟨areaIndex (1,5,9),true,(43247/125000)⟩, ⟨areaIndex (1,5,8),true,(100731/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[137, 98, 23, 42, 53, 101, 85],⟨areaIndex (0,7,9),true,(16933/125000)⟩⟩, .regular ⟨.polynomial 18,[6, 135, 123],⟨areaIndex (0,1,3),true,(350203/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[133, 130, 10],⟨areaIndex (0,4,5),true,(336719/1000000)⟩⟩, .regular ⟨.polynomial 57,[131, 6, 100],⟨areaIndex (0,5,9),true,(376077/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 125, 118],⟨areaIndex (1,2,4),true,(81401/250000)⟩⟩, .regular ⟨.polynomial 58,[16, 49, 104],⟨areaIndex (1,5,7),true,(19427/62500)⟩⟩,
   .regular ⟨.polynomial 22,[21, 13, 49],⟨areaIndex (2,3,8),true,(165769/500000)⟩⟩, .regular ⟨.polynomial 59,[121, 14, 54],⟨areaIndex (2,4,8),true,(65399/200000)⟩⟩,
   .regular ⟨.polynomial 23,[120, 15, 107],⟨areaIndex (2,5,7),true,(15251/50000)⟩⟩, .regular ⟨.polynomial 25,[15, 45, 107],⟨areaIndex (3,5,9),true,(365001/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 111, 108],⟨areaIndex (4,5,9),true,(185561/500000)⟩⟩, .regular ⟨.polynomial 27,[38],⟨areaIndex (2,4,9),false,(11407/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(11407/40000)⟩, ⟨areaIndex (4,5,9),true,(185561/500000)⟩, ⟨areaIndex (3,5,9),true,(365001/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(15251/50000)⟩, ⟨areaIndex (2,4,8),true,(65399/200000)⟩, ⟨areaIndex (2,3,8),true,(165769/500000)⟩,
   ⟨areaIndex (1,5,7),true,(19427/62500)⟩, ⟨areaIndex (1,2,4),true,(81401/250000)⟩, ⟨areaIndex (0,5,9),true,(376077/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(336719/1000000)⟩, ⟨areaIndex (0,1,3),true,(350203/1000000)⟩, ⟨areaIndex (0,7,9),true,(16933/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[26],⟨areaIndex (2,4,5),false,(880321/1000000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,5,9),false,(314439/500000)⟩⟩,
   .regular ⟨.polynomial 28,[35],⟨areaIndex (4,5,9),false,(322371/500000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (0,2,5),true,(336719/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[43],⟨areaIndex (2,3,4),false,(11407/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[110, 32, 151, 54, 148, 9, 57],⟨areaIndex (4,7,8),true,(61991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[107, 26, 146, 149, 159, 13, 35],⟨areaIndex (1,2,8),true,(33017/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[108, 27, 147, 150, 17, 143, 48],⟨areaIndex (1,3,8),true,(343111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[109, 28, 148, 151, 25, 141, 14],⟨areaIndex (1,7,8),true,(6647/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[110, 29, 149, 152, 155, 130, 27],⟨areaIndex (3,7,8),true,(12521/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[110, 28, 16, 144, 147, 138, 43],⟨areaIndex (2,7,9),true,(1838/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[111, 32, 34, 3, 148, 139, 44],⟨areaIndex (2,8,9),true,(45969/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(45969/250000)⟩, ⟨areaIndex (2,7,9),true,(1838/15625)⟩, ⟨areaIndex (3,7,8),true,(12521/125000)⟩,
   ⟨areaIndex (1,7,8),true,(6647/50000)⟩, ⟨areaIndex (1,3,8),true,(343111/1000000)⟩, ⟨areaIndex (1,2,8),true,(33017/250000)⟩,
   ⟨areaIndex (4,7,8),true,(61991/500000)⟩, ⟨areaIndex (2,3,4),false,(11407/40000)⟩, ⟨areaIndex (0,2,5),true,(336719/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(322371/500000)⟩, ⟨areaIndex (2,5,9),false,(314439/500000)⟩, ⟨areaIndex (2,4,5),false,(880321/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[76, 30, 15, 39, 165, 22, 163],⟨areaIndex (0,1,7),true,(22437/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[77, 34, 137, 18, 42, 54],⟨areaIndex (1,5,8),true,(101607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[61, 4, 33, 41, 53, 136, 34],⟨areaIndex (4,5,7),true,(100117/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[14, 0, 18, 141, 164, 11],⟨areaIndex (0,2,7),true,(116871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[62, 10, 35, 142, 144, 135, 47],⟨areaIndex (3,7,9),true,(125551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 126, 5, 141, 13, 25],⟨areaIndex (0,5,8),true,(105409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 127, 6, 142, 82, 146],⟨areaIndex (2,3,8),false,(624989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 128, 7, 143, 18, 45],⟨areaIndex (2,4,8),false,(120451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 129, 8, 144, 60, 22],⟨areaIndex (3,5,8),true,(19659/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 130, 9, 145, 60, 22],⟨areaIndex (4,5,8),true,(10037/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[20, 131, 10, 146, 22, 19],⟨areaIndex (4,8,9),false,(496223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 131, 136, 17, 30, 16, 160],⟨areaIndex (1,2,7),true,(28783/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(28783/200000)⟩, ⟨areaIndex (4,8,9),false,(496223/1000000)⟩, ⟨areaIndex (4,5,8),true,(10037/62500)⟩,
   ⟨areaIndex (3,5,8),true,(19659/125000)⟩, ⟨areaIndex (2,4,8),false,(120451/200000)⟩, ⟨areaIndex (2,3,8),false,(624989/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(105409/1000000)⟩, ⟨areaIndex (3,7,9),true,(125551/1000000)⟩, ⟨areaIndex (0,2,7),true,(116871/500000)⟩,
   ⟨areaIndex (4,5,7),true,(100117/500000)⟩, ⟨areaIndex (1,5,8),true,(101607/1000000)⟩, ⟨areaIndex (0,1,7),true,(22437/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 32,[14, 135],⟨areaIndex (1,3,5),true,(350009/500000)⟩⟩, .regular ⟨.polynomial 33,[15, 136],⟨areaIndex (2,3,5),true,(350009/500000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 137],⟨areaIndex (2,4,5),true,(90479/125000)⟩⟩, .regular ⟨.polynomial 35,[14, 173, 161],⟨areaIndex (0,1,3),true,(45687/125000)⟩⟩,
   .regular ⟨.polynomial 36,[44, 10, 7],⟨areaIndex (0,3,5),true,(195371/500000)⟩⟩, .regular ⟨.polynomial 37,[175, 40, 12],⟨areaIndex (0,3,9),true,(70803/200000)⟩⟩,
   .regular ⟨.polynomial 38,[173, 12, 8],⟨areaIndex (0,4,5),true,(359001/1000000)⟩⟩, .regular ⟨.polynomial 60,[13, 46, 140],⟨areaIndex (0,5,9),true,(194243/500000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 165, 158],⟨areaIndex (1,2,4),true,(65983/200000)⟩⟩, .regular ⟨.polynomial 61,[19, 47, 142],⟨areaIndex (1,5,9),true,(100191/250000)⟩⟩,
   .regular ⟨.polynomial 62,[160, 53, 28],⟨areaIndex (2,4,8),true,(168001/500000)⟩⟩, .regular ⟨.polynomial 40,[159, 23, 144],⟨areaIndex (2,5,9),true,(92469/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(92469/250000)⟩, ⟨areaIndex (2,4,8),true,(168001/500000)⟩, ⟨areaIndex (1,5,9),true,(100191/250000)⟩,
   ⟨areaIndex (1,2,4),true,(65983/200000)⟩, ⟨areaIndex (0,5,9),true,(194243/500000)⟩, ⟨areaIndex (0,4,5),true,(359001/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(70803/200000)⟩, ⟨areaIndex (0,3,5),true,(195371/500000)⟩, ⟨areaIndex (0,1,3),true,(45687/125000)⟩,
   ⟨areaIndex (2,4,5),true,(90479/125000)⟩, ⟨areaIndex (2,3,5),true,(350009/500000)⟩, ⟨areaIndex (1,3,5),true,(350009/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 41,[54, 19, 146],⟨areaIndex (3,5,9),true,(92839/250000)⟩⟩, .regular ⟨.polynomial 42,[27, 20, 145],⟨areaIndex (3,8,9),true,(318719/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 151, 148],⟨areaIndex (4,5,9),true,(193117/500000)⟩⟩, .regular ⟨.polynomial 2,[192, 12, 35, 6, 143],⟨areaIndex (1,2,5),true,(20237/100000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 168, 177, 170, 40],⟨areaIndex (1,2,3),true,(146209/1000000)⟩⟩, .regular ⟨.polynomial 5,[171, 5, 169, 14, 105],⟨areaIndex (2,4,9),true,(122511/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 164, 13, 178, 142],⟨areaIndex (0,3,4),true,(144427/1000000)⟩⟩, .regular ⟨.polynomial 46,[2, 162, 179, 171, 38],⟨areaIndex (1,3,9),true,(138667/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[17, 163, 2, 166, 41],⟨areaIndex (2,3,4),true,(122079/1000000)⟩⟩, .regular ⟨.polynomial 64,[41, 154, 13, 169, 43],⟨areaIndex (0,5,8),true,(21449/200000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 25, 21, 170, 110],⟨areaIndex (1,5,8),true,(106867/1000000)⟩⟩, .regular ⟨.polynomial 7,[21, 156, 171, 10, 45],⟨areaIndex (3,5,8),true,(158437/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(158437/1000000)⟩, ⟨areaIndex (1,5,8),true,(106867/1000000)⟩, ⟨areaIndex (0,5,8),true,(21449/200000)⟩,
   ⟨areaIndex (2,3,4),true,(122079/1000000)⟩, ⟨areaIndex (1,3,9),true,(138667/1000000)⟩, ⟨areaIndex (0,3,4),true,(144427/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(122511/1000000)⟩, ⟨areaIndex (1,2,3),true,(146209/1000000)⟩, ⟨areaIndex (1,2,5),true,(20237/100000)⟩,
   ⟨areaIndex (4,5,9),true,(193117/500000)⟩, ⟨areaIndex (3,8,9),true,(318719/1000000)⟩, ⟨areaIndex (3,5,9),true,(92839/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 8,[21, 157, 172, 9, 46],⟨areaIndex (4,5,8),true,(164159/1000000)⟩⟩, .regular ⟨.polynomial 49,[160, 4, 39, 22, 1, 175, 29],⟨areaIndex (3,5,7),true,(81853/500000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 174, 102, 46, 193, 24, 49],⟨areaIndex (0,3,8),true,(133687/1000000)⟩⟩, .regular ⟨.polynomial 52,[0, 15, 13, 47, 21, 175, 115],⟨areaIndex (0,8,9),true,(209139/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[44, 16, 14, 12, 8, 176, 116],⟨areaIndex (1,8,9),true,(56313/250000)⟩⟩, .regular ⟨.polynomial 65,[16, 179, 17, 174, 181, 38, 117],⟨areaIndex (4,7,9),true,(48267/500000)⟩⟩,
   .regular ⟨.polynomial 55,[21, 164, 180, 20, 187, 18, 51],⟨areaIndex (1,2,7),true,(39687/250000)⟩⟩, .regular ⟨.polynomial 66,[10, 165, 176, 19, 181, 18, 52],⟨areaIndex (2,3,7),true,(124527/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[182, 165, 50, 20, 21, 166, 53],⟨areaIndex (2,7,8),true,(66503/500000)⟩⟩, .regular ⟨.polynomial 56,[206, 167, 26, 46, 53, 3, 56],⟨areaIndex (0,7,9),true,(36329/250000)⟩⟩,
   .regular ⟨.polynomial 20,[201, 12, 9],⟨areaIndex (0,4,5),true,(91101/250000)⟩⟩, .regular ⟨.polynomial 57,[13, 7, 168],⟨areaIndex (0,5,9),true,(51173/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(51173/125000)⟩, ⟨areaIndex (0,4,5),true,(91101/250000)⟩, ⟨areaIndex (0,7,9),true,(36329/250000)⟩,
   ⟨areaIndex (2,7,8),true,(66503/500000)⟩, ⟨areaIndex (2,3,7),true,(124527/1000000)⟩, ⟨areaIndex (1,2,7),true,(39687/250000)⟩,
   ⟨areaIndex (4,7,9),true,(48267/500000)⟩, ⟨areaIndex (1,8,9),true,(56313/250000)⟩, ⟨areaIndex (0,8,9),true,(209139/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(133687/1000000)⟩, ⟨areaIndex (3,5,7),true,(81853/500000)⟩, ⟨areaIndex (4,5,8),true,(164159/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[5, 193, 186],⟨areaIndex (1,2,4),true,(86187/250000)⟩⟩, .regular ⟨.polynomial 68,[161, 195, 11],⟨areaIndex (1,5,7),false,(146693/200000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 53, 173],⟨areaIndex (1,5,7),true,(332807/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 6, 53],⟨areaIndex (2,3,8),true,(357701/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[190, 7, 58],⟨areaIndex (2,4,8),true,(87497/250000)⟩⟩, .regular ⟨.polynomial 23,[189, 8, 176],⟨areaIndex (2,5,7),true,(159503/500000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 49, 176],⟨areaIndex (3,5,9),true,(382257/1000000)⟩⟩, .regular ⟨.polynomial 26,[52, 13, 177],⟨areaIndex (4,5,9),true,(48721/125000)⟩⟩,
   .regular ⟨.polynomial 27,[41],⟨areaIndex (2,4,9),false,(34521/125000)⟩⟩, .regular ⟨.polynomial 27,[27],⟨areaIndex (2,4,5),false,(877489/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (2,5,9),false,(76279/125000)⟩⟩, .regular ⟨.polynomial 28,[35],⟨areaIndex (4,5,9),false,(157531/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(157531/250000)⟩, ⟨areaIndex (2,5,9),false,(76279/125000)⟩, ⟨areaIndex (2,4,5),false,(877489/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(34521/125000)⟩, ⟨areaIndex (4,5,9),true,(48721/125000)⟩, ⟨areaIndex (3,5,9),true,(382257/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(159503/500000)⟩, ⟨areaIndex (2,4,8),true,(87497/250000)⟩, ⟨areaIndex (2,3,8),true,(357701/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(332807/1000000)⟩, ⟨areaIndex (1,5,7),false,(146693/200000)⟩, ⟨areaIndex (1,2,4),true,(86187/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 29,[13],⟨areaIndex (0,2,5),true,(91101/250000)⟩⟩, .regular ⟨.polynomial 31,[46],⟨areaIndex (2,3,4),false,(34521/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[179, 18, 220, 58, 217, 9, 126],⟨areaIndex (4,7,8),true,(126623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[176, 26, 29, 218, 47, 211, 50],⟨areaIndex (1,3,8),true,(173881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[177, 27, 30, 219, 63, 209, 13],⟨areaIndex (1,7,8),true,(140043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[178, 28, 31, 220, 223, 198, 27],⟨areaIndex (3,7,8),true,(50737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[178, 28, 15, 212, 215, 206, 42],⟨areaIndex (2,7,9),true,(23801/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[179, 31, 32, 3, 216, 207, 43],⟨areaIndex (2,8,9),true,(95121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 191, 3, 33, 216, 202, 201],⟨areaIndex (3,4,8),true,(116583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[145, 31, 15, 25, 234, 53, 232],⟨areaIndex (0,1,7),true,(188841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[146, 34, 206, 18, 42, 57],⟨areaIndex (1,5,8),true,(107127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[64, 5, 26, 27, 56, 205, 34],⟨areaIndex (4,5,7),true,(131/625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(131/625)⟩, ⟨areaIndex (1,5,8),true,(107127/1000000)⟩, ⟨areaIndex (0,1,7),true,(188841/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(116583/1000000)⟩, ⟨areaIndex (2,8,9),true,(95121/500000)⟩, ⟨areaIndex (2,7,9),true,(23801/200000)⟩,
   ⟨areaIndex (3,7,8),true,(50737/500000)⟩, ⟨areaIndex (1,7,8),true,(140043/1000000)⟩, ⟨areaIndex (1,3,8),true,(173881/500000)⟩,
   ⟨areaIndex (4,7,8),true,(126623/1000000)⟩, ⟨areaIndex (2,3,4),false,(34521/125000)⟩, ⟨areaIndex (0,2,5),true,(91101/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[14, 0, 18, 210, 233, 11],⟨areaIndex (0,2,7),true,(123273/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[65, 10, 28, 211, 213, 204, 47],⟨areaIndex (3,7,9),true,(25571/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 195, 6, 210, 13, 26],⟨areaIndex (0,5,8),true,(58963/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 196, 7, 211, 151, 215],⟨areaIndex (2,3,8),false,(154093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 197, 8, 212, 18, 46],⟨areaIndex (2,4,8),false,(295679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 198, 9, 213, 63, 22],⟨areaIndex (3,5,8),true,(164939/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 201],⟨areaIndex (1,3,5),true,(175331/250000)⟩⟩, .regular ⟨.polynomial 33,[13, 202],⟨areaIndex (2,3,5),true,(175331/250000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 203],⟨areaIndex (2,4,5),true,(726473/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 239, 227],⟨areaIndex (0,1,3),true,(374841/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[9, 240, 38],⟨areaIndex (0,2,3),true,(464073/1000000)⟩⟩, .regular ⟨.polynomial 36,[44, 8, 5],⟨areaIndex (0,3,5),true,(52069/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(52069/125000)⟩, ⟨areaIndex (0,2,3),true,(464073/1000000)⟩, ⟨areaIndex (0,1,3),true,(374841/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(726473/1000000)⟩, ⟨areaIndex (2,3,5),true,(175331/250000)⟩, ⟨areaIndex (1,3,5),true,(175331/250000)⟩,
   ⟨areaIndex (3,5,8),true,(164939/1000000)⟩, ⟨areaIndex (2,4,8),false,(295679/500000)⟩, ⟨areaIndex (2,3,8),false,(154093/250000)⟩,
   ⟨areaIndex (0,5,8),true,(58963/500000)⟩, ⟨areaIndex (3,7,9),true,(25571/200000)⟩, ⟨areaIndex (0,2,7),true,(123273/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 37,[242, 38, 10],⟨areaIndex (0,3,9),true,(366171/1000000)⟩⟩, .regular ⟨.polynomial 60,[10, 45, 206],⟨areaIndex (0,5,9),true,(84013/200000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 45, 207],⟨areaIndex (1,5,9),true,(425379/1000000)⟩⟩, .regular ⟨.polynomial 62,[225, 42, 24],⟨areaIndex (2,4,8),true,(352629/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[224, 20, 209],⟨areaIndex (2,5,9),true,(188121/500000)⟩⟩, .regular ⟨.polynomial 41,[51, 15, 211],⟨areaIndex (3,5,9),true,(384561/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 16, 210],⟨areaIndex (3,8,9),true,(322329/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 49, 213],⟨areaIndex (4,5,9),true,(199567/500000)⟩⟩,
   .regular ⟨.polynomial 2,[257, 11, 31, 43, 208],⟨areaIndex (1,2,5),true,(10957/50000)⟩⟩, .regular ⟨.polynomial 44,[44, 233, 242, 60, 36],⟨areaIndex (1,2,3),true,(39301/250000)⟩⟩,
   .regular ⟨.polynomial 5,[61, 5, 234, 13, 170],⟨areaIndex (2,4,9),true,(12513/100000)⟩⟩, .regular ⟨.polynomial 45,[13, 229, 11, 243, 207],⟨areaIndex (0,3,4),true,(76289/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(76289/500000)⟩, ⟨areaIndex (2,4,9),true,(12513/100000)⟩, ⟨areaIndex (1,2,3),true,(39301/250000)⟩,
   ⟨areaIndex (1,2,5),true,(10957/50000)⟩, ⟨areaIndex (4,5,9),true,(199567/500000)⟩, ⟨areaIndex (3,8,9),true,(322329/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(384561/1000000)⟩, ⟨areaIndex (2,5,9),true,(188121/500000)⟩, ⟨areaIndex (2,4,8),true,(352629/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(425379/1000000)⟩, ⟨areaIndex (0,5,9),true,(84013/200000)⟩, ⟨areaIndex (0,3,9),true,(366171/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[2, 227, 244, 236, 34],⟨areaIndex (1,3,9),true,(36723/250000)⟩⟩, .regular ⟨.polynomial 63,[16, 228, 2, 231, 37],⟨areaIndex (2,3,4),true,(15711/125000)⟩⟩,
   .regular ⟨.polynomial 64,[37, 219, 12, 234, 39],⟨areaIndex (0,5,8),true,(119553/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 21, 20, 235, 175],⟨areaIndex (1,5,8),true,(111761/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 221, 236, 10, 41],⟨areaIndex (3,5,8),true,(16549/100000)⟩⟩, .regular ⟨.polynomial 8,[20, 222, 237, 9, 42],⟨areaIndex (4,5,8),true,(171543/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[225, 4, 36, 21, 1, 240, 25],⟨areaIndex (3,5,7),true,(170451/1000000)⟩⟩, .regular ⟨.polynomial 50,[21, 49, 249, 42, 261, 10, 179],⟨areaIndex (0,1,7),true,(191671/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 240, 35, 43, 259, 24, 46],⟨areaIndex (0,3,8),true,(69457/500000)⟩⟩, .regular ⟨.polynomial 52,[0, 16, 14, 44, 20, 241, 181],⟨areaIndex (0,8,9),true,(224671/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[42, 17, 15, 13, 9, 242, 182],⟨areaIndex (1,8,9),true,(118599/500000)⟩⟩, .regular ⟨.polynomial 65,[17, 245, 18, 240, 247, 35, 183],⟨areaIndex (4,7,9),true,(99501/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(99501/1000000)⟩, ⟨areaIndex (1,8,9),true,(118599/500000)⟩, ⟨areaIndex (0,8,9),true,(224671/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(69457/500000)⟩, ⟨areaIndex (0,1,7),true,(191671/1000000)⟩, ⟨areaIndex (3,5,7),true,(170451/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(171543/1000000)⟩, ⟨areaIndex (3,5,8),true,(16549/100000)⟩, ⟨areaIndex (1,5,8),true,(111761/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(119553/1000000)⟩, ⟨areaIndex (2,3,4),true,(15711/125000)⟩, ⟨areaIndex (1,3,9),true,(36723/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 55,[59, 230, 246, 21, 253, 19, 48],⟨areaIndex (1,2,7),true,(21149/125000)⟩⟩, .regular ⟨.polynomial 66,[11, 231, 242, 20, 247, 19, 49],⟨areaIndex (2,3,7),true,(130837/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[248, 231, 47, 21, 22, 232, 50],⟨areaIndex (2,7,8),true,(1131/8000)⟩⟩, .regular ⟨.polynomial 70,[28, 233, 27, 44, 50, 37, 187],⟨areaIndex (0,7,9),true,(76803/500000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 270, 258],⟨areaIndex (0,1,3),true,(377671/1000000)⟩⟩, .regular ⟨.polynomial 20,[268, 14, 11],⟨areaIndex (0,4,5),true,(12003/31250)⟩⟩,
   .regular ⟨.polynomial 57,[15, 8, 235],⟨areaIndex (0,5,9),true,(54653/125000)⟩⟩, .regular ⟨.polynomial 21,[6, 260, 253],⟨areaIndex (1,2,4),true,(44399/125000)⟩⟩,
   .regular ⟨.polynomial 68,[228, 262, 13],⟨areaIndex (1,5,7),false,(2271/3125)⟩⟩, .regular ⟨.polynomial 58,[17, 52, 240],⟨areaIndex (1,5,7),true,(86201/250000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 7, 52],⟨areaIndex (2,3,8),true,(186843/500000)⟩⟩, .regular ⟨.polynomial 59,[257, 8, 56],⟨areaIndex (2,4,8),true,(180499/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(180499/500000)⟩, ⟨areaIndex (2,3,8),true,(186843/500000)⟩, ⟨areaIndex (1,5,7),true,(86201/250000)⟩,
   ⟨areaIndex (1,5,7),false,(2271/3125)⟩, ⟨areaIndex (1,2,4),true,(44399/125000)⟩, ⟨areaIndex (0,5,9),true,(54653/125000)⟩,
   ⟨areaIndex (0,4,5),true,(12003/31250)⟩, ⟨areaIndex (0,1,3),true,(377671/1000000)⟩, ⟨areaIndex (0,7,9),true,(76803/500000)⟩,
   ⟨areaIndex (2,7,8),true,(1131/8000)⟩, ⟨areaIndex (2,3,7),true,(130837/1000000)⟩, ⟨areaIndex (1,2,7),true,(21149/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[256, 9, 243],⟨areaIndex (2,5,7),true,(2619/8000)⟩⟩, .regular ⟨.polynomial 25,[18, 47, 243],⟨areaIndex (3,5,9),true,(195653/500000)⟩⟩,
   .regular ⟨.polynomial 26,[50, 14, 244],⟨areaIndex (4,5,9),true,(402101/1000000)⟩⟩, .regular ⟨.polynomial 27,[42],⟨areaIndex (2,4,9),false,(273527/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(597899/1000000)⟩⟩, .regular ⟨.polynomial 28,[36],⟨areaIndex (4,5,9),false,(311879/500000)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (0,2,5),true,(12003/31250)⟩⟩, .regular ⟨.polynomial 31,[29],⟨areaIndex (2,4,5),false,(109289/125000)⟩⟩,
   .regular ⟨.polynomial 31,[47],⟨areaIndex (2,3,4),false,(273527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[246, 19, 287, 56, 284, 9, 60],⟨areaIndex (4,7,8),true,(128223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[243, 28, 31, 285, 17, 278, 51],⟨areaIndex (1,3,8),true,(175717/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[244, 29, 32, 286, 27, 276, 13],⟨areaIndex (1,7,8),true,(28999/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(28999/200000)⟩, ⟨areaIndex (1,3,8),true,(175717/500000)⟩, ⟨areaIndex (4,7,8),true,(128223/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(273527/1000000)⟩, ⟨areaIndex (2,4,5),false,(109289/125000)⟩, ⟨areaIndex (0,2,5),true,(12003/31250)⟩,
   ⟨areaIndex (4,5,9),false,(311879/500000)⟩, ⟨areaIndex (2,5,9),false,(597899/1000000)⟩, ⟨areaIndex (2,4,9),false,(273527/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(402101/1000000)⟩, ⟨areaIndex (3,5,9),true,(195653/500000)⟩, ⟨areaIndex (2,5,7),true,(2619/8000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[245, 30, 33, 287, 290, 265, 29],⟨areaIndex (3,7,8),true,(102283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[245, 30, 15, 279, 282, 273, 44],⟨areaIndex (2,7,9),true,(119603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[246, 33, 34, 3, 283, 274, 45],⟨areaIndex (2,8,9),true,(193529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 258, 3, 35, 283, 269, 268],⟨areaIndex (3,4,8),true,(58401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[212, 33, 15, 26, 301, 23, 299],⟨areaIndex (0,1,7),true,(195749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[213, 36, 273, 18, 44, 58],⟨areaIndex (1,5,8),true,(55947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[62, 5, 27, 28, 57, 272, 36],⟨areaIndex (4,5,7),true,(214793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 0, 18, 277, 300, 12],⟨areaIndex (0,2,7),true,(255011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[63, 10, 29, 278, 280, 271, 49],⟨areaIndex (3,7,9),true,(25813/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 262, 6, 277, 14, 26],⟨areaIndex (0,5,8),true,(127751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[17, 263, 7, 278, 218, 282],⟨areaIndex (2,3,8),false,(610377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[18, 264, 8, 279, 15, 48],⟨areaIndex (2,4,8),false,(29143/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(29143/50000)⟩, ⟨areaIndex (2,3,8),false,(610377/1000000)⟩, ⟨areaIndex (0,5,8),true,(127751/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(25813/200000)⟩, ⟨areaIndex (0,2,7),true,(255011/1000000)⟩, ⟨areaIndex (4,5,7),true,(214793/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(55947/500000)⟩, ⟨areaIndex (0,1,7),true,(195749/1000000)⟩, ⟨areaIndex (3,4,8),true,(58401/500000)⟩,
   ⟨areaIndex (2,8,9),true,(193529/1000000)⟩, ⟨areaIndex (2,7,9),true,(119603/1000000)⟩, ⟨areaIndex (3,7,8),true,(102283/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[19, 265, 9, 280, 64, 22],⟨areaIndex (3,5,8),true,(5311/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[20, 266, 10, 281, 64, 22],⟨areaIndex (4,5,8),true,(175543/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 269],⟨areaIndex (1,3,5),true,(702133/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 270],⟨areaIndex (2,3,5),true,(702133/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 271],⟨areaIndex (2,4,5),true,(728073/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 307, 295],⟨areaIndex (0,1,3),true,(381749/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[10, 308, 40],⟨areaIndex (0,2,3),true,(7482/15625)⟩⟩, .regular ⟨.polynomial 36,[46, 9, 6],⟨areaIndex (0,3,5),true,(436617/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[310, 40, 11],⟨areaIndex (0,3,9),true,(375671/1000000)⟩⟩, .regular ⟨.polynomial 38,[308, 11, 7],⟨areaIndex (0,4,5),true,(198147/500000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 48, 275],⟨areaIndex (0,5,9),true,(222711/500000)⟩⟩, .regular ⟨.polynomial 61,[17, 48, 276],⟨areaIndex (1,5,9),true,(110523/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(110523/250000)⟩, ⟨areaIndex (0,5,9),true,(222711/500000)⟩, ⟨areaIndex (0,4,5),true,(198147/500000)⟩,
   ⟨areaIndex (0,3,9),true,(375671/1000000)⟩, ⟨areaIndex (0,3,5),true,(436617/1000000)⟩, ⟨areaIndex (0,2,3),true,(7482/15625)⟩,
   ⟨areaIndex (0,1,3),true,(381749/1000000)⟩, ⟨areaIndex (2,4,5),true,(728073/1000000)⟩, ⟨areaIndex (2,3,5),true,(702133/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(702133/1000000)⟩, ⟨areaIndex (4,5,8),true,(175543/1000000)⟩, ⟨areaIndex (3,5,8),true,(5311/31250)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 62,[294, 45, 26],⟨areaIndex (2,4,8),true,(181299/500000)⟩⟩, .regular ⟨.polynomial 40,[293, 22, 278],⟨areaIndex (2,5,9),true,(379529/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[55, 17, 280],⟨areaIndex (3,5,9),true,(98129/250000)⟩⟩, .regular ⟨.polynomial 42,[26, 18, 279],⟨areaIndex (3,8,9),true,(81087/250000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 52, 282],⟨areaIndex (4,5,9),true,(203647/500000)⟩⟩, .regular ⟨.polynomial 2,[326, 12, 34, 45, 277],⟨areaIndex (1,2,5),true,(5789/25000)⟩⟩,
   .regular ⟨.polynomial 44,[46, 302, 311, 64, 38],⟨areaIndex (1,2,3),true,(327/2000)⟩⟩, .regular ⟨.polynomial 5,[65, 5, 303, 14, 239],⟨areaIndex (2,4,9),true,(127247/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 298, 12, 312, 276],⟨areaIndex (0,3,4),true,(993/6250)⟩⟩, .regular ⟨.polynomial 46,[2, 296, 313, 305, 36],⟨areaIndex (1,3,9),true,(150451/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[17, 297, 2, 300, 40],⟨areaIndex (2,3,4),true,(5101/40000)⟩⟩, .regular ⟨.polynomial 64,[40, 288, 12, 303, 42],⟨areaIndex (0,5,8),true,(129027/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(129027/1000000)⟩, ⟨areaIndex (2,3,4),true,(5101/40000)⟩, ⟨areaIndex (1,3,9),true,(150451/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(993/6250)⟩, ⟨areaIndex (2,4,9),true,(127247/1000000)⟩, ⟨areaIndex (1,2,3),true,(327/2000)⟩,
   ⟨areaIndex (1,2,5),true,(5789/25000)⟩, ⟨areaIndex (4,5,9),true,(203647/500000)⟩, ⟨areaIndex (3,8,9),true,(81087/250000)⟩,
   ⟨areaIndex (3,5,9),true,(98129/250000)⟩, ⟨areaIndex (2,5,9),true,(379529/1000000)⟩, ⟨areaIndex (2,4,8),true,(181299/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 47,[6, 23, 21, 304, 244],⟨areaIndex (1,5,8),true,(115383/1000000)⟩⟩, .regular ⟨.polynomial 7,[21, 290, 305, 10, 44],⟨areaIndex (3,5,8),true,(85133/500000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 291, 306, 9, 45],⟨areaIndex (4,5,8),true,(883/5000)⟩⟩, .regular ⟨.polynomial 50,[21, 50, 317, 44, 329, 9, 247],⟨areaIndex (0,1,7),true,(50229/250000)⟩⟩,
   .regular ⟨.polynomial 71,[7, 51, 305, 45, 330, 23, 248],⟨areaIndex (0,4,7),true,(171383/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 309, 37, 46, 328, 25, 45],⟨areaIndex (0,3,8),true,(142897/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 16, 14, 47, 21, 310, 250],⟨areaIndex (0,8,9),true,(58917/250000)⟩⟩, .regular ⟨.polynomial 53,[44, 17, 15, 13, 9, 311, 251],⟨areaIndex (1,8,9),true,(245289/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[27, 334, 22, 66, 49, 309, 292],⟨areaIndex (3,5,7),true,(8807/50000)⟩⟩, .regular ⟨.polynomial 65,[18, 315, 19, 310, 317, 38, 253],⟨areaIndex (4,7,9),true,(50593/500000)⟩⟩,
   .regular ⟨.polynomial 73,[339, 300, 316, 23, 5, 20, 52],⟨areaIndex (0,2,7),true,(255963/1000000)⟩⟩, .regular ⟨.polynomial 55,[63, 301, 317, 23, 324, 21, 53],⟨areaIndex (1,2,7),true,(87729/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(87729/500000)⟩, ⟨areaIndex (0,2,7),true,(255963/1000000)⟩, ⟨areaIndex (4,7,9),true,(50593/500000)⟩,
   ⟨areaIndex (3,5,7),true,(8807/50000)⟩, ⟨areaIndex (1,8,9),true,(245289/1000000)⟩, ⟨areaIndex (0,8,9),true,(58917/250000)⟩,
   ⟨areaIndex (0,3,8),true,(142897/1000000)⟩, ⟨areaIndex (0,4,7),true,(171383/1000000)⟩, ⟨areaIndex (0,1,7),true,(50229/250000)⟩,
   ⟨areaIndex (4,5,8),true,(883/5000)⟩, ⟨areaIndex (3,5,8),true,(85133/500000)⟩, ⟨areaIndex (1,5,8),true,(115383/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 66,[13, 302, 313, 22, 318, 21, 54],⟨areaIndex (2,3,7),true,(67061/500000)⟩⟩, .regular ⟨.polynomial 67,[319, 302, 51, 23, 24, 303, 55],⟨areaIndex (2,7,8),true,(29189/200000)⟩⟩,
   .regular ⟨.polynomial 70,[31, 304, 30, 48, 55, 41, 258],⟨areaIndex (0,7,9),true,(16133/100000)⟩⟩, .regular ⟨.polynomial 18,[11, 341, 329],⟨areaIndex (0,1,3),true,(96729/250000)⟩⟩,
   .regular ⟨.polynomial 20,[339, 16, 13],⟨areaIndex (0,4,5),true,(398627/1000000)⟩⟩, .regular ⟨.polynomial 57,[17, 10, 306],⟨areaIndex (0,5,9),true,(91539/200000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 331, 324],⟨areaIndex (1,2,4),true,(180729/500000)⟩⟩, .regular ⟨.polynomial 68,[299, 333, 10],⟨areaIndex (1,5,7),false,(721031/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 56, 311],⟨areaIndex (1,5,7),true,(176689/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 7, 56],⟨areaIndex (2,3,8),true,(7647/20000)⟩⟩,
   .regular ⟨.polynomial 59,[328, 8, 60],⟨areaIndex (2,4,8),true,(5737/15625)⟩⟩, .regular ⟨.polynomial 23,[327, 9, 314],⟨areaIndex (2,5,7),true,(66389/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(66389/200000)⟩, ⟨areaIndex (2,4,8),true,(5737/15625)⟩, ⟨areaIndex (2,3,8),true,(7647/20000)⟩,
   ⟨areaIndex (1,5,7),true,(176689/500000)⟩, ⟨areaIndex (1,5,7),false,(721031/1000000)⟩, ⟨areaIndex (1,2,4),true,(180729/500000)⟩,
   ⟨areaIndex (0,5,9),true,(91539/200000)⟩, ⟨areaIndex (0,4,5),true,(398627/1000000)⟩, ⟨areaIndex (0,1,3),true,(96729/250000)⟩,
   ⟨areaIndex (0,7,9),true,(16133/100000)⟩, ⟨areaIndex (2,7,8),true,(29189/200000)⟩, ⟨areaIndex (2,3,7),true,(67061/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 25,[15, 51, 314],⟨areaIndex (3,5,9),true,(79641/200000)⟩⟩, .regular ⟨.polynomial 26,[54, 15, 315],⟨areaIndex (4,5,9),true,(408979/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[45],⟨areaIndex (2,4,9),false,(271927/1000000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(591021/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[38],⟨areaIndex (4,5,9),false,(620471/1000000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (0,2,5),true,(398627/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[31],⟨areaIndex (2,4,5),false,(34899/40000)⟩⟩, .regular ⟨.polynomial 31,[50],⟨areaIndex (2,3,4),false,(271927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[317, 19, 358, 21, 355, 9, 64],⟨areaIndex (4,7,8),true,(129199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[314, 30, 33, 356, 17, 349, 54],⟨areaIndex (1,3,8),true,(177139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[315, 31, 34, 357, 30, 347, 13],⟨areaIndex (1,7,8),true,(14877/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[316, 32, 35, 358, 361, 336, 26],⟨areaIndex (3,7,8),true,(20593/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(20593/200000)⟩, ⟨areaIndex (1,7,8),true,(14877/100000)⟩, ⟨areaIndex (1,3,8),true,(177139/500000)⟩,
   ⟨areaIndex (4,7,8),true,(129199/1000000)⟩, ⟨areaIndex (2,3,4),false,(271927/1000000)⟩, ⟨areaIndex (2,4,5),false,(34899/40000)⟩,
   ⟨areaIndex (0,2,5),true,(398627/1000000)⟩, ⟨areaIndex (4,5,9),false,(620471/1000000)⟩, ⟨areaIndex (2,5,9),false,(591021/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(271927/1000000)⟩, ⟨areaIndex (4,5,9),true,(408979/1000000)⟩, ⟨areaIndex (3,5,9),true,(79641/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[316, 27, 15, 350, 353, 344, 46],⟨areaIndex (2,7,9),true,(119911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[317, 35, 36, 3, 354, 345, 47],⟨areaIndex (2,8,9),true,(97759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 329, 3, 37, 354, 340, 339],⟨areaIndex (3,4,8),true,(11699/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[283, 37, 343, 17, 45, 60],⟨areaIndex (1,5,8),true,(115463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[65, 4, 26, 27, 59, 342, 37],⟨areaIndex (4,5,7),true,(437/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 0, 17, 347, 370, 11],⟨areaIndex (0,2,7),true,(260093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[66, 9, 28, 348, 350, 341, 50],⟨areaIndex (3,7,9),true,(129913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 332, 5, 347, 13, 25],⟨areaIndex (0,5,8),true,(67373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 333, 6, 348, 288, 352],⟨areaIndex (2,3,8),false,(24277/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 334, 7, 349, 14, 49],⟨areaIndex (2,4,8),false,(144469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 335, 8, 350, 66, 21],⟨areaIndex (3,5,8),true,(173143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 336, 9, 351, 66, 21],⟨areaIndex (4,5,8),true,(4473/25000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(4473/25000)⟩, ⟨areaIndex (3,5,8),true,(173143/1000000)⟩, ⟨areaIndex (2,4,8),false,(144469/250000)⟩,
   ⟨areaIndex (2,3,8),false,(24277/40000)⟩, ⟨areaIndex (0,5,8),true,(67373/500000)⟩, ⟨areaIndex (3,7,9),true,(129913/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(260093/1000000)⟩, ⟨areaIndex (4,5,7),true,(437/2000)⟩, ⟨areaIndex (1,5,8),true,(115463/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(11699/100000)⟩, ⟨areaIndex (2,8,9),true,(97759/500000)⟩, ⟨areaIndex (2,7,9),true,(119911/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 32,[12, 339],⟨areaIndex (1,3,5),true,(140563/200000)⟩⟩, .regular ⟨.polynomial 33,[13, 340],⟨areaIndex (2,3,5),true,(140563/200000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 341],⟨areaIndex (2,4,5),true,(729049/1000000)⟩⟩, .regular ⟨.polynomial 69,[9, 377, 38],⟨areaIndex (0,2,3),true,(97443/200000)⟩⟩,
   .regular ⟨.polynomial 36,[46, 8, 5],⟨areaIndex (0,3,5),true,(225393/500000)⟩⟩, .regular ⟨.polynomial 37,[379, 38, 10],⟨areaIndex (0,3,9),true,(384243/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[377, 10, 6],⟨areaIndex (0,4,5),true,(203333/500000)⟩⟩, .regular ⟨.polynomial 60,[11, 48, 344],⟨areaIndex (0,5,9),true,(231707/500000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 48, 345],⟨areaIndex (1,5,9),true,(56719/125000)⟩⟩, .regular ⟨.polynomial 62,[363, 43, 24],⟨areaIndex (2,4,8),true,(23009/62500)⟩⟩,
   .regular ⟨.polynomial 40,[362, 20, 347],⟨areaIndex (2,5,9),true,(190759/500000)⟩⟩, .regular ⟨.polynomial 41,[50, 16, 349],⟨areaIndex (3,5,9),true,(399053/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(399053/1000000)⟩, ⟨areaIndex (2,5,9),true,(190759/500000)⟩, ⟨areaIndex (2,4,8),true,(23009/62500)⟩,
   ⟨areaIndex (1,5,9),true,(56719/125000)⟩, ⟨areaIndex (0,5,9),true,(231707/500000)⟩, ⟨areaIndex (0,4,5),true,(203333/500000)⟩,
   ⟨areaIndex (0,3,9),true,(384243/1000000)⟩, ⟨areaIndex (0,3,5),true,(225393/500000)⟩, ⟨areaIndex (0,2,3),true,(97443/200000)⟩,
   ⟨areaIndex (2,4,5),true,(729049/1000000)⟩, ⟨areaIndex (2,3,5),true,(140563/200000)⟩, ⟨areaIndex (1,3,5),true,(140563/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 42,[24, 17, 348],⟨areaIndex (3,8,9),true,(162939/500000)⟩⟩, .regular ⟨.polynomial 43,[20, 51, 351],⟨areaIndex (4,5,9),true,(206343/500000)⟩⟩,
   .regular ⟨.polynomial 2,[395, 11, 32, 43, 346],⟨areaIndex (1,2,5),true,(240351/1000000)⟩⟩, .regular ⟨.polynomial 44,[44, 371, 380, 64, 36],⟨areaIndex (1,2,3),true,(167233/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[65, 5, 372, 13, 308],⟨areaIndex (2,4,9),true,(25679/200000)⟩⟩, .regular ⟨.polynomial 45,[49, 367, 12, 381, 345],⟨areaIndex (0,3,4),true,(81679/500000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 365, 382, 374, 34],⟨areaIndex (1,3,9),true,(152613/1000000)⟩⟩, .regular ⟨.polynomial 63,[16, 366, 2, 369, 38],⟨areaIndex (2,3,4),true,(64259/500000)⟩⟩,
   .regular ⟨.polynomial 64,[38, 357, 12, 372, 40],⟨areaIndex (0,5,8),true,(67823/500000)⟩⟩, .regular ⟨.polynomial 47,[6, 22, 20, 373, 313],⟨areaIndex (1,5,8),true,(23589/200000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 359, 374, 10, 42],⟨areaIndex (3,5,8),true,(21673/125000)⟩⟩, .regular ⟨.polynomial 8,[20, 360, 375, 9, 43],⟨areaIndex (4,5,8),true,(179657/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(179657/1000000)⟩, ⟨areaIndex (3,5,8),true,(21673/125000)⟩, ⟨areaIndex (1,5,8),true,(23589/200000)⟩,
   ⟨areaIndex (0,5,8),true,(67823/500000)⟩, ⟨areaIndex (2,3,4),true,(64259/500000)⟩, ⟨areaIndex (1,3,9),true,(152613/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(81679/500000)⟩, ⟨areaIndex (2,4,9),true,(25679/200000)⟩, ⟨areaIndex (1,2,3),true,(167233/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(240351/1000000)⟩, ⟨areaIndex (4,5,9),true,(206343/500000)⟩, ⟨areaIndex (3,8,9),true,(162939/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 50,[56, 48, 386, 42, 398, 9, 316],⟨areaIndex (0,1,7),true,(103561/500000)⟩⟩, .regular ⟨.polynomial 71,[7, 49, 374, 43, 399, 22, 317],⟨areaIndex (0,4,7),true,(175413/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 378, 35, 44, 397, 24, 43],⟨areaIndex (0,3,8),true,(7289/50000)⟩⟩, .regular ⟨.polynomial 52,[0, 16, 14, 45, 21, 379, 319],⟨areaIndex (0,8,9),true,(121971/500000)⟩⟩,
   .regular ⟨.polynomial 53,[42, 17, 15, 13, 9, 380, 320],⟨areaIndex (1,8,9),true,(251027/1000000)⟩⟩, .regular ⟨.polynomial 72,[26, 403, 22, 64, 47, 378, 361],⟨areaIndex (3,5,7),true,(180831/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 384, 19, 379, 386, 37, 322],⟨areaIndex (4,7,9),true,(2561/25000)⟩⟩, .regular ⟨.polynomial 73,[408, 369, 385, 23, 5, 20, 50],⟨areaIndex (0,2,7),true,(263043/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[61, 370, 386, 23, 393, 21, 51],⟨areaIndex (1,2,7),true,(44843/250000)⟩⟩, .regular ⟨.polynomial 66,[13, 371, 382, 22, 387, 21, 52],⟨areaIndex (2,3,7),true,(136259/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[388, 371, 49, 23, 24, 372, 53],⟨areaIndex (2,7,8),true,(148561/1000000)⟩⟩, .regular ⟨.polynomial 70,[31, 373, 30, 46, 53, 40, 327],⟨areaIndex (0,7,9),true,(3333/20000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(3333/20000)⟩, ⟨areaIndex (2,7,8),true,(148561/1000000)⟩, ⟨areaIndex (2,3,7),true,(136259/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(44843/250000)⟩, ⟨areaIndex (0,2,7),true,(263043/1000000)⟩, ⟨areaIndex (4,7,9),true,(2561/25000)⟩,
   ⟨areaIndex (3,5,7),true,(180831/1000000)⟩, ⟨areaIndex (1,8,9),true,(251027/1000000)⟩, ⟨areaIndex (0,8,9),true,(121971/500000)⟩,
   ⟨areaIndex (0,3,8),true,(7289/50000)⟩, ⟨areaIndex (0,4,7),true,(175413/1000000)⟩, ⟨areaIndex (0,1,7),true,(103561/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 18,[11, 410, 398],⟨areaIndex (0,1,3),true,(196561/500000)⟩⟩, .regular ⟨.polynomial 20,[408, 16, 13],⟨areaIndex (0,4,5),true,(408303/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 10, 375],⟨areaIndex (0,5,9),true,(118147/250000)⟩⟩, .regular ⟨.polynomial 21,[6, 400, 393],⟨areaIndex (1,2,4),true,(91343/250000)⟩⟩,
   .regular ⟨.polynomial 68,[368, 402, 10],⟨areaIndex (1,5,7),false,(35817/50000)⟩⟩, .regular ⟨.polynomial 58,[19, 54, 380],⟨areaIndex (1,5,7),true,(71943/200000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 7, 54],⟨areaIndex (2,3,8),true,(77557/200000)⟩⟩, .regular ⟨.polynomial 59,[397, 8, 58],⟨areaIndex (2,4,8),true,(9269/25000)⟩⟩,
   .regular ⟨.polynomial 23,[396, 9, 383],⟨areaIndex (2,5,7),true,(334561/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 50, 383],⟨areaIndex (3,5,9),true,(12617/31250)⟩⟩,
   .regular ⟨.polynomial 26,[53, 15, 384],⟨areaIndex (4,5,9),true,(20697/50000)⟩⟩, .regular ⟨.polynomial 27,[44],⟨areaIndex (2,4,9),false,(270951/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(270951/1000000)⟩, ⟨areaIndex (4,5,9),true,(20697/50000)⟩, ⟨areaIndex (3,5,9),true,(12617/31250)⟩,
   ⟨areaIndex (2,5,7),true,(334561/1000000)⟩, ⟨areaIndex (2,4,8),true,(9269/25000)⟩, ⟨areaIndex (2,3,8),true,(77557/200000)⟩,
   ⟨areaIndex (1,5,7),true,(71943/200000)⟩, ⟨areaIndex (1,5,7),false,(35817/50000)⟩, ⟨areaIndex (1,2,4),true,(91343/250000)⟩,
   ⟨areaIndex (0,5,9),true,(118147/250000)⟩, ⟨areaIndex (0,4,5),true,(408303/1000000)⟩, ⟨areaIndex (0,1,3),true,(196561/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(29303/50000)⟩⟩, .regular ⟨.polynomial 28,[38],⟨areaIndex (4,5,9),false,(309241/500000)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (0,2,5),true,(408303/1000000)⟩⟩, .regular ⟨.polynomial 31,[31],⟨areaIndex (2,4,5),false,(435741/500000)⟩⟩,
   .regular ⟨.polynomial 31,[49],⟨areaIndex (2,3,4),false,(270951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[386, 19, 427, 21, 424, 9, 62],⟨areaIndex (4,7,8),true,(16229/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[383, 30, 33, 425, 17, 418, 53],⟨areaIndex (1,3,8),true,(178111/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[384, 31, 34, 426, 30, 416, 13],⟨areaIndex (1,7,8),true,(4731/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[385, 32, 35, 427, 430, 405, 26],⟨areaIndex (3,7,8),true,(103527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[385, 27, 15, 419, 422, 413, 46],⟨areaIndex (2,7,9),true,(60049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[386, 35, 36, 3, 423, 414, 47],⟨areaIndex (2,8,9),true,(49199/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 398, 3, 37, 423, 409, 408],⟨areaIndex (3,4,8),true,(117147/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(117147/1000000)⟩, ⟨areaIndex (2,8,9),true,(49199/250000)⟩, ⟨areaIndex (2,7,9),true,(60049/500000)⟩,
   ⟨areaIndex (3,7,8),true,(103527/1000000)⟩, ⟨areaIndex (1,7,8),true,(4731/31250)⟩, ⟨areaIndex (1,3,8),true,(178111/500000)⟩,
   ⟨areaIndex (4,7,8),true,(16229/125000)⟩, ⟨areaIndex (2,3,4),false,(270951/1000000)⟩, ⟨areaIndex (2,4,5),false,(435741/500000)⟩,
   ⟨areaIndex (0,2,5),true,(408303/1000000)⟩, ⟨areaIndex (4,5,9),false,(309241/500000)⟩, ⟨areaIndex (2,5,9),false,(29303/50000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[352, 37, 412, 17, 45, 59],⟨areaIndex (1,5,8),true,(118009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[64, 4, 26, 27, 58, 411, 37],⟨areaIndex (4,5,7),true,(220949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 0, 17, 416, 439, 11],⟨areaIndex (0,2,7),true,(263139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[65, 9, 28, 417, 419, 410, 50],⟨areaIndex (3,7,9),true,(65239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[15, 401, 5, 416, 13, 25],⟨areaIndex (0,5,8),true,(27957/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 402, 6, 417, 357, 421],⟨areaIndex (2,3,8),false,(120877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[17, 403, 7, 418, 14, 49],⟨areaIndex (2,4,8),false,(287261/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[18, 404, 8, 419, 65, 21],⟨areaIndex (3,5,8),true,(43899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[19, 405, 9, 420, 65, 21],⟨areaIndex (4,5,8),true,(181377/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 408],⟨areaIndex (1,3,5),true,(703377/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 409],⟨areaIndex (2,3,5),true,(703377/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 410],⟨areaIndex (2,4,5),true,(364841/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(364841/500000)⟩, ⟨areaIndex (2,3,5),true,(703377/1000000)⟩, ⟨areaIndex (1,3,5),true,(703377/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(181377/1000000)⟩, ⟨areaIndex (3,5,8),true,(43899/250000)⟩, ⟨areaIndex (2,4,8),false,(287261/500000)⟩,
   ⟨areaIndex (2,3,8),false,(120877/200000)⟩, ⟨areaIndex (0,5,8),true,(27957/200000)⟩, ⟨areaIndex (3,7,9),true,(65239/500000)⟩,
   ⟨areaIndex (0,2,7),true,(263139/1000000)⟩, ⟨areaIndex (4,5,7),true,(220949/1000000)⟩, ⟨areaIndex (1,5,8),true,(118009/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 69,[9, 446, 38],⟨areaIndex (0,2,3),true,(246199/500000)⟩⟩, .regular ⟨.polynomial 36,[46, 8, 5],⟨areaIndex (0,3,5),true,(461161/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[448, 38, 10],⟨areaIndex (0,3,9),true,(24383/62500)⟩⟩, .regular ⟨.polynomial 38,[446, 10, 6],⟨areaIndex (0,4,5),true,(207081/500000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 48, 413],⟨areaIndex (0,5,9),true,(476727/1000000)⟩⟩, .regular ⟨.polynomial 61,[16, 48, 414],⟨areaIndex (1,5,9),true,(115509/250000)⟩⟩,
   .regular ⟨.polynomial 62,[432, 43, 24],⟨areaIndex (2,4,8),true,(371393/1000000)⟩⟩, .regular ⟨.polynomial 40,[431, 20, 416],⟨areaIndex (2,5,9),true,(95699/250000)⟩⟩,
   .regular ⟨.polynomial 41,[50, 16, 418],⟨areaIndex (3,5,9),true,(404309/1000000)⟩⟩, .regular ⟨.polynomial 42,[24, 17, 417],⟨areaIndex (3,8,9),true,(65401/200000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 51, 420],⟨areaIndex (4,5,9),true,(416389/1000000)⟩⟩, .regular ⟨.polynomial 2,[464, 11, 32, 43, 415],⟨areaIndex (1,2,5),true,(123099/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(123099/500000)⟩, ⟨areaIndex (4,5,9),true,(416389/1000000)⟩, ⟨areaIndex (3,8,9),true,(65401/200000)⟩,
   ⟨areaIndex (3,5,9),true,(404309/1000000)⟩, ⟨areaIndex (2,5,9),true,(95699/250000)⟩, ⟨areaIndex (2,4,8),true,(371393/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(115509/250000)⟩, ⟨areaIndex (0,5,9),true,(476727/1000000)⟩, ⟨areaIndex (0,4,5),true,(207081/500000)⟩,
   ⟨areaIndex (0,3,9),true,(24383/62500)⟩, ⟨areaIndex (0,3,5),true,(461161/1000000)⟩, ⟨areaIndex (0,2,3),true,(246199/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 44,[44, 440, 449, 64, 36],⟨areaIndex (1,2,3),true,(2119/12500)⟩⟩, .regular ⟨.polynomial 5,[65, 5, 441, 13, 377],⟨areaIndex (2,4,9),true,(129059/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[49, 436, 12, 450, 414],⟨areaIndex (0,3,4),true,(10429/62500)⟩⟩, .regular ⟨.polynomial 46,[2, 434, 451, 443, 34],⟨areaIndex (1,3,9),true,(153947/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[16, 435, 2, 438, 38],⟨areaIndex (2,3,4),true,(129127/1000000)⟩⟩, .regular ⟨.polynomial 64,[38, 426, 12, 441, 40],⟨areaIndex (0,5,8),true,(70221/500000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 22, 20, 442, 382],⟨areaIndex (1,5,8),true,(23957/200000)⟩⟩, .regular ⟨.polynomial 7,[20, 428, 443, 10, 42],⟨areaIndex (3,5,8),true,(7031/40000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 429, 444, 9, 43],⟨areaIndex (4,5,8),true,(90933/500000)⟩⟩, .regular ⟨.polynomial 50,[56, 48, 455, 42, 467, 9, 385],⟨areaIndex (0,1,7),true,(106059/500000)⟩⟩,
   .regular ⟨.polynomial 71,[7, 49, 443, 43, 468, 22, 386],⟨areaIndex (0,4,7),true,(89117/500000)⟩⟩, .regular ⟨.polynomial 51,[8, 447, 35, 44, 466, 24, 43],⟨areaIndex (0,3,8),true,(18469/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(18469/125000)⟩, ⟨areaIndex (0,4,7),true,(89117/500000)⟩, ⟨areaIndex (0,1,7),true,(106059/500000)⟩,
   ⟨areaIndex (4,5,8),true,(90933/500000)⟩, ⟨areaIndex (3,5,8),true,(7031/40000)⟩, ⟨areaIndex (1,5,8),true,(23957/200000)⟩,
   ⟨areaIndex (0,5,8),true,(70221/500000)⟩, ⟨areaIndex (2,3,4),true,(129127/1000000)⟩, ⟨areaIndex (1,3,9),true,(153947/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(10429/62500)⟩, ⟨areaIndex (2,4,9),true,(129059/1000000)⟩, ⟨areaIndex (1,2,3),true,(2119/12500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 52,[0, 16, 14, 45, 21, 448, 388],⟨areaIndex (0,8,9),true,(249567/1000000)⟩⟩, .regular ⟨.polynomial 53,[42, 17, 15, 13, 9, 449, 389],⟨areaIndex (1,8,9),true,(25489/100000)⟩⟩,
   .regular ⟨.polynomial 72,[26, 472, 22, 64, 47, 447, 430],⟨areaIndex (3,5,7),true,(184063/1000000)⟩⟩, .regular ⟨.polynomial 65,[18, 453, 19, 448, 455, 37, 391],⟨areaIndex (4,7,9),true,(103361/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[477, 438, 454, 23, 5, 20, 50],⟨areaIndex (0,2,7),true,(67/250)⟩⟩, .regular ⟨.polynomial 55,[61, 439, 455, 23, 462, 21, 51],⟨areaIndex (1,2,7),true,(22747/125000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 440, 451, 22, 456, 21, 52],⟨areaIndex (2,3,7),true,(34443/250000)⟩⟩, .regular ⟨.polynomial 67,[457, 440, 49, 23, 24, 441, 53],⟨areaIndex (2,7,8),true,(75093/500000)⟩⟩,
   .regular ⟨.polynomial 70,[31, 442, 30, 46, 53, 40, 396],⟨areaIndex (0,7,9),true,(10643/62500)⟩⟩, .regular ⟨.polynomial 18,[11, 479, 467],⟨areaIndex (0,1,3),true,(199059/500000)⟩⟩,
   .regular ⟨.polynomial 74,[5, 480, 3],⟨areaIndex (0,2,3),true,(124693/250000)⟩⟩, .regular ⟨.polynomial 20,[478, 17, 14],⟨areaIndex (0,4,5),true,(103827/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(103827/250000)⟩, ⟨areaIndex (0,2,3),true,(124693/250000)⟩, ⟨areaIndex (0,1,3),true,(199059/500000)⟩,
   ⟨areaIndex (0,7,9),true,(10643/62500)⟩, ⟨areaIndex (2,7,8),true,(75093/500000)⟩, ⟨areaIndex (2,3,7),true,(34443/250000)⟩,
   ⟨areaIndex (1,2,7),true,(22747/125000)⟩, ⟨areaIndex (0,2,7),true,(67/250)⟩, ⟨areaIndex (4,7,9),true,(103361/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(184063/1000000)⟩, ⟨areaIndex (1,8,9),true,(25489/100000)⟩, ⟨areaIndex (0,8,9),true,(249567/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 57,[18, 11, 445],⟨areaIndex (0,5,9),true,(483009/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 470, 463],⟨areaIndex (1,2,4),true,(45997/125000)⟩⟩,
   .regular ⟨.polynomial 68,[438, 472, 11],⟨areaIndex (1,5,7),false,(178277/250000)⟩⟩, .regular ⟨.polynomial 58,[20, 55, 450],⟨areaIndex (1,5,7),true,(364177/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 8, 55],⟨areaIndex (2,3,8),true,(78297/200000)⟩⟩, .regular ⟨.polynomial 59,[467, 9, 59],⟨areaIndex (2,4,8),true,(186509/500000)⟩⟩,
   .regular ⟨.polynomial 23,[466, 10, 453],⟨areaIndex (2,5,7),true,(168093/500000)⟩⟩, .regular ⟨.polynomial 25,[16, 51, 453],⟨areaIndex (3,5,9),true,(407541/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[54, 16, 454],⟨areaIndex (4,5,9),true,(41731/100000)⟩⟩, .regular ⟨.polynomial 27,[45],⟨areaIndex (2,4,9),false,(135159/500000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(58269/100000)⟩⟩, .regular ⟨.polynomial 28,[39],⟨areaIndex (4,5,9),false,(154301/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(154301/250000)⟩, ⟨areaIndex (2,5,9),false,(58269/100000)⟩, ⟨areaIndex (2,4,9),false,(135159/500000)⟩,
   ⟨areaIndex (4,5,9),true,(41731/100000)⟩, ⟨areaIndex (3,5,9),true,(407541/1000000)⟩, ⟨areaIndex (2,5,7),true,(168093/500000)⟩,
   ⟨areaIndex (2,4,8),true,(186509/500000)⟩, ⟨areaIndex (2,3,8),true,(78297/200000)⟩, ⟨areaIndex (1,5,7),true,(364177/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(178277/250000)⟩, ⟨areaIndex (1,2,4),true,(45997/125000)⟩, ⟨areaIndex (0,5,9),true,(483009/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 29,[12],⟨areaIndex (0,2,5),true,(103827/250000)⟩⟩, .regular ⟨.polynomial 31,[32],⟨areaIndex (2,4,5),false,(870873/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[50],⟨areaIndex (2,3,4),false,(135159/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[456, 20, 497, 22, 494, 9, 63],⟨areaIndex (4,7,8),true,(130257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[453, 31, 34, 495, 18, 488, 54],⟨areaIndex (1,3,8),true,(71557/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[454, 32, 35, 496, 31, 486, 13],⟨areaIndex (1,7,8),true,(153423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[455, 33, 36, 497, 500, 475, 27],⟨areaIndex (3,7,8),true,(51957/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[455, 28, 15, 489, 492, 483, 47],⟨areaIndex (2,7,9),true,(60109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[456, 36, 37, 3, 493, 484, 48],⟨areaIndex (2,8,9),true,(197713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 468, 3, 38, 493, 479, 478],⟨areaIndex (3,4,8),true,(117257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[422, 38, 482, 17, 46, 60],⟨areaIndex (1,5,8),true,(59917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[65, 4, 27, 28, 59, 481, 38],⟨areaIndex (4,5,7),true,(55681/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(55681/250000)⟩, ⟨areaIndex (1,5,8),true,(59917/500000)⟩, ⟨areaIndex (3,4,8),true,(117257/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(197713/1000000)⟩, ⟨areaIndex (2,7,9),true,(60109/500000)⟩, ⟨areaIndex (3,7,8),true,(51957/500000)⟩,
   ⟨areaIndex (1,7,8),true,(153423/1000000)⟩, ⟨areaIndex (1,3,8),true,(71557/200000)⟩, ⟨areaIndex (4,7,8),true,(130257/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(135159/500000)⟩, ⟨areaIndex (2,4,5),false,(870873/1000000)⟩, ⟨areaIndex (0,2,5),true,(103827/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[65, 8, 28, 486, 488, 479, 50],⟨areaIndex (3,7,9),true,(130879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 470, 4, 485, 12, 24],⟨areaIndex (0,5,8),true,(1147/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[15, 471, 5, 486, 426, 490],⟨areaIndex (2,3,8),false,(120527/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[16, 472, 6, 487, 13, 49],⟨areaIndex (2,4,8),false,(143071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 473, 7, 488, 65, 20],⟨areaIndex (3,5,8),true,(177307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 474, 8, 489, 65, 20],⟨areaIndex (4,5,8),true,(36613/200000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 477],⟨areaIndex (1,3,5),true,(175941/250000)⟩⟩, .regular ⟨.polynomial 33,[12, 478],⟨areaIndex (2,3,5),true,(175941/250000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 479],⟨areaIndex (2,4,5),true,(730107/1000000)⟩⟩, .regular ⟨.polynomial 36,[45, 7, 4],⟨areaIndex (0,3,5),true,(234217/500000)⟩⟩,
   .regular ⟨.polynomial 37,[516, 37, 9],⟨areaIndex (0,3,9),true,(394167/1000000)⟩⟩, .regular ⟨.polynomial 38,[514, 9, 5],⟨areaIndex (0,4,5),true,(5243/12500)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(5243/12500)⟩, ⟨areaIndex (0,3,9),true,(394167/1000000)⟩, ⟨areaIndex (0,3,5),true,(234217/500000)⟩,
   ⟨areaIndex (2,4,5),true,(730107/1000000)⟩, ⟨areaIndex (2,3,5),true,(175941/250000)⟩, ⟨areaIndex (1,3,5),true,(175941/250000)⟩,
   ⟨areaIndex (4,5,8),true,(36613/200000)⟩, ⟨areaIndex (3,5,8),true,(177307/1000000)⟩, ⟨areaIndex (2,4,8),false,(143071/250000)⟩,
   ⟨areaIndex (2,3,8),false,(120527/200000)⟩, ⟨areaIndex (0,5,8),true,(1147/8000)⟩, ⟨areaIndex (3,7,9),true,(130879/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 60,[10, 47, 481],⟨areaIndex (0,5,9),true,(242971/500000)⟩⟩, .regular ⟨.polynomial 61,[14, 47, 482],⟨areaIndex (1,5,9),true,(116931/250000)⟩⟩,
   .regular ⟨.polynomial 62,[500, 42, 22],⟨areaIndex (2,4,8),true,(373443/1000000)⟩⟩, .regular ⟨.polynomial 40,[499, 18, 484],⟨areaIndex (2,5,9),true,(383713/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[49, 15, 486],⟨areaIndex (3,5,9),true,(203971/500000)⟩⟩, .regular ⟨.polynomial 42,[22, 16, 485],⟨areaIndex (3,8,9),true,(327793/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 50, 488],⟨areaIndex (4,5,9),true,(83817/200000)⟩⟩, .regular ⟨.polynomial 2,[532, 10, 30, 41, 483],⟨areaIndex (1,2,5),true,(250373/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 508, 517, 63, 34],⟨areaIndex (1,2,3),true,(85511/500000)⟩⟩, .regular ⟨.polynomial 5,[64, 5, 509, 12, 445],⟨areaIndex (2,4,9),true,(12949/100000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 504, 12, 518, 482],⟨areaIndex (0,3,4),true,(169383/1000000)⟩⟩, .regular ⟨.polynomial 46,[2, 502, 519, 511, 32],⟨areaIndex (1,3,9),true,(6193/40000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(6193/40000)⟩, ⟨areaIndex (0,3,4),true,(169383/1000000)⟩, ⟨areaIndex (2,4,9),true,(12949/100000)⟩,
   ⟨areaIndex (1,2,3),true,(85511/500000)⟩, ⟨areaIndex (1,2,5),true,(250373/1000000)⟩, ⟨areaIndex (4,5,9),true,(83817/200000)⟩,
   ⟨areaIndex (3,8,9),true,(327793/1000000)⟩, ⟨areaIndex (3,5,9),true,(203971/500000)⟩, ⟨areaIndex (2,5,9),true,(383713/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(373443/1000000)⟩, ⟨areaIndex (1,5,9),true,(116931/250000)⟩, ⟨areaIndex (0,5,9),true,(242971/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 63,[15, 503, 2, 506, 36],⟨areaIndex (2,3,4),true,(129523/1000000)⟩⟩, .regular ⟨.polynomial 64,[36, 494, 12, 509, 38],⟨areaIndex (0,5,8),true,(143843/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 21, 19, 510, 450],⟨areaIndex (1,5,8),true,(24221/200000)⟩⟩, .regular ⟨.polynomial 7,[19, 496, 511, 10, 40],⟨areaIndex (3,5,8),true,(177433/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 497, 512, 9, 41],⟨areaIndex (4,5,8),true,(22927/125000)⟩⟩, .regular ⟨.polynomial 50,[55, 46, 523, 40, 535, 9, 453],⟨areaIndex (0,1,7),true,(215821/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[7, 47, 511, 41, 536, 21, 454],⟨areaIndex (0,4,7),true,(180229/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 515, 33, 42, 534, 23, 41],⟨areaIndex (0,3,8),true,(149161/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 16, 14, 43, 21, 516, 456],⟨areaIndex (0,8,9),true,(253613/1000000)⟩⟩, .regular ⟨.polynomial 53,[40, 17, 15, 13, 9, 517, 457],⟨areaIndex (1,8,9),true,(64431/250000)⟩⟩,
   .regular ⟨.polynomial 72,[25, 540, 22, 63, 45, 515, 498],⟨areaIndex (3,5,7),true,(93191/500000)⟩⟩, .regular ⟨.polynomial 65,[18, 521, 19, 516, 523, 35, 459],⟨areaIndex (4,7,9),true,(10401/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(10401/100000)⟩, ⟨areaIndex (3,5,7),true,(93191/500000)⟩, ⟨areaIndex (1,8,9),true,(64431/250000)⟩,
   ⟨areaIndex (0,8,9),true,(253613/1000000)⟩, ⟨areaIndex (0,3,8),true,(149161/1000000)⟩, ⟨areaIndex (0,4,7),true,(180229/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(215821/1000000)⟩, ⟨areaIndex (4,5,8),true,(22927/125000)⟩, ⟨areaIndex (3,5,8),true,(177433/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(24221/200000)⟩, ⟨areaIndex (0,5,8),true,(143843/1000000)⟩, ⟨areaIndex (2,3,4),true,(129523/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 73,[545, 506, 522, 23, 5, 20, 48],⟨areaIndex (0,2,7),true,(33931/125000)⟩⟩, .regular ⟨.polynomial 55,[59, 507, 523, 23, 530, 21, 49],⟨areaIndex (1,2,7),true,(9187/50000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 508, 519, 22, 524, 21, 50],⟨areaIndex (2,3,7),true,(69401/500000)⟩⟩, .regular ⟨.polynomial 67,[525, 508, 47, 23, 24, 509, 51],⟨areaIndex (2,7,8),true,(151263/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[65, 510, 30, 44, 51, 39, 464],⟨areaIndex (0,7,9),true,(86579/500000)⟩⟩, .regular ⟨.polynomial 18,[11, 547, 535],⟨areaIndex (0,1,3),true,(401821/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[5, 548, 3],⟨areaIndex (0,2,3),true,(2013/4000)⟩⟩, .regular ⟨.polynomial 20,[546, 17, 14],⟨areaIndex (0,4,5),true,(420259/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 11, 513],⟨areaIndex (0,5,9),true,(61307/125000)⟩⟩, .regular ⟨.polynomial 21,[7, 538, 531],⟨areaIndex (1,2,4),true,(18487/50000)⟩⟩,
   .regular ⟨.polynomial 68,[506, 540, 11],⟨areaIndex (1,5,7),false,(710789/1000000)⟩⟩, .regular ⟨.polynomial 58,[20, 53, 518],⟨areaIndex (1,5,7),true,(45941/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(45941/125000)⟩, ⟨areaIndex (1,5,7),false,(710789/1000000)⟩, ⟨areaIndex (1,2,4),true,(18487/50000)⟩,
   ⟨areaIndex (0,5,9),true,(61307/125000)⟩, ⟨areaIndex (0,4,5),true,(420259/1000000)⟩, ⟨areaIndex (0,2,3),true,(2013/4000)⟩,
   ⟨areaIndex (0,1,3),true,(401821/1000000)⟩, ⟨areaIndex (0,7,9),true,(86579/500000)⟩, ⟨areaIndex (2,7,8),true,(151263/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(69401/500000)⟩, ⟨areaIndex (1,2,7),true,(9187/50000)⟩, ⟨areaIndex (0,2,7),true,(33931/125000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 22,[9, 8, 53],⟨areaIndex (2,3,8),true,(393979/1000000)⟩⟩, .regular ⟨.polynomial 59,[535, 9, 57],⟨areaIndex (2,4,8),true,(9363/25000)⟩⟩,
   .regular ⟨.polynomial 23,[534, 10, 521],⟨areaIndex (2,5,7),true,(337263/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 50, 521],⟨areaIndex (3,5,9),true,(410261/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[52, 16, 522],⟨areaIndex (4,5,9),true,(209867/500000)⟩⟩, .regular ⟨.polynomial 27,[44],⟨areaIndex (2,4,9),false,(269893/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,5,9),false,(290133/500000)⟩⟩, .regular ⟨.polynomial 28,[39],⟨areaIndex (4,5,9),false,(616287/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (0,2,5),true,(420259/1000000)⟩⟩, .regular ⟨.polynomial 31,[32],⟨areaIndex (2,4,5),false,(870477/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[49],⟨areaIndex (2,3,4),false,(269893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[524, 20, 565, 22, 562, 9, 61],⟨areaIndex (4,7,8),true,(130547/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(130547/1000000)⟩, ⟨areaIndex (2,3,4),false,(269893/1000000)⟩, ⟨areaIndex (2,4,5),false,(870477/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(420259/1000000)⟩, ⟨areaIndex (4,5,9),false,(616287/1000000)⟩, ⟨areaIndex (2,5,9),false,(290133/500000)⟩,
   ⟨areaIndex (2,4,9),false,(269893/1000000)⟩, ⟨areaIndex (4,5,9),true,(209867/500000)⟩, ⟨areaIndex (3,5,9),true,(410261/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(337263/1000000)⟩, ⟨areaIndex (2,4,8),true,(9363/25000)⟩, ⟨areaIndex (2,3,8),true,(393979/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[521, 31, 34, 563, 18, 556, 53],⟨areaIndex (1,3,8),true,(71789/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[522, 32, 35, 564, 31, 554, 13],⟨areaIndex (1,7,8),true,(77469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[523, 33, 36, 565, 568, 543, 27],⟨areaIndex (3,7,8),true,(1628/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[523, 28, 15, 557, 560, 551, 47],⟨areaIndex (2,7,9),true,(7519/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[524, 36, 37, 3, 561, 552, 48],⟨areaIndex (2,8,9),true,(39677/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 536, 3, 38, 561, 547, 546],⟨areaIndex (3,4,8),true,(14667/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[490, 38, 550, 17, 46, 59],⟨areaIndex (1,5,8),true,(6057/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[64, 4, 27, 28, 58, 549, 38],⟨areaIndex (4,5,7),true,(223977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[64, 8, 28, 554, 556, 547, 50],⟨areaIndex (3,7,9),true,(26231/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[14, 538, 4, 553, 12, 24],⟨areaIndex (0,5,8),true,(145961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[15, 539, 5, 554, 494, 558],⟨areaIndex (2,3,8),false,(601363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[16, 540, 6, 555, 13, 49],⟨areaIndex (2,4,8),false,(570699/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(570699/1000000)⟩, ⟨areaIndex (2,3,8),false,(601363/1000000)⟩, ⟨areaIndex (0,5,8),true,(145961/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(26231/200000)⟩, ⟨areaIndex (4,5,7),true,(223977/1000000)⟩, ⟨areaIndex (1,5,8),true,(6057/50000)⟩,
   ⟨areaIndex (3,4,8),true,(14667/125000)⟩, ⟨areaIndex (2,8,9),true,(39677/200000)⟩, ⟨areaIndex (2,7,9),true,(7519/62500)⟩,
   ⟨areaIndex (3,7,8),true,(1628/15625)⟩, ⟨areaIndex (1,7,8),true,(77469/500000)⟩, ⟨areaIndex (1,3,8),true,(71789/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[17, 541, 7, 556, 64, 20],⟨areaIndex (3,5,8),true,(89273/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 542, 8, 557, 64, 20],⟨areaIndex (4,5,8),true,(92143/500000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 545],⟨areaIndex (1,3,5),true,(352021/500000)⟩⟩, .regular ⟨.polynomial 33,[12, 546],⟨areaIndex (2,3,5),true,(352021/500000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 547],⟨areaIndex (2,4,5),true,(730397/1000000)⟩⟩, .regular ⟨.polynomial 36,[45, 7, 4],⟨areaIndex (0,3,5),true,(118417/250000)⟩⟩,
   .regular ⟨.polynomial 37,[584, 37, 9],⟨areaIndex (0,3,9),true,(397313/1000000)⟩⟩, .regular ⟨.polynomial 38,[582, 9, 5],⟨areaIndex (0,4,5),true,(423247/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 47, 549],⟨areaIndex (0,5,9),true,(246287/500000)⟩⟩, .regular ⟨.polynomial 61,[14, 47, 550],⟨areaIndex (1,5,9),true,(58983/125000)⟩⟩,
   .regular ⟨.polynomial 62,[568, 42, 22],⟨areaIndex (2,4,8),true,(37481/100000)⟩⟩, .regular ⟨.polynomial 40,[567, 18, 552],⟨areaIndex (2,5,9),true,(76877/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(76877/200000)⟩, ⟨areaIndex (2,4,8),true,(37481/100000)⟩, ⟨areaIndex (1,5,9),true,(58983/125000)⟩,
   ⟨areaIndex (0,5,9),true,(246287/500000)⟩, ⟨areaIndex (0,4,5),true,(423247/1000000)⟩, ⟨areaIndex (0,3,9),true,(397313/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(118417/250000)⟩, ⟨areaIndex (2,4,5),true,(730397/1000000)⟩, ⟨areaIndex (2,3,5),true,(352021/500000)⟩,
   ⟨areaIndex (1,3,5),true,(352021/500000)⟩, ⟨areaIndex (4,5,8),true,(92143/500000)⟩, ⟨areaIndex (3,5,8),true,(89273/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 41,[49, 15, 554],⟨areaIndex (3,5,9),true,(410537/1000000)⟩⟩, .regular ⟨.polynomial 42,[22, 16, 553],⟨areaIndex (3,8,9),true,(328347/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 50, 556],⟨areaIndex (4,5,9),true,(420987/1000000)⟩⟩, .regular ⟨.polynomial 2,[600, 10, 30, 41, 551],⟨areaIndex (1,2,5),true,(253311/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 576, 585, 63, 34],⟨areaIndex (1,2,3),true,(43009/250000)⟩⟩, .regular ⟨.polynomial 5,[64, 5, 577, 12, 513],⟨areaIndex (2,4,9),true,(129783/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 572, 12, 586, 550],⟨areaIndex (0,3,4),true,(34241/200000)⟩⟩, .regular ⟨.polynomial 46,[2, 570, 587, 579, 32],⟨areaIndex (1,3,9),true,(77709/500000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 571, 2, 574, 36],⟨areaIndex (2,3,4),true,(32451/250000)⟩⟩, .regular ⟨.polynomial 64,[36, 562, 12, 577, 38],⟨areaIndex (0,5,8),true,(1463/10000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 21, 19, 578, 518],⟨areaIndex (1,5,8),true,(61027/500000)⟩⟩, .regular ⟨.polynomial 7,[19, 564, 579, 10, 40],⟨areaIndex (3,5,8),true,(35727/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(35727/200000)⟩, ⟨areaIndex (1,5,8),true,(61027/500000)⟩, ⟨areaIndex (0,5,8),true,(1463/10000)⟩,
   ⟨areaIndex (2,3,4),true,(32451/250000)⟩, ⟨areaIndex (1,3,9),true,(77709/500000)⟩, ⟨areaIndex (0,3,4),true,(34241/200000)⟩,
   ⟨areaIndex (2,4,9),true,(129783/1000000)⟩, ⟨areaIndex (1,2,3),true,(43009/250000)⟩, ⟨areaIndex (1,2,5),true,(253311/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(420987/1000000)⟩, ⟨areaIndex (3,8,9),true,(328347/1000000)⟩, ⟨areaIndex (3,5,9),true,(410537/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 8,[19, 565, 580, 9, 41],⟨areaIndex (4,5,8),true,(184533/1000000)⟩⟩, .regular ⟨.polynomial 50,[55, 46, 591, 40, 603, 9, 521],⟨areaIndex (0,1,7),true,(2731/12500)⟩⟩,
   .regular ⟨.polynomial 71,[7, 47, 579, 41, 604, 21, 522],⟨areaIndex (0,4,7),true,(36329/200000)⟩⟩, .regular ⟨.polynomial 51,[8, 583, 33, 42, 602, 23, 41],⟨areaIndex (0,3,8),true,(75079/500000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 16, 14, 43, 21, 584, 524],⟨areaIndex (0,8,9),true,(51303/200000)⟩⟩, .regular ⟨.polynomial 53,[40, 17, 15, 13, 9, 585, 525],⟨areaIndex (1,8,9),true,(129879/500000)⟩⟩,
   .regular ⟨.polynomial 72,[25, 608, 22, 63, 45, 583, 566],⟨areaIndex (3,5,7),true,(7521/40000)⟩⟩, .regular ⟨.polynomial 65,[18, 589, 19, 584, 591, 35, 527],⟨areaIndex (4,7,9),true,(104473/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[613, 574, 590, 23, 5, 20, 48],⟨areaIndex (0,2,7),true,(273933/1000000)⟩⟩, .regular ⟨.polynomial 55,[59, 575, 591, 23, 598, 21, 49],⟨areaIndex (1,2,7),true,(92503/500000)⟩⟩,
   .regular ⟨.polynomial 66,[13, 576, 587, 22, 592, 21, 50],⟨areaIndex (2,3,7),true,(17443/125000)⟩⟩, .regular ⟨.polynomial 67,[593, 576, 47, 23, 24, 577, 51],⟨areaIndex (2,7,8),true,(152017/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(152017/1000000)⟩, ⟨areaIndex (2,3,7),true,(17443/125000)⟩, ⟨areaIndex (1,2,7),true,(92503/500000)⟩,
   ⟨areaIndex (0,2,7),true,(273933/1000000)⟩, ⟨areaIndex (4,7,9),true,(104473/1000000)⟩, ⟨areaIndex (3,5,7),true,(7521/40000)⟩,
   ⟨areaIndex (1,8,9),true,(129879/500000)⟩, ⟨areaIndex (0,8,9),true,(51303/200000)⟩, ⟨areaIndex (0,3,8),true,(75079/500000)⟩,
   ⟨areaIndex (0,4,7),true,(36329/200000)⟩, ⟨areaIndex (0,1,7),true,(2731/12500)⟩, ⟨areaIndex (4,5,8),true,(184533/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 70,[65, 578, 30, 44, 51, 39, 532],⟨areaIndex (0,7,9),true,(87599/500000)⟩⟩, .regular ⟨.polynomial 18,[11, 615, 603],⟨areaIndex (0,1,3),true,(1264/3125)⟩⟩,
   .regular ⟨.polynomial 74,[5, 616, 3],⟨areaIndex (0,2,3),true,(506477/1000000)⟩⟩, .regular ⟨.polynomial 20,[614, 17, 14],⟨areaIndex (0,4,5),true,(423833/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 11, 581],⟨areaIndex (0,5,9),true,(99163/200000)⟩⟩, .regular ⟨.polynomial 21,[7, 606, 599],⟨areaIndex (1,2,4),true,(185503/500000)⟩⟩,
   .regular ⟨.polynomial 68,[574, 608, 11],⟨areaIndex (1,5,7),false,(354573/500000)⟩⟩, .regular ⟨.polynomial 58,[20, 53, 586],⟨areaIndex (1,5,7),true,(46249/125000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 8, 53],⟨areaIndex (2,3,8),true,(395753/1000000)⟩⟩, .regular ⟨.polynomial 59,[603, 9, 57],⟨areaIndex (2,4,8),true,(93891/250000)⟩⟩,
   .regular ⟨.polynomial 23,[602, 10, 589],⟨areaIndex (2,5,7),true,(338017/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 50, 589],⟨areaIndex (3,5,9),true,(20609/50000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(20609/50000)⟩, ⟨areaIndex (2,5,7),true,(338017/1000000)⟩, ⟨areaIndex (2,4,8),true,(93891/250000)⟩,
   ⟨areaIndex (2,3,8),true,(395753/1000000)⟩, ⟨areaIndex (1,5,7),true,(46249/125000)⟩, ⟨areaIndex (1,5,7),false,(354573/500000)⟩,
   ⟨areaIndex (1,2,4),true,(185503/500000)⟩, ⟨areaIndex (0,5,9),true,(99163/200000)⟩, ⟨areaIndex (0,4,5),true,(423833/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(506477/1000000)⟩, ⟨areaIndex (0,1,3),true,(1264/3125)⟩, ⟨areaIndex (0,7,9),true,(87599/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 26,[52, 16, 590],⟨areaIndex (4,5,9),true,(8429/20000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,5,9),false,(11571/20000)⟩⟩,
   .regular ⟨.polynomial 28,[38],⟨areaIndex (4,5,9),false,(123123/200000)⟩⟩, .regular ⟨.polynomial 29,[11],⟨areaIndex (0,2,5),true,(423833/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[48],⟨areaIndex (3,4,5),false,(147979/500000)⟩⟩, .regular ⟨.polynomial 31,[32],⟨areaIndex (2,4,5),false,(217549/250000)⟩⟩,
   .regular ⟨.polynomial 31,[49],⟨areaIndex (2,3,4),false,(269603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[592, 20, 633, 22, 630, 9, 61],⟨areaIndex (4,7,8),true,(2043/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[589, 31, 34, 631, 18, 624, 53],⟨areaIndex (1,3,8),true,(89947/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[590, 32, 35, 632, 31, 622, 13],⟨areaIndex (1,7,8),true,(78021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[591, 33, 36, 633, 636, 611, 27],⟨areaIndex (3,7,8),true,(104389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[591, 28, 15, 625, 628, 619, 47],⟨areaIndex (2,7,9),true,(120367/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(120367/1000000)⟩, ⟨areaIndex (3,7,8),true,(104389/1000000)⟩, ⟨areaIndex (1,7,8),true,(78021/500000)⟩,
   ⟨areaIndex (1,3,8),true,(89947/250000)⟩, ⟨areaIndex (4,7,8),true,(2043/15625)⟩, ⟨areaIndex (2,3,4),false,(269603/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(217549/250000)⟩, ⟨areaIndex (3,4,5),false,(147979/500000)⟩, ⟨areaIndex (0,2,5),true,(423833/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(123123/200000)⟩, ⟨areaIndex (2,5,9),false,(11571/20000)⟩, ⟨areaIndex (4,5,9),true,(8429/20000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[592, 36, 37, 3, 629, 620, 48],⟨areaIndex (2,8,9),true,(198877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[18, 604, 3, 38, 629, 615, 614],⟨areaIndex (3,4,8),true,(7337/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[558, 38, 618, 17, 46, 59],⟨areaIndex (1,5,8),true,(122079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[64, 4, 27, 28, 58, 617, 38],⟨areaIndex (4,5,7),true,(224883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[10, 0, 17, 622, 600, 24],⟨areaIndex (0,4,7),false,(399627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 1, 18, 623, 10, 12],⟨areaIndex (3,4,7),false,(87093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[66, 10, 30, 624, 626, 617, 52],⟨areaIndex (3,7,9),true,(131351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[17, 608, 6, 623, 15, 26],⟨areaIndex (0,5,8),true,(14783/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[18, 609, 7, 624, 564, 628],⟨areaIndex (2,3,8),false,(600457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[19, 610, 8, 625, 65, 21],⟨areaIndex (3,5,8),true,(44857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[20, 611, 9, 626, 65, 21],⟨areaIndex (4,5,8),true,(37031/200000)⟩⟩, .regular ⟨.polynomial 32,[12, 614],⟨areaIndex (1,3,5),true,(704239/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(704239/1000000)⟩, ⟨areaIndex (4,5,8),true,(37031/200000)⟩, ⟨areaIndex (3,5,8),true,(44857/250000)⟩,
   ⟨areaIndex (2,3,8),false,(600457/1000000)⟩, ⟨areaIndex (0,5,8),true,(14783/100000)⟩, ⟨areaIndex (3,7,9),true,(131351/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(87093/500000)⟩, ⟨areaIndex (0,4,7),false,(399627/1000000)⟩, ⟨areaIndex (4,5,7),true,(224883/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(122079/1000000)⟩, ⟨areaIndex (3,4,8),true,(7337/62500)⟩, ⟨areaIndex (2,8,9),true,(198877/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 33,[13, 615],⟨areaIndex (2,3,5),true,(704239/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 616],⟨areaIndex (2,4,5),true,(365301/500000)⟩⟩,
   .regular ⟨.polynomial 36,[46, 6, 4],⟨areaIndex (0,3,5),true,(59677/125000)⟩⟩, .regular ⟨.polynomial 37,[653, 38, 8],⟨areaIndex (0,3,9),true,(399549/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[651, 8, 5],⟨areaIndex (0,4,5),true,(85197/200000)⟩⟩, .regular ⟨.polynomial 60,[9, 48, 618],⟨areaIndex (0,5,9),true,(99469/200000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 48, 619],⟨areaIndex (1,5,9),true,(474837/1000000)⟩⟩, .regular ⟨.polynomial 62,[637, 43, 23],⟨areaIndex (2,4,8),true,(375769/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[636, 19, 621],⟨areaIndex (2,5,9),true,(384877/1000000)⟩⟩, .regular ⟨.polynomial 41,[50, 14, 623],⟨areaIndex (3,5,9),true,(51547/125000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 15, 622],⟨areaIndex (3,8,9),true,(16437/50000)⟩⟩, .regular ⟨.polynomial 43,[19, 51, 625],⟨areaIndex (4,5,9),true,(105589/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(105589/250000)⟩, ⟨areaIndex (3,8,9),true,(16437/50000)⟩, ⟨areaIndex (3,5,9),true,(51547/125000)⟩,
   ⟨areaIndex (2,5,9),true,(384877/1000000)⟩, ⟨areaIndex (2,4,8),true,(375769/1000000)⟩, ⟨areaIndex (1,5,9),true,(474837/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(99469/200000)⟩, ⟨areaIndex (0,4,5),true,(85197/200000)⟩, ⟨areaIndex (0,3,9),true,(399549/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(59677/125000)⟩, ⟨areaIndex (2,4,5),true,(365301/500000)⟩, ⟨areaIndex (2,3,5),true,(704239/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 2,[669, 10, 32, 42, 620],⟨areaIndex (1,2,5),true,(3193/12500)⟩⟩, .regular ⟨.polynomial 5,[64, 4, 645, 11, 581],⟨areaIndex (2,4,9),true,(64997/500000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 640, 11, 654, 618],⟨areaIndex (0,3,4),true,(172511/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 638, 1, 641, 36],⟨areaIndex (2,3,4),true,(16251/125000)⟩⟩,
   .regular ⟨.polynomial 64,[36, 629, 10, 644, 38],⟨areaIndex (0,5,8),true,(37019/250000)⟩⟩, .regular ⟨.polynomial 47,[4, 19, 17, 645, 585],⟨areaIndex (1,5,8),true,(61371/500000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 631, 646, 8, 40],⟨areaIndex (3,5,8),true,(44873/250000)⟩⟩, .regular ⟨.polynomial 8,[17, 632, 647, 7, 41],⟨areaIndex (4,5,8),true,(92667/500000)⟩⟩,
   .regular ⟨.polynomial 50,[54, 45, 658, 40, 670, 7, 588],⟨areaIndex (0,1,7),true,(220389/1000000)⟩⟩, .regular ⟨.polynomial 71,[6, 46, 646, 41, 671, 19, 589],⟨areaIndex (0,4,7),true,(182661/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 650, 32, 42, 669, 21, 40],⟨areaIndex (0,3,8),true,(37719/250000)⟩⟩, .regular ⟨.polynomial 52,[0, 14, 12, 43, 19, 651, 591],⟨areaIndex (0,8,9),true,(16163/62500)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(16163/62500)⟩, ⟨areaIndex (0,3,8),true,(37719/250000)⟩, ⟨areaIndex (0,4,7),true,(182661/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(220389/1000000)⟩, ⟨areaIndex (4,5,8),true,(92667/500000)⟩, ⟨areaIndex (3,5,8),true,(44873/250000)⟩,
   ⟨areaIndex (1,5,8),true,(61371/500000)⟩, ⟨areaIndex (0,5,8),true,(37019/250000)⟩, ⟨areaIndex (2,3,4),true,(16251/125000)⟩,
   ⟨areaIndex (0,3,4),true,(172511/1000000)⟩, ⟨areaIndex (2,4,9),true,(64997/500000)⟩, ⟨areaIndex (1,2,5),true,(3193/12500)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 75,[2, 652, 40, 44, 671, 49, 42],⟨areaIndex (0,7,8),true,(119329/1000000)⟩⟩, .regular ⟨.polynomial 72,[23, 675, 20, 62, 45, 650, 633],⟨areaIndex (3,5,7),true,(189213/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[16, 656, 17, 651, 658, 34, 594],⟨areaIndex (4,7,9),true,(20961/200000)⟩⟩, .regular ⟨.polynomial 55,[57, 641, 657, 20, 664, 18, 48],⟨areaIndex (1,2,7),true,(92961/500000)⟩⟩,
   .regular ⟨.polynomial 66,[12, 642, 653, 19, 658, 18, 49],⟨areaIndex (2,3,7),true,(140079/1000000)⟩⟩, .regular ⟨.polynomial 67,[659, 642, 45, 20, 21, 643, 50],⟨areaIndex (2,7,8),true,(152561/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[63, 644, 27, 42, 50, 35, 598],⟨areaIndex (0,7,9),true,(44167/250000)⟩⟩, .regular ⟨.polynomial 18,[10, 681, 669],⟨areaIndex (0,1,3),true,(406389/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[682, 39, 38],⟨areaIndex (0,3,4),false,(480813/1000000)⟩⟩, .regular ⟨.polynomial 19,[683, 2, 38],⟨areaIndex (0,3,9),true,(401019/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[681, 17, 14],⟨areaIndex (0,4,5),true,(42641/100000)⟩⟩, .regular ⟨.polynomial 77,[18, 10, 650],⟨areaIndex (0,5,7),true,(72081/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(72081/200000)⟩, ⟨areaIndex (0,4,5),true,(42641/100000)⟩, ⟨areaIndex (0,3,9),true,(401019/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(480813/1000000)⟩, ⟨areaIndex (0,1,3),true,(406389/1000000)⟩, ⟨areaIndex (0,7,9),true,(44167/250000)⟩,
   ⟨areaIndex (2,7,8),true,(152561/1000000)⟩, ⟨areaIndex (2,3,7),true,(140079/1000000)⟩, ⟨areaIndex (1,2,7),true,(92961/500000)⟩,
   ⟨areaIndex (4,7,9),true,(20961/200000)⟩, ⟨areaIndex (3,5,7),true,(189213/1000000)⟩, ⟨areaIndex (0,7,8),true,(119329/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 57,[19, 12, 649],⟨areaIndex (0,5,9),true,(124921/250000)⟩⟩, .regular ⟨.polynomial 21,[9, 674, 667],⟨areaIndex (1,2,4),true,(185961/500000)⟩⟩,
   .regular ⟨.polynomial 59,[668, 8, 54],⟨areaIndex (2,4,8),true,(376313/1000000)⟩⟩, .regular ⟨.polynomial 26,[47, 12, 653],⟨areaIndex (4,5,9),true,(13209/31250)⟩⟩,
   .regular ⟨.polynomial 28,[0],⟨areaIndex (2,5,9),false,(18041/31250)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (0,2,5),true,(42641/100000)⟩⟩,
   .regular ⟨.polynomial 30,[41],⟨areaIndex (3,4,5),false,(295761/1000000)⟩⟩, .regular ⟨.polynomial 31,[41],⟨areaIndex (2,3,4),false,(134699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[649, 24, 27, 691, 12, 684, 44],⟨areaIndex (1,3,8),true,(360397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[650, 25, 28, 692, 695, 670, 19],⟨areaIndex (3,7,8),true,(26133/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[650, 27, 28, 1, 687, 678, 37],⟨areaIndex (2,8,9),true,(39847/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[50, 1, 17, 18, 45, 673, 27],⟨areaIndex (4,5,7),true,(112769/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(112769/500000)⟩, ⟨areaIndex (2,8,9),true,(39847/200000)⟩, ⟨areaIndex (3,7,8),true,(26133/250000)⟩,
   ⟨areaIndex (1,3,8),true,(360397/1000000)⟩, ⟨areaIndex (2,3,4),false,(134699/500000)⟩, ⟨areaIndex (3,4,5),false,(295761/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(42641/100000)⟩, ⟨areaIndex (2,5,9),false,(18041/31250)⟩, ⟨areaIndex (4,5,9),true,(13209/31250)⟩,
   ⟨areaIndex (2,4,8),true,(376313/1000000)⟩, ⟨areaIndex (1,2,4),true,(185961/500000)⟩, ⟨areaIndex (0,5,9),true,(124921/250000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[7, 661, 1, 676, 6, 11],⟨areaIndex (0,5,8),true,(29837/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[8, 662, 2, 677, 47, 9],⟨areaIndex (4,5,8),true,(37157/200000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(37157/200000)⟩, ⟨areaIndex (0,5,8),true,(29837/200000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(42641/100000)⟩, ⟨areaIndex (0,3,4),false,(480813/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(401019/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(72081/200000)⟩, ⟨areaIndex (0,5,8),true,(29837/200000)⟩, ⟨areaIndex (0,5,9),true,(124921/250000)⟩,
   ⟨areaIndex (0,7,8),true,(119329/1000000)⟩, ⟨areaIndex (0,7,9),true,(44167/250000)⟩, ⟨areaIndex (0,8,9),true,(16163/62500)⟩,
   ⟨areaIndex (1,2,4),true,(185961/500000)⟩, ⟨areaIndex (2,3,4),false,(134699/500000)⟩, ⟨areaIndex (2,4,5),true,(365301/500000)⟩,
   ⟨areaIndex (2,4,8),true,(376313/1000000)⟩, ⟨areaIndex (3,4,5),false,(295761/1000000)⟩, ⟨areaIndex (4,5,7),true,(112769/500000)⟩,
   ⟨areaIndex (4,5,8),true,(37157/200000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hsub : exported.all (state54.contains) = true := by decide +kernel
  intro e he
  exact hb55 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppmmpStage0
