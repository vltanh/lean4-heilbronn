module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmpmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((257769/1000000),(7689/10000)), ((125297/1000000),(201211/500000)), ((476781/1000000),(440689/500000)), ((619643/1000000),(907/1000)), ((125297/1000000),(435611/500000)), ((619153/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8957/50000),(322067/500000)), ((172933/1000000),(319891/500000)), ((421501/1000000),(440689/500000)), ((187669/1000000),(677677/1000000)), ((65027/100000),(1)), ((61499/500000),(567279/1000000))]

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
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(81310815141/100000000000)⟩, ⟨areaIndex (3,5,9),false,(81652689/100000000)⟩, ⟨areaIndex (2,5,9),false,(793686848899/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(955659367/1000000000)⟩, ⟨areaIndex (1,4,9),false,(874703/1000000)⟩, ⟨areaIndex (1,3,9),false,(342884450703/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(988347379/1000000000)⟩, ⟨areaIndex (1,3,4),false,(874703/1000000)⟩, ⟨areaIndex (1,2,3),false,(685765467/1000000000)⟩,
   ⟨areaIndex (0,3,9),false,(392001/500000)⟩, ⟨areaIndex (0,2,9),false,(672770937999/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(4453091509/5000000000)⟩,
   ⟨areaIndex (0,1,9),false,(743637493563/1000000000000)⟩, ⟨areaIndex (0,1,8),false,(666261575969/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(61921439553/100000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(151555363289/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (81310815141/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (81652689/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (793686848899/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955659367/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (874703/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (342884450703/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (988347379/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (874703/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (685765467/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (392001/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (672770937999/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (4453091509/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (743637493563/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (666261575969/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (61921439553/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (151555363289/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 4 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 0 3 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 9 0 1 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,7,9)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,2,3,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,5,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,9) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,3) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,3,9) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (1,5,8) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,5,8) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 5 1 3 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 8 9 1 2 3 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,3,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 8 9 0 2 3 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,1,7,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 9 0 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 52, 30],⟨areaIndex (0,3,7),false,(518619/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 52, 30],⟨areaIndex (0,3,8),false,(518619/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 35, 19],⟨areaIndex (1,4,8),false,(688703/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 36, 39, 37, 0],⟨areaIndex (1,7,9),true,(106273/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 31, 57, 34, 7],⟨areaIndex (0,2,7),true,(94687/1000000)⟩⟩, .regular ⟨.polynomial 5,[63, 34, 59, 43, 13],⟨areaIndex (0,3,8),true,(135223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 35, 44, 37, 14],⟨areaIndex (3,5,8),true,(178091/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 27, 51, 37, 6],⟨areaIndex (2,7,9),true,(100969/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 37, 59, 46, 6],⟨areaIndex (1,2,8),true,(100061/1000000)⟩⟩, .regular ⟨.polynomial 9,[25, 50, 26, 49, 27, 47, 14],⟨areaIndex (4,5,8),true,(79823/500000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 63, 54, 41, 59, 37, 12],⟨areaIndex (0,3,7),true,(73351/500000)⟩⟩, .regular ⟨.polynomial 11,[51, 55, 61, 7, 68, 31, 25],⟨areaIndex (5,7,9),true,(22661/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(22661/200000)⟩, ⟨areaIndex (0,3,7),true,(73351/500000)⟩, ⟨areaIndex (4,5,8),true,(79823/500000)⟩,
   ⟨areaIndex (1,2,8),true,(100061/1000000)⟩, ⟨areaIndex (2,7,9),true,(100969/1000000)⟩, ⟨areaIndex (3,5,8),true,(178091/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(135223/1000000)⟩, ⟨areaIndex (0,2,7),true,(94687/1000000)⟩, ⟨areaIndex (1,7,9),true,(106273/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(688703/1000000)⟩, ⟨areaIndex (0,3,8),false,(518619/1000000)⟩, ⟨areaIndex (0,3,7),false,(518619/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[68, 1, 51],⟨areaIndex (0,1,3),true,(166351/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 57, 5],⟨areaIndex (0,2,9),true,(18041/62500)⟩⟩,
   .regular ⟨.polynomial 14,[5, 52, 43],⟨areaIndex (1,2,3),true,(286061/1000000)⟩⟩, .regular ⟨.polynomial 15,[50, 11, 3],⟨areaIndex (1,5,9),true,(156289/500000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 35, 32],⟨areaIndex (3,5,9),true,(364091/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(286061/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 19,[51],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[33, 54, 65, 76, 6, 62, 44],⟨areaIndex (2,7,9),true,(12031/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[31, 0, 65, 16, 71, 52, 4],⟨areaIndex (3,5,7),true,(26779/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[32, 1, 66, 17, 68, 48, 38],⟨areaIndex (5,7,8),true,(118711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[32, 42, 66, 17, 82, 8, 65],⟨areaIndex (1,2,8),true,(115901/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(115901/1000000)⟩, ⟨areaIndex (5,7,8),true,(118711/1000000)⟩, ⟨areaIndex (3,5,7),true,(26779/125000)⟩,
   ⟨areaIndex (2,7,9),true,(12031/100000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(286061/1000000)⟩, ⟨areaIndex (3,5,9),true,(364091/1000000)⟩, ⟨areaIndex (1,5,9),true,(156289/500000)⟩,
   ⟨areaIndex (1,2,3),true,(286061/1000000)⟩, ⟨areaIndex (0,2,9),true,(18041/62500)⟩, ⟨areaIndex (0,1,3),true,(166351/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[32, 53, 62, 0, 11, 78],⟨areaIndex (0,3,8),true,(34809/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[33, 54, 63, 1, 7, 6],⟨areaIndex (2,5,8),false,(622201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[7, 4, 53, 56, 8, 66],⟨areaIndex (1,5,7),true,(65529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 4, 52, 54, 86, 84, 82],⟨areaIndex (0,1,7),true,(120801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[2, 5, 53, 55, 60, 51, 50],⟨areaIndex (3,4,7),true,(128487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[30, 45, 48, 22, 18, 76, 73],⟨areaIndex (0,7,8),true,(24779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[31, 46, 49, 23, 15, 12, 72],⟨areaIndex (1,2,8),true,(68489/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, false⟩,[31, 47, 48, 21, 67, 15],⟨areaIndex (1,8,9),true,(14391/125000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 53],⟨areaIndex (0,2,3),true,(349483/500000)⟩⟩, .regular ⟨.polynomial 21,[54, 10],⟨areaIndex (2,3,5),true,(718561/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 4, 68],⟨areaIndex (0,1,8),true,(312917/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 78, 54],⟨areaIndex (0,3,9),true,(81309/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(81309/250000)⟩, ⟨areaIndex (0,1,8),true,(312917/1000000)⟩, ⟨areaIndex (2,3,5),true,(718561/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(349483/500000)⟩, ⟨areaIndex (1,8,9),true,(14391/125000)⟩, ⟨areaIndex (1,2,8),true,(68489/500000)⟩,
   ⟨areaIndex (0,7,8),true,(24779/250000)⟩, ⟨areaIndex (3,4,7),true,(128487/1000000)⟩, ⟨areaIndex (0,1,7),true,(120801/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(65529/500000)⟩, ⟨areaIndex (2,5,8),false,(622201/1000000)⟩, ⟨areaIndex (0,3,8),true,(34809/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[5, 74, 65],⟨areaIndex (1,2,3),true,(161489/500000)⟩⟩, .regular ⟨.polynomial 25,[75, 5, 56],⟨areaIndex (1,3,9),true,(37641/125000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 72, 15],⟨areaIndex (1,5,8),true,(342769/1000000)⟩⟩, .regular ⟨.polynomial 27,[66, 64, 16],⟨areaIndex (2,5,8),true,(304711/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[67, 19, 28],⟨areaIndex (2,5,9),true,(65323/200000)⟩⟩, .regular ⟨.polynomial 4,[8, 68, 94, 71, 22],⟨areaIndex (0,2,7),true,(25069/250000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 2, 24, 71, 23],⟨areaIndex (1,2,8),true,(137837/1000000)⟩⟩, .regular ⟨.polynomial 6,[83, 72, 81, 9, 51],⟨areaIndex (3,5,8),true,(90711/500000)⟩⟩,
   .regular ⟨.polynomial 30,[101, 10, 94, 26, 50],⟨areaIndex (0,2,5),true,(94531/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 68, 93, 11, 25],⟨areaIndex (0,3,5),true,(52439/500000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 1, 90, 12, 10, 73, 48],⟨areaIndex (0,3,7),true,(9721/62500)⟩⟩, .regular ⟨.polynomial 32,[86, 6, 67, 29, 9, 74, 28],⟨areaIndex (1,7,9),true,(3809/25000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(3809/25000)⟩, ⟨areaIndex (0,3,7),true,(9721/62500)⟩, ⟨areaIndex (0,3,5),true,(52439/500000)⟩,
   ⟨areaIndex (0,2,5),true,(94531/1000000)⟩, ⟨areaIndex (3,5,8),true,(90711/500000)⟩, ⟨areaIndex (1,2,8),true,(137837/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(25069/250000)⟩, ⟨areaIndex (2,5,9),true,(65323/200000)⟩, ⟨areaIndex (2,5,8),true,(304711/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(342769/1000000)⟩, ⟨areaIndex (1,3,9),true,(37641/125000)⟩, ⟨areaIndex (1,2,3),true,(161489/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[88, 92, 2, 0, 105, 68, 62],⟨areaIndex (5,7,9),true,(60349/500000)⟩⟩, .regular ⟨.polynomial 33,[12, 65, 89, 73, 31, 68, 30],⟨areaIndex (1,8,9),true,(125939/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 3, 89],⟨areaIndex (0,1,3),true,(369337/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 95, 30],⟨areaIndex (0,2,9),true,(156793/500000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 90, 81],⟨areaIndex (1,2,3),true,(323837/1000000)⟩⟩, .regular ⟨.polynomial 34,[91, 3, 72],⟨areaIndex (1,3,9),true,(311939/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 73, 70],⟨areaIndex (3,5,9),true,(183711/500000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(323837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[69, 90, 26, 28, 4, 98, 80],⟨areaIndex (2,7,9),true,(12379/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[69, 9, 101, 29, 103, 18, 73],⟨areaIndex (5,7,8),true,(31059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[68, 1, 102, 16, 12, 24, 3],⟨areaIndex (3,5,7),true,(114421/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[67, 88, 97, 16, 8, 26],⟨areaIndex (0,3,8),true,(144877/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(144877/1000000)⟩, ⟨areaIndex (3,5,7),true,(114421/500000)⟩, ⟨areaIndex (5,7,8),true,(31059/250000)⟩,
   ⟨areaIndex (2,7,9),true,(12379/100000)⟩, ⟨areaIndex (1,2,5),true,(323837/1000000)⟩, ⟨areaIndex (3,5,9),true,(183711/500000)⟩,
   ⟨areaIndex (1,3,9),true,(311939/1000000)⟩, ⟨areaIndex (1,2,3),true,(323837/1000000)⟩, ⟨areaIndex (0,2,9),true,(156793/500000)⟩,
   ⟨areaIndex (0,1,3),true,(369337/1000000)⟩, ⟨areaIndex (1,8,9),true,(125939/1000000)⟩, ⟨areaIndex (5,7,9),true,(60349/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[68, 89, 98, 17, 4, 41],⟨areaIndex (2,5,8),false,(308539/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[68, 32, 98, 100, 118, 15, 109],⟨areaIndex (0,5,7),true,(47131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[43, 3, 89, 92, 6, 102],⟨areaIndex (1,5,7),true,(145197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[44, 4, 90, 93, 44],⟨areaIndex (2,3,7),false,(292579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[0, 85, 89, 93, 19, 18, 2],⟨areaIndex (0,5,8),true,(95991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 7, 90, 92, 124, 122, 30],⟨areaIndex (0,1,7),true,(126143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 8, 91, 93, 98, 89, 88],⟨areaIndex (3,4,7),true,(130447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[68, 83, 86, 23, 20, 5, 111],⟨areaIndex (0,7,8),true,(50133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[69, 84, 87, 24, 15, 12, 110],⟨areaIndex (1,2,8),true,(145583/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 90],⟨areaIndex (0,2,3),true,(175029/250000)⟩⟩,
   .regular ⟨.polynomial 21,[91, 12],⟨areaIndex (2,3,5),true,(362043/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 114, 90],⟨areaIndex (0,3,9),true,(330877/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(330877/1000000)⟩, ⟨areaIndex (2,3,5),true,(362043/500000)⟩, ⟨areaIndex (0,2,3),true,(175029/250000)⟩,
   ⟨areaIndex (1,2,8),true,(145583/1000000)⟩, ⟨areaIndex (0,7,8),true,(50133/500000)⟩, ⟨areaIndex (3,4,7),true,(130447/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(126143/1000000)⟩, ⟨areaIndex (0,5,8),true,(95991/1000000)⟩, ⟨areaIndex (2,3,7),false,(292579/500000)⟩,
   ⟨areaIndex (1,5,7),true,(145197/1000000)⟩, ⟨areaIndex (0,5,7),true,(47131/500000)⟩, ⟨areaIndex (2,5,8),false,(308539/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[3, 110, 101],⟨areaIndex (1,2,3),true,(331583/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 107, 15],⟨areaIndex (1,5,8),true,(362433/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[101, 99, 16],⟨areaIndex (2,5,8),true,(77559/250000)⟩⟩, .regular ⟨.polynomial 28,[102, 18, 26],⟨areaIndex (2,5,9),true,(21093/62500)⟩⟩,
   .regular ⟨.polynomial 4,[6, 103, 31, 106, 57],⟨areaIndex (0,2,7),true,(20173/200000)⟩⟩, .regular ⟨.polynomial 29,[4, 2, 21, 106, 58],⟨areaIndex (1,2,8),true,(146621/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[118, 107, 116, 7, 86],⟨areaIndex (3,5,8),true,(182171/1000000)⟩⟩, .regular ⟨.polynomial 30,[136, 8, 33, 23, 85],⟨areaIndex (0,2,5),true,(102497/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 103, 128, 9, 60],⟨areaIndex (0,3,5),true,(53309/500000)⟩⟩, .regular ⟨.polynomial 10,[101, 1, 125, 10, 9, 108, 83],⟨areaIndex (0,3,7),true,(31929/200000)⟩⟩,
   .regular ⟨.polynomial 32,[121, 6, 102, 26, 28, 109, 63],⟨areaIndex (1,7,9),true,(41551/250000)⟩⟩, .regular ⟨.polynomial 11,[123, 127, 2, 0, 140, 103, 97],⟨areaIndex (5,7,9),true,(12281/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(12281/100000)⟩, ⟨areaIndex (1,7,9),true,(41551/250000)⟩, ⟨areaIndex (0,3,7),true,(31929/200000)⟩,
   ⟨areaIndex (0,3,5),true,(53309/500000)⟩, ⟨areaIndex (0,2,5),true,(102497/1000000)⟩, ⟨areaIndex (3,5,8),true,(182171/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(146621/1000000)⟩, ⟨areaIndex (0,2,7),true,(20173/200000)⟩, ⟨areaIndex (2,5,9),true,(21093/62500)⟩,
   ⟨areaIndex (2,5,8),true,(77559/250000)⟩, ⟨areaIndex (1,5,8),true,(362433/1000000)⟩, ⟨areaIndex (1,2,3),true,(331583/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 35,[14, 100, 3, 108, 4, 103, 65],⟨areaIndex (0,8,9),true,(23307/250000)⟩⟩, .regular ⟨.polynomial 33,[12, 101, 125, 109, 29, 104, 66],⟨areaIndex (1,8,9),true,(26139/200000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 4, 125],⟨areaIndex (0,1,3),true,(94697/250000)⟩⟩, .regular ⟨.polynomial 36,[21, 131, 4],⟨areaIndex (0,1,9),true,(385347/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 132, 31],⟨areaIndex (0,2,9),true,(63531/200000)⟩⟩, .regular ⟨.polynomial 14,[11, 127, 118],⟨areaIndex (1,2,3),true,(332621/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[128, 4, 109],⟨areaIndex (1,3,9),true,(63339/200000)⟩⟩, .regular ⟨.polynomial 16,[12, 110, 107],⟨areaIndex (3,5,9),true,(368171/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(332621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[106, 127, 25, 27, 4, 135, 117],⟨areaIndex (2,7,9),true,(62179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[106, 11, 138, 28, 29, 20, 110],⟨areaIndex (5,7,8),true,(31841/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[105, 1, 139, 18, 14, 24, 3],⟨areaIndex (3,5,7),true,(115593/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(115593/500000)⟩, ⟨areaIndex (5,7,8),true,(31841/250000)⟩, ⟨areaIndex (2,7,9),true,(62179/500000)⟩,
   ⟨areaIndex (1,2,5),true,(332621/1000000)⟩, ⟨areaIndex (3,5,9),true,(368171/1000000)⟩, ⟨areaIndex (1,3,9),true,(63339/200000)⟩,
   ⟨areaIndex (1,2,3),true,(332621/1000000)⟩, ⟨areaIndex (0,2,9),true,(63531/200000)⟩, ⟨areaIndex (0,1,9),true,(385347/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(94697/250000)⟩, ⟨areaIndex (1,8,9),true,(26139/200000)⟩, ⟨areaIndex (0,8,9),true,(23307/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[104, 125, 134, 18, 9, 26],⟨areaIndex (0,3,8),true,(29263/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[105, 126, 135, 19, 4, 78],⟨areaIndex (2,5,8),false,(615887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[105, 31, 135, 137, 155, 17, 146],⟨areaIndex (0,5,7),true,(94447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[80, 3, 126, 129, 6, 139],⟨areaIndex (1,5,7),true,(148273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[81, 4, 127, 130, 81],⟨areaIndex (2,3,7),false,(291407/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[82, 22, 26, 130, 11, 8],⟨areaIndex (1,2,8),true,(147877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 123, 127, 131, 22, 21, 3],⟨areaIndex (0,5,8),true,(97673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 8, 128, 130, 135, 126, 125],⟨areaIndex (3,4,7),true,(16433/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[106, 20, 10, 131, 163, 161, 16],⟨areaIndex (0,1,7),true,(25451/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[106, 121, 124, 26, 23, 6, 149],⟨areaIndex (0,7,8),true,(20151/200000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 127],⟨areaIndex (0,2,3),true,(140121/200000)⟩⟩, .regular ⟨.polynomial 21,[128, 12],⟨areaIndex (2,3,5),true,(363607/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(363607/500000)⟩, ⟨areaIndex (0,2,3),true,(140121/200000)⟩, ⟨areaIndex (0,7,8),true,(20151/200000)⟩,
   ⟨areaIndex (0,1,7),true,(25451/200000)⟩, ⟨areaIndex (3,4,7),true,(16433/125000)⟩, ⟨areaIndex (0,5,8),true,(97673/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(147877/1000000)⟩, ⟨areaIndex (2,3,7),false,(291407/500000)⟩, ⟨areaIndex (1,5,7),true,(148273/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(94447/1000000)⟩, ⟨areaIndex (2,5,8),false,(615887/1000000)⟩, ⟨areaIndex (0,3,8),true,(29263/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[11, 23, 127],⟨areaIndex (0,3,9),true,(332543/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 147, 138],⟨areaIndex (1,2,3),true,(333877/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 144, 15],⟨areaIndex (1,5,8),true,(368637/1000000)⟩⟩, .regular ⟨.polynomial 27,[138, 136, 16],⟨areaIndex (2,5,8),true,(78341/250000)⟩⟩,
   .regular ⟨.polynomial 28,[139, 18, 28],⟨areaIndex (2,5,9),true,(42521/125000)⟩⟩, .regular ⟨.polynomial 4,[6, 140, 33, 143, 94],⟨areaIndex (0,2,7),true,(20673/200000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 2, 21, 143, 95],⟨areaIndex (1,2,8),true,(74729/500000)⟩⟩, .regular ⟨.polynomial 6,[155, 144, 153, 7, 123],⟨areaIndex (3,5,8),true,(36519/200000)⟩⟩,
   .regular ⟨.polynomial 30,[173, 8, 35, 23, 122],⟨areaIndex (0,2,5),true,(104309/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 140, 165, 9, 97],⟨areaIndex (0,3,5),true,(13407/125000)⟩⟩,
   .regular ⟨.polynomial 10,[138, 1, 162, 10, 9, 145, 120],⟨areaIndex (0,3,7),true,(160843/1000000)⟩⟩, .regular ⟨.polynomial 32,[158, 6, 139, 26, 28, 146, 100],⟨areaIndex (1,7,9),true,(42417/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(42417/250000)⟩, ⟨areaIndex (0,3,7),true,(160843/1000000)⟩, ⟨areaIndex (0,3,5),true,(13407/125000)⟩,
   ⟨areaIndex (0,2,5),true,(104309/1000000)⟩, ⟨areaIndex (3,5,8),true,(36519/200000)⟩, ⟨areaIndex (1,2,8),true,(74729/500000)⟩,
   ⟨areaIndex (0,2,7),true,(20673/200000)⟩, ⟨areaIndex (2,5,9),true,(42521/125000)⟩, ⟨areaIndex (2,5,8),true,(78341/250000)⟩,
   ⟨areaIndex (1,5,8),true,(368637/1000000)⟩, ⟨areaIndex (1,2,3),true,(333877/1000000)⟩, ⟨areaIndex (0,3,9),true,(332543/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[12, 164, 2, 26, 3, 140, 131],⟨areaIndex (5,7,9),true,(123589/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 137, 3, 145, 4, 140, 102],⟨areaIndex (0,8,9),true,(9353/100000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 138, 162, 146, 29, 141, 103],⟨areaIndex (1,8,9),true,(131831/1000000)⟩⟩, .regular ⟨.polynomial 12,[18, 4, 162],⟨areaIndex (0,1,3),true,(190549/500000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 168, 4],⟨areaIndex (0,1,9),true,(389923/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 169, 31],⟨areaIndex (0,2,9),true,(320723/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 164, 155],⟨areaIndex (1,2,3),true,(167729/500000)⟩⟩, .regular ⟨.polynomial 34,[165, 4, 146],⟨areaIndex (1,3,9),true,(317831/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 147, 144],⟨areaIndex (3,5,9),true,(73719/200000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(167729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[143, 164, 24, 25, 4, 172, 154],⟨areaIndex (2,7,9),true,(62393/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[143, 11, 175, 26, 28, 20, 147],⟨areaIndex (5,7,8),true,(128537/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(128537/1000000)⟩, ⟨areaIndex (2,7,9),true,(62393/500000)⟩, ⟨areaIndex (1,2,5),true,(167729/500000)⟩,
   ⟨areaIndex (3,5,9),true,(73719/200000)⟩, ⟨areaIndex (1,3,9),true,(317831/1000000)⟩, ⟨areaIndex (1,2,3),true,(167729/500000)⟩,
   ⟨areaIndex (0,2,9),true,(320723/1000000)⟩, ⟨areaIndex (0,1,9),true,(389923/1000000)⟩, ⟨areaIndex (0,1,3),true,(190549/500000)⟩,
   ⟨areaIndex (1,8,9),true,(131831/1000000)⟩, ⟨areaIndex (0,8,9),true,(9353/100000)⟩, ⟨areaIndex (5,7,9),true,(123589/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[142, 1, 176, 18, 14, 24, 3],⟨areaIndex (3,5,7),true,(233107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[141, 162, 171, 18, 9, 26],⟨areaIndex (0,3,8),true,(29339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[142, 163, 172, 19, 4, 115],⟨areaIndex (2,5,8),false,(307751/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[142, 31, 172, 174, 192, 17, 183],⟨areaIndex (0,5,7),true,(18903/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[117, 3, 163, 166, 6, 176],⟨areaIndex (1,5,7),true,(149707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[118, 4, 164, 167, 118],⟨areaIndex (2,3,7),false,(580893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[119, 22, 26, 167, 11, 8],⟨areaIndex (1,2,8),true,(30059/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 160, 164, 168, 22, 21, 3],⟨areaIndex (0,5,8),true,(49061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 8, 165, 167, 172, 163, 162],⟨areaIndex (3,4,7),true,(65921/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[143, 20, 10, 168, 200, 198, 16],⟨areaIndex (0,1,7),true,(127791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[143, 158, 161, 26, 23, 6, 186],⟨areaIndex (0,7,8),true,(100899/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 164],⟨areaIndex (0,2,3),true,(700749/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(700749/1000000)⟩, ⟨areaIndex (0,7,8),true,(100899/1000000)⟩, ⟨areaIndex (0,1,7),true,(127791/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(65921/500000)⟩, ⟨areaIndex (0,5,8),true,(49061/500000)⟩, ⟨areaIndex (1,2,8),true,(30059/200000)⟩,
   ⟨areaIndex (2,3,7),false,(580893/1000000)⟩, ⟨areaIndex (1,5,7),true,(149707/1000000)⟩, ⟨areaIndex (0,5,7),true,(18903/200000)⟩,
   ⟨areaIndex (2,5,8),false,(307751/500000)⟩, ⟨areaIndex (0,3,8),true,(29339/200000)⟩, ⟨areaIndex (3,5,7),true,(233107/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[165, 12],⟨areaIndex (2,3,5),true,(728387/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 23, 164],⟨areaIndex (0,3,9),true,(13329/40000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 184, 175],⟨areaIndex (1,2,3),true,(67259/200000)⟩⟩, .regular ⟨.polynomial 26,[10, 181, 15],⟨areaIndex (1,5,8),true,(92811/250000)⟩⟩,
   .regular ⟨.polynomial 27,[175, 173, 16],⟨areaIndex (2,5,8),true,(314537/1000000)⟩⟩, .regular ⟨.polynomial 28,[176, 18, 28],⟨areaIndex (2,5,9),true,(2731/8000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 177, 33, 180, 131],⟨areaIndex (0,2,7),true,(51969/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 2, 21, 180, 132],⟨areaIndex (1,2,8),true,(151019/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[192, 181, 190, 7, 160],⟨areaIndex (3,5,8),true,(91377/500000)⟩⟩, .regular ⟨.polynomial 30,[210, 8, 35, 23, 159],⟨areaIndex (0,2,5),true,(52471/500000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 177, 202, 9, 134],⟨areaIndex (0,3,5),true,(107489/1000000)⟩⟩, .regular ⟨.polynomial 10,[175, 1, 199, 10, 9, 182, 157],⟨areaIndex (0,3,7),true,(161283/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(161283/1000000)⟩, ⟨areaIndex (0,3,5),true,(107489/1000000)⟩, ⟨areaIndex (0,2,5),true,(52471/500000)⟩,
   ⟨areaIndex (3,5,8),true,(91377/500000)⟩, ⟨areaIndex (1,2,8),true,(151019/1000000)⟩, ⟨areaIndex (0,2,7),true,(51969/500000)⟩,
   ⟨areaIndex (2,5,9),true,(2731/8000)⟩, ⟨areaIndex (2,5,8),true,(314537/1000000)⟩, ⟨areaIndex (1,5,8),true,(92811/250000)⟩,
   ⟨areaIndex (1,2,3),true,(67259/200000)⟩, ⟨areaIndex (0,3,9),true,(13329/40000)⟩, ⟨areaIndex (2,3,5),true,(728387/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[195, 6, 176, 26, 28, 183, 137],⟨areaIndex (1,7,9),true,(170781/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 201, 2, 26, 3, 177, 168],⟨areaIndex (5,7,9),true,(61997/500000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 174, 3, 182, 4, 177, 139],⟨areaIndex (0,8,9),true,(93633/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 175, 199, 183, 29, 178, 140],⟨areaIndex (1,8,9),true,(13237/100000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 4, 199],⟨areaIndex (0,1,3),true,(191037/500000)⟩⟩, .regular ⟨.polynomial 36,[19, 205, 4],⟨areaIndex (0,1,9),true,(97893/250000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 206, 31],⟨areaIndex (0,2,9),true,(80431/250000)⟩⟩, .regular ⟨.polynomial 14,[11, 201, 192],⟨areaIndex (1,2,3),true,(337019/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[202, 4, 183],⟨areaIndex (1,3,9),true,(31837/100000)⟩⟩, .regular ⟨.polynomial 16,[12, 184, 181],⟨areaIndex (3,5,9),true,(184377/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(337019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[180, 201, 24, 25, 4, 209, 191],⟨areaIndex (2,7,9),true,(62463/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(62463/500000)⟩, ⟨areaIndex (1,2,5),true,(337019/1000000)⟩, ⟨areaIndex (3,5,9),true,(184377/500000)⟩,
   ⟨areaIndex (1,3,9),true,(31837/100000)⟩, ⟨areaIndex (1,2,3),true,(337019/1000000)⟩, ⟨areaIndex (0,2,9),true,(80431/250000)⟩,
   ⟨areaIndex (0,1,9),true,(97893/250000)⟩, ⟨areaIndex (0,1,3),true,(191037/500000)⟩, ⟨areaIndex (1,8,9),true,(13237/100000)⟩,
   ⟨areaIndex (0,8,9),true,(93633/1000000)⟩, ⟨areaIndex (5,7,9),true,(61997/500000)⟩, ⟨areaIndex (1,7,9),true,(170781/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[180, 11, 212, 26, 28, 20, 184],⟨areaIndex (5,7,8),true,(128973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[179, 1, 213, 18, 14, 24, 3],⟨areaIndex (3,5,7),true,(233681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[178, 199, 208, 18, 9, 26],⟨areaIndex (0,3,8),true,(73423/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[179, 200, 209, 19, 4, 152],⟨areaIndex (2,5,8),false,(61529/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[179, 31, 209, 211, 229, 17, 220],⟨areaIndex (0,5,7),true,(4727/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[154, 3, 200, 203, 6, 213],⟨areaIndex (1,5,7),true,(150321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[155, 4, 201, 204, 155],⟨areaIndex (2,3,7),false,(580319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[156, 22, 26, 204, 11, 8],⟨areaIndex (1,2,8),true,(15143/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 197, 201, 205, 22, 21, 3],⟨areaIndex (0,5,8),true,(49141/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 8, 202, 204, 209, 200, 199],⟨areaIndex (3,4,7),true,(32997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[180, 20, 10, 205, 237, 235, 16],⟨areaIndex (0,1,7),true,(25597/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[180, 195, 198, 26, 23, 6, 223],⟨areaIndex (0,7,8),true,(12619/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(12619/125000)⟩, ⟨areaIndex (0,1,7),true,(25597/200000)⟩, ⟨areaIndex (3,4,7),true,(32997/250000)⟩,
   ⟨areaIndex (0,5,8),true,(49141/500000)⟩, ⟨areaIndex (1,2,8),true,(15143/100000)⟩, ⟨areaIndex (2,3,7),false,(580319/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(150321/1000000)⟩, ⟨areaIndex (0,5,7),true,(4727/50000)⟩, ⟨areaIndex (2,5,8),false,(61529/100000)⟩,
   ⟨areaIndex (0,3,8),true,(73423/500000)⟩, ⟨areaIndex (3,5,7),true,(233681/1000000)⟩, ⟨areaIndex (5,7,8),true,(128973/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[0, 201],⟨areaIndex (0,2,3),true,(350401/500000)⟩⟩, .regular ⟨.polynomial 21,[202, 12],⟨areaIndex (2,3,5),true,(728823/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 23, 201],⟨areaIndex (0,3,9),true,(333479/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 221, 212],⟨areaIndex (1,2,3),true,(33743/100000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 218, 15],⟨areaIndex (1,5,8),true,(186147/500000)⟩⟩, .regular ⟨.polynomial 27,[212, 210, 16],⟨areaIndex (2,5,8),true,(314973/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[213, 18, 28],⟨areaIndex (2,5,9),true,(2137/6250)⟩⟩, .regular ⟨.polynomial 4,[6, 214, 33, 217, 168],⟨areaIndex (0,2,7),true,(52069/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 2, 21, 217, 169],⟨areaIndex (1,2,8),true,(30347/200000)⟩⟩, .regular ⟨.polynomial 6,[229, 218, 227, 7, 197],⟨areaIndex (3,5,8),true,(182813/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[247, 8, 35, 23, 196],⟨areaIndex (0,2,5),true,(6577/62500)⟩⟩, .regular ⟨.polynomial 31,[0, 214, 239, 9, 171],⟨areaIndex (0,3,5),true,(53791/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(53791/500000)⟩, ⟨areaIndex (0,2,5),true,(6577/62500)⟩, ⟨areaIndex (3,5,8),true,(182813/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(30347/200000)⟩, ⟨areaIndex (0,2,7),true,(52069/500000)⟩, ⟨areaIndex (2,5,9),true,(2137/6250)⟩,
   ⟨areaIndex (2,5,8),true,(314973/1000000)⟩, ⟨areaIndex (1,5,8),true,(186147/500000)⟩, ⟨areaIndex (1,2,3),true,(33743/100000)⟩,
   ⟨areaIndex (0,3,9),true,(333479/1000000)⟩, ⟨areaIndex (2,3,5),true,(728823/1000000)⟩, ⟨areaIndex (0,2,3),true,(350401/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 10,[212, 1, 236, 10, 9, 219, 194],⟨areaIndex (0,3,7),true,(80733/500000)⟩⟩, .regular ⟨.polynomial 32,[232, 6, 213, 26, 28, 220, 174],⟨areaIndex (1,7,9),true,(42843/250000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 238, 2, 26, 3, 214, 205],⟨areaIndex (5,7,9),true,(388/3125)⟩⟩, .regular ⟨.polynomial 35,[14, 211, 3, 219, 4, 214, 176],⟨areaIndex (0,8,9),true,(46839/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 212, 236, 220, 29, 215, 177],⟨areaIndex (1,8,9),true,(66323/500000)⟩⟩, .regular ⟨.polynomial 12,[18, 4, 236],⟨areaIndex (0,1,3),true,(382451/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 242, 4],⟨areaIndex (0,1,9),true,(392357/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 243, 31],⟨areaIndex (0,2,9),true,(20129/62500)⟩⟩,
   .regular ⟨.polynomial 14,[11, 238, 229],⟨areaIndex (1,2,3),true,(67547/200000)⟩⟩, .regular ⟨.polynomial 34,[239, 4, 220],⟨areaIndex (1,3,9),true,(159323/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 221, 218],⟨areaIndex (3,5,9),true,(368813/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(67547/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(67547/200000)⟩, ⟨areaIndex (3,5,9),true,(368813/1000000)⟩, ⟨areaIndex (1,3,9),true,(159323/500000)⟩,
   ⟨areaIndex (1,2,3),true,(67547/200000)⟩, ⟨areaIndex (0,2,9),true,(20129/62500)⟩, ⟨areaIndex (0,1,9),true,(392357/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(382451/1000000)⟩, ⟨areaIndex (1,8,9),true,(66323/500000)⟩, ⟨areaIndex (0,8,9),true,(46839/500000)⟩,
   ⟨areaIndex (5,7,9),true,(388/3125)⟩, ⟨areaIndex (1,7,9),true,(42843/250000)⟩, ⟨areaIndex (0,3,7),true,(80733/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[217, 238, 24, 25, 4, 246, 228],⟨areaIndex (2,7,9),true,(124973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[217, 11, 249, 26, 28, 20, 221],⟨areaIndex (5,7,8),true,(64573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[216, 1, 250, 18, 14, 24, 3],⟨areaIndex (3,5,7),true,(116947/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[215, 236, 245, 18, 9, 26],⟨areaIndex (0,3,8),true,(29381/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[216, 237, 246, 19, 4, 189],⟨areaIndex (2,5,8),false,(615193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[216, 31, 246, 248, 266, 17, 257],⟨areaIndex (0,5,7),true,(1891/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[191, 3, 237, 240, 6, 250],⟨areaIndex (1,5,7),true,(30117/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[192, 4, 238, 241, 192],⟨areaIndex (2,3,7),false,(290053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[193, 22, 26, 241, 11, 8],⟨areaIndex (1,2,8),true,(75957/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 234, 238, 242, 22, 21, 3],⟨areaIndex (0,5,8),true,(98351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 8, 239, 241, 246, 237, 236],⟨areaIndex (3,4,7),true,(66023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[217, 20, 10, 242, 274, 272, 16],⟨areaIndex (0,1,7),true,(128077/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(128077/1000000)⟩, ⟨areaIndex (3,4,7),true,(66023/500000)⟩, ⟨areaIndex (0,5,8),true,(98351/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(75957/500000)⟩, ⟨areaIndex (2,3,7),false,(290053/500000)⟩, ⟨areaIndex (1,5,7),true,(30117/200000)⟩,
   ⟨areaIndex (0,5,7),true,(1891/20000)⟩, ⟨areaIndex (2,5,8),false,(615193/1000000)⟩, ⟨areaIndex (0,3,8),true,(29381/200000)⟩,
   ⟨areaIndex (3,5,7),true,(116947/500000)⟩, ⟨areaIndex (5,7,8),true,(64573/500000)⟩, ⟨areaIndex (2,7,9),true,(124973/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[217, 232, 235, 26, 23, 6, 260],⟨areaIndex (0,7,8),true,(50487/500000)⟩⟩, .regular ⟨.polynomial 20,[0, 238],⟨areaIndex (0,2,3),true,(87603/125000)⟩⟩,
   .regular ⟨.polynomial 21,[239, 12],⟨areaIndex (2,3,5),true,(182249/250000)⟩⟩, .regular ⟨.polynomial 23,[11, 23, 238],⟨areaIndex (0,3,9),true,(333583/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 258, 249],⟨areaIndex (1,2,3),true,(168957/500000)⟩⟩, .regular ⟨.polynomial 26,[10, 255, 15],⟨areaIndex (1,5,8),true,(372731/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[249, 247, 16],⟨areaIndex (2,5,8),true,(157573/500000)⟩⟩, .regular ⟨.polynomial 28,[250, 18, 28],⟨areaIndex (2,5,9),true,(342133/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 251, 33, 254, 205],⟨areaIndex (0,2,7),true,(104229/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 2, 21, 254, 206],⟨areaIndex (1,2,8),true,(152041/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[266, 255, 264, 7, 234],⟨areaIndex (3,5,8),true,(182837/1000000)⟩⟩, .regular ⟨.polynomial 30,[284, 8, 35, 23, 233],⟨areaIndex (0,2,5),true,(52679/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(52679/500000)⟩, ⟨areaIndex (3,5,8),true,(182837/1000000)⟩, ⟨areaIndex (1,2,8),true,(152041/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(104229/1000000)⟩, ⟨areaIndex (2,5,9),true,(342133/1000000)⟩, ⟨areaIndex (2,5,8),true,(157573/500000)⟩,
   ⟨areaIndex (1,5,8),true,(372731/1000000)⟩, ⟨areaIndex (1,2,3),true,(168957/500000)⟩, ⟨areaIndex (0,3,9),true,(333583/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(182249/250000)⟩, ⟨areaIndex (0,2,3),true,(87603/125000)⟩, ⟨areaIndex (0,7,8),true,(50487/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 31,[0, 251, 276, 9, 208],⟨areaIndex (0,3,5),true,(107621/1000000)⟩⟩, .regular ⟨.polynomial 10,[249, 1, 273, 10, 9, 256, 231],⟨areaIndex (0,3,7),true,(161543/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[269, 6, 250, 26, 28, 257, 211],⟨areaIndex (1,7,9),true,(171643/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 275, 2, 26, 3, 251, 242],⟨areaIndex (5,7,9),true,(124229/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 248, 3, 256, 4, 251, 213],⟨areaIndex (0,8,9),true,(93697/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 249, 273, 257, 29, 252, 214],⟨areaIndex (1,8,9),true,(132769/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 4, 273],⟨areaIndex (0,1,3),true,(19131/50000)⟩⟩, .regular ⟨.polynomial 36,[19, 279, 4],⟨areaIndex (0,1,9),true,(4909/12500)⟩⟩,
   .regular ⟨.polynomial 13,[11, 280, 31],⟨areaIndex (0,2,9),true,(161101/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 275, 266],⟨areaIndex (1,2,3),true,(338041/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[276, 4, 257],⟨areaIndex (1,3,9),true,(318769/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 258, 255],⟨areaIndex (3,5,9),true,(368837/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(368837/1000000)⟩, ⟨areaIndex (1,3,9),true,(318769/1000000)⟩, ⟨areaIndex (1,2,3),true,(338041/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(161101/500000)⟩, ⟨areaIndex (0,1,9),true,(4909/12500)⟩, ⟨areaIndex (0,1,3),true,(19131/50000)⟩,
   ⟨areaIndex (1,8,9),true,(132769/1000000)⟩, ⟨areaIndex (0,8,9),true,(93697/1000000)⟩, ⟨areaIndex (5,7,9),true,(124229/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(171643/1000000)⟩, ⟨areaIndex (0,3,7),true,(161543/1000000)⟩, ⟨areaIndex (0,3,5),true,(107621/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(338041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[254, 275, 24, 25, 4, 283, 265],⟨areaIndex (2,7,9),true,(124993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[254, 11, 286, 26, 28, 20, 258],⟨areaIndex (5,7,8),true,(64609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[253, 1, 287, 18, 14, 24, 3],⟨areaIndex (3,5,7),true,(46797/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[252, 273, 282, 18, 9, 26],⟨areaIndex (0,3,8),true,(146931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[253, 274, 283, 19, 4, 226],⟨areaIndex (2,5,8),false,(38447/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[253, 31, 283, 285, 303, 17, 294],⟨areaIndex (0,5,7),true,(47277/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[228, 3, 274, 277, 6, 287],⟨areaIndex (1,5,7),true,(75349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[229, 4, 275, 278, 229],⟨areaIndex (2,3,7),false,(116003/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[230, 22, 26, 278, 11, 8],⟨areaIndex (1,2,8),true,(38029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 271, 275, 279, 22, 21, 3],⟨areaIndex (0,5,8),true,(98381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 8, 276, 278, 283, 274, 273],⟨areaIndex (3,4,7),true,(13207/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(13207/100000)⟩, ⟨areaIndex (0,5,8),true,(98381/1000000)⟩, ⟨areaIndex (1,2,8),true,(38029/250000)⟩,
   ⟨areaIndex (2,3,7),false,(116003/200000)⟩, ⟨areaIndex (1,5,7),true,(75349/500000)⟩, ⟨areaIndex (0,5,7),true,(47277/500000)⟩,
   ⟨areaIndex (2,5,8),false,(38447/62500)⟩, ⟨areaIndex (0,3,8),true,(146931/1000000)⟩, ⟨areaIndex (3,5,7),true,(46797/200000)⟩,
   ⟨areaIndex (5,7,8),true,(64609/500000)⟩, ⟨areaIndex (2,7,9),true,(124993/1000000)⟩, ⟨areaIndex (1,2,5),true,(338041/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[254, 20, 10, 279, 311, 309, 16],⟨areaIndex (0,1,7),true,(128119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[254, 269, 272, 26, 23, 6, 297],⟨areaIndex (0,7,8),true,(100983/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 275],⟨areaIndex (0,2,3),true,(700833/1000000)⟩⟩, .regular ⟨.polynomial 21,[276, 12],⟨areaIndex (2,3,5),true,(182267/250000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 23, 275],⟨areaIndex (0,3,9),true,(83407/250000)⟩⟩, .regular ⟨.polynomial 24,[7, 295, 286],⟨areaIndex (1,2,3),true,(84529/250000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 292, 15],⟨areaIndex (1,5,8),true,(93229/250000)⟩⟩, .regular ⟨.polynomial 27,[286, 284, 16],⟨areaIndex (2,5,8),true,(157609/500000)⟩⟩,
   .regular ⟨.polynomial 28,[287, 18, 28],⟨areaIndex (2,5,9),true,(171111/500000)⟩⟩, .regular ⟨.polynomial 4,[6, 288, 33, 291, 242],⟨areaIndex (0,2,7),true,(104269/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 2, 21, 291, 243],⟨areaIndex (1,2,8),true,(152169/1000000)⟩⟩, .regular ⟨.polynomial 6,[303, 292, 301, 7, 271],⟨areaIndex (3,5,8),true,(182847/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(182847/1000000)⟩, ⟨areaIndex (1,2,8),true,(152169/1000000)⟩, ⟨areaIndex (0,2,7),true,(104269/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(171111/500000)⟩, ⟨areaIndex (2,5,8),true,(157609/500000)⟩, ⟨areaIndex (1,5,8),true,(93229/250000)⟩,
   ⟨areaIndex (1,2,3),true,(84529/250000)⟩, ⟨areaIndex (0,3,9),true,(83407/250000)⟩, ⟨areaIndex (2,3,5),true,(182267/250000)⟩,
   ⟨areaIndex (0,2,3),true,(700833/1000000)⟩, ⟨areaIndex (0,7,8),true,(100983/1000000)⟩, ⟨areaIndex (0,1,7),true,(128119/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[321, 8, 35, 23, 270],⟨areaIndex (0,2,5),true,(105411/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 288, 313, 9, 245],⟨areaIndex (0,3,5),true,(107637/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[286, 1, 310, 10, 9, 293, 268],⟨areaIndex (0,3,7),true,(6463/40000)⟩⟩, .regular ⟨.polynomial 32,[306, 6, 287, 26, 28, 294, 248],⟨areaIndex (1,7,9),true,(171759/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 312, 2, 26, 3, 288, 279],⟨areaIndex (5,7,9),true,(62129/500000)⟩⟩, .regular ⟨.polynomial 35,[14, 285, 3, 293, 4, 288, 250],⟨areaIndex (0,8,9),true,(18741/200000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 286, 310, 294, 29, 289, 251],⟨areaIndex (1,8,9),true,(132821/1000000)⟩⟩, .regular ⟨.polynomial 12,[18, 4, 310],⟨areaIndex (0,1,3),true,(191347/500000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 316, 4],⟨areaIndex (0,1,9),true,(196439/500000)⟩⟩, .regular ⟨.polynomial 13,[11, 317, 31],⟨areaIndex (0,2,9),true,(161131/500000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 312, 303],⟨areaIndex (1,2,3),true,(338169/1000000)⟩⟩, .regular ⟨.polynomial 34,[313, 4, 294],⟨areaIndex (1,3,9),true,(318821/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(318821/1000000)⟩, ⟨areaIndex (1,2,3),true,(338169/1000000)⟩, ⟨areaIndex (0,2,9),true,(161131/500000)⟩,
   ⟨areaIndex (0,1,9),true,(196439/500000)⟩, ⟨areaIndex (0,1,3),true,(191347/500000)⟩, ⟨areaIndex (1,8,9),true,(132821/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(18741/200000)⟩, ⟨areaIndex (5,7,9),true,(62129/500000)⟩, ⟨areaIndex (1,7,9),true,(171759/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(6463/40000)⟩, ⟨areaIndex (0,3,5),true,(107637/1000000)⟩, ⟨areaIndex (0,2,5),true,(105411/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 16,[12, 295, 292],⟨areaIndex (3,5,9),true,(368847/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(338169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[291, 312, 24, 25, 4, 320, 302],⟨areaIndex (2,7,9),true,(125001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[291, 11, 323, 26, 28, 20, 295],⟨areaIndex (5,7,8),true,(129249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[290, 1, 324, 18, 14, 24, 3],⟨areaIndex (3,5,7),true,(234023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[289, 310, 319, 18, 9, 26],⟨areaIndex (0,3,8),true,(73471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[289, 30, 319, 321, 339, 16, 330],⟨areaIndex (0,5,7),true,(23639/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[264, 2, 310, 313, 5, 323],⟨areaIndex (1,5,7),true,(30149/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[265, 3, 311, 314, 265],⟨areaIndex (2,3,7),false,(579977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[266, 21, 25, 314, 10, 7],⟨areaIndex (1,2,8),true,(152201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,5, true⟩,[1, 307, 311, 315, 21, 20, 3],⟨areaIndex (0,5,8),true,(49197/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[289, 18, 8, 314, 346, 344, 14],⟨areaIndex (0,1,7),true,(64069/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(64069/500000)⟩, ⟨areaIndex (0,5,8),true,(49197/500000)⟩, ⟨areaIndex (1,2,8),true,(152201/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(579977/1000000)⟩, ⟨areaIndex (1,5,7),true,(30149/200000)⟩, ⟨areaIndex (0,5,7),true,(23639/250000)⟩,
   ⟨areaIndex (0,3,8),true,(73471/500000)⟩, ⟨areaIndex (3,5,7),true,(234023/1000000)⟩, ⟨areaIndex (5,7,8),true,(129249/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(125001/1000000)⟩, ⟨areaIndex (1,2,5),true,(338169/1000000)⟩, ⟨areaIndex (3,5,9),true,(368847/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[289, 304, 307, 24, 21, 5, 332],⟨areaIndex (0,7,8),true,(100987/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 310],⟨areaIndex (0,2,3),true,(700837/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[311, 10],⟨areaIndex (2,3,5),true,(729099/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 21, 310],⟨areaIndex (0,3,9),true,(333647/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 330, 321],⟨areaIndex (1,2,3),true,(338201/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 327, 13],⟨areaIndex (1,5,8),true,(186497/500000)⟩⟩,
   .regular ⟨.polynomial 27,[321, 319, 14],⟨areaIndex (2,5,8),true,(315249/1000000)⟩⟩, .regular ⟨.polynomial 28,[322, 16, 26],⟨areaIndex (2,5,9),true,(342259/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 323, 31, 326, 277],⟨areaIndex (0,2,7),true,(52143/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 2, 19, 326, 278],⟨areaIndex (1,2,8),true,(4757/31250)⟩⟩,
   .regular ⟨.polynomial 6,[338, 327, 336, 7, 306],⟨areaIndex (3,5,8),true,(182851/1000000)⟩⟩, .regular ⟨.polynomial 30,[356, 8, 33, 21, 305],⟨areaIndex (0,2,5),true,(52717/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(52717/500000)⟩, ⟨areaIndex (3,5,8),true,(182851/1000000)⟩, ⟨areaIndex (1,2,8),true,(4757/31250)⟩,
   ⟨areaIndex (0,2,7),true,(52143/500000)⟩, ⟨areaIndex (2,5,9),true,(342259/1000000)⟩, ⟨areaIndex (2,5,8),true,(315249/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(186497/500000)⟩, ⟨areaIndex (1,2,3),true,(338201/1000000)⟩, ⟨areaIndex (0,3,9),true,(333647/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(729099/1000000)⟩, ⟨areaIndex (0,2,3),true,(700837/1000000)⟩, ⟨areaIndex (0,7,8),true,(100987/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 31,[0, 323, 348, 9, 280],⟨areaIndex (0,3,5),true,(26911/250000)⟩⟩, .regular ⟨.polynomial 10,[321, 1, 345, 10, 9, 328, 303],⟨areaIndex (0,3,7),true,(161589/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[341, 6, 322, 24, 26, 329, 283],⟨areaIndex (1,7,9),true,(171807/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 347, 2, 24, 3, 323, 314],⟨areaIndex (5,7,9),true,(12427/100000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 320, 3, 328, 4, 323, 285],⟨areaIndex (0,8,9),true,(93709/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 321, 345, 329, 27, 324, 286],⟨areaIndex (1,8,9),true,(132843/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 4, 345],⟨areaIndex (0,1,3),true,(382727/1000000)⟩⟩, .regular ⟨.polynomial 36,[19, 351, 4],⟨areaIndex (0,1,9),true,(78589/200000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 352, 29],⟨areaIndex (0,2,9),true,(322287/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 347, 338],⟨areaIndex (1,2,3),true,(21139/62500)⟩⟩,
   .regular ⟨.polynomial 34,[348, 4, 329],⟨areaIndex (1,3,9),true,(318843/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 330, 327],⟨areaIndex (3,5,9),true,(368851/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(368851/1000000)⟩, ⟨areaIndex (1,3,9),true,(318843/1000000)⟩, ⟨areaIndex (1,2,3),true,(21139/62500)⟩,
   ⟨areaIndex (0,2,9),true,(322287/1000000)⟩, ⟨areaIndex (0,1,9),true,(78589/200000)⟩, ⟨areaIndex (0,1,3),true,(382727/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(132843/1000000)⟩, ⟨areaIndex (0,8,9),true,(93709/1000000)⟩, ⟨areaIndex (5,7,9),true,(12427/100000)⟩,
   ⟨areaIndex (1,7,9),true,(171807/1000000)⟩, ⟨areaIndex (0,3,7),true,(161589/1000000)⟩, ⟨areaIndex (0,3,5),true,(26911/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(21139/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[326, 347, 24, 25, 4, 355, 337],⟨areaIndex (2,7,9),true,(31251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[326, 11, 358, 26, 27, 20, 330],⟨areaIndex (5,7,8),true,(64631/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[325, 1, 359, 18, 14, 24, 3],⟨areaIndex (3,5,7),true,(234039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,0,3, true⟩,[324, 345, 354, 18, 9, 26],⟨areaIndex (0,3,8),true,(146947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,2,5, false⟩,[325, 346, 355, 19, 4, 298],⟨areaIndex (2,5,8),false,(615127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[299, 2, 345, 348, 28, 18],⟨areaIndex (0,2,7),true,(104293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[300, 20, 24, 348, 9, 6],⟨areaIndex (1,2,8),true,(152237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[2, 5, 345, 347, 352, 343, 342],⟨areaIndex (3,4,7),true,(26417/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[323, 17, 7, 348, 380, 378, 13],⟨areaIndex (0,1,7),true,(25629/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[323, 338, 341, 23, 20, 39, 366],⟨areaIndex (0,7,8),true,(100989/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 344],⟨areaIndex (0,2,3),true,(700839/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(700839/1000000)⟩, ⟨areaIndex (0,7,8),true,(100989/1000000)⟩, ⟨areaIndex (0,1,7),true,(25629/200000)⟩,
   ⟨areaIndex (3,4,7),true,(26417/200000)⟩, ⟨areaIndex (1,2,8),true,(152237/1000000)⟩, ⟨areaIndex (0,2,7),true,(104293/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(615127/1000000)⟩, ⟨areaIndex (0,3,8),true,(146947/1000000)⟩, ⟨areaIndex (3,5,7),true,(234039/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(64631/500000)⟩, ⟨areaIndex (2,7,9),true,(31251/250000)⟩, ⟨areaIndex (1,2,5),true,(21139/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 21,[345, 9],⟨areaIndex (2,3,5),true,(91139/125000)⟩⟩, .regular ⟨.polynomial 22,[3, 2, 359],⟨areaIndex (0,1,8),true,(161067/500000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 370, 12],⟨areaIndex (0,2,9),true,(322297/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 22, 346],⟨areaIndex (0,3,9),true,(41707/125000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 366, 357],⟨areaIndex (1,2,3),true,(338237/1000000)⟩⟩, .regular ⟨.polynomial 27,[356, 354, 14],⟨areaIndex (2,5,8),true,(157631/500000)⟩⟩,
   .regular ⟨.polynomial 28,[357, 16, 26],⟨areaIndex (2,5,9),true,(171137/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 1, 18, 360, 312],⟨areaIndex (1,2,8),true,(152247/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[372, 361, 370, 7, 340],⟨areaIndex (3,5,8),true,(182853/1000000)⟩⟩, .regular ⟨.polynomial 30,[390, 8, 32, 20, 339],⟨areaIndex (0,2,5),true,(105443/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 357, 382, 9, 314],⟨areaIndex (0,3,5),true,(107647/1000000)⟩⟩, .regular ⟨.polynomial 10,[355, 1, 379, 10, 7, 362, 337],⟨areaIndex (0,3,7),true,(32319/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(32319/200000)⟩, ⟨areaIndex (0,3,5),true,(107647/1000000)⟩, ⟨areaIndex (0,2,5),true,(105443/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(182853/1000000)⟩, ⟨areaIndex (1,2,8),true,(152247/1000000)⟩, ⟨areaIndex (2,5,9),true,(171137/500000)⟩,
   ⟨areaIndex (2,5,8),true,(157631/500000)⟩, ⟨areaIndex (1,2,3),true,(338237/1000000)⟩, ⟨areaIndex (0,3,9),true,(41707/125000)⟩,
   ⟨areaIndex (0,2,9),true,(322297/1000000)⟩, ⟨areaIndex (0,1,8),true,(161067/500000)⟩, ⟨areaIndex (2,3,5),true,(91139/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 32,[375, 5, 356, 23, 25, 363, 317],⟨areaIndex (1,7,9),true,(42957/250000)⟩⟩, .regular ⟨.polynomial 33,[8, 353, 377, 361, 24, 356, 318],⟨areaIndex (1,8,9),true,(132853/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 382, 1],⟨areaIndex (0,1,9),true,(392973/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 377, 368],⟨areaIndex (1,2,3),true,(338247/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[378, 2, 359],⟨areaIndex (1,3,9),true,(318853/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 360, 357],⟨areaIndex (3,5,9),true,(368853/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(338247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[356, 377, 20, 21, 16, 385, 367],⟨areaIndex (2,7,9),true,(62503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[354, 0, 388, 25, 9, 19, 2],⟨areaIndex (3,5,7),true,(117023/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[352, 24, 382, 384, 402, 10, 393],⟨areaIndex (0,5,7),true,(94557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[327, 1, 373, 376, 6, 3],⟨areaIndex (1,2,7),true,(138729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[328, 2, 374, 377, 4, 387],⟨areaIndex (1,5,7),true,(75387/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(75387/500000)⟩, ⟨areaIndex (1,2,7),true,(138729/1000000)⟩, ⟨areaIndex (0,5,7),true,(94557/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(117023/500000)⟩, ⟨areaIndex (2,7,9),true,(62503/500000)⟩, ⟨areaIndex (1,2,5),true,(338247/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(368853/1000000)⟩, ⟨areaIndex (1,3,9),true,(318853/1000000)⟩, ⟨areaIndex (1,2,3),true,(338247/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(392973/1000000)⟩, ⟨areaIndex (1,8,9),true,(132853/1000000)⟩, ⟨areaIndex (1,7,9),true,(42957/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[329, 15, 18, 377, 8, 5],⟨areaIndex (1,2,8),true,(38063/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[350, 365, 368, 16, 13, 3, 393],⟨areaIndex (0,7,8),true,(10099/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(10099/100000)⟩, ⟨areaIndex (1,2,8),true,(38063/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(161067/500000)⟩, ⟨areaIndex (0,1,9),true,(392973/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(700839/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(10099/100000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(338247/1000000)⟩, ⟨areaIndex (1,2,7),true,(138729/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(38063/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(318853/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,7),true,(75387/500000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmmpmStage0
