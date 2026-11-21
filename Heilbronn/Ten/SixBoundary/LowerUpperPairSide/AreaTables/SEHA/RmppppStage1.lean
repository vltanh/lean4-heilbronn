module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(312153/500000)), ((21139/200000),(589857/1000000)), ((138221/250000),(881577/1000000)), ((9149/20000),(907/1000)), ((138221/250000),(881577/1000000)), ((495557/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8003/25000),(788577/1000000)), ((101939/500000),(94279/125000)), ((108791/1000000),(569637/1000000)), ((333969/1000000),(838411/1000000)), ((714507/1000000),(1)), ((119863/1000000),(274719/500000))]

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
   Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(20396743909/31250000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(237145447/250000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(436761264219/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(9649744329/12500000000)⟩, ⟨areaIndex (0,1,3),false,(395527517379/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(63238735781/500000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(138221/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (20396743909/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237145447/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (436761264219/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (9649744329/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (395527517379/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (63238735781/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (138221/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 1 2 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 7 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 5 0 2 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 0 3 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 2 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,5,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,4,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (3,8,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 5 0 3 4 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 3 7 0 2 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (0,5,7) 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,3,5,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 0 4 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 24, 15],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[55, 47, 53, 52, 10],⟨areaIndex (0,2,5),true,(12527/125000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 27, 0, 30, 3],⟨areaIndex (0,2,7),true,(185547/1000000)⟩⟩, .regular ⟨.polynomial 3,[35, 28, 34, 31, 4],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 40, 51, 41, 14],⟨areaIndex (3,5,7),true,(11439/100000)⟩⟩, .regular ⟨.polynomial 5,[34, 0, 30, 27, 7],⟨areaIndex (4,5,7),true,(111043/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 18, 30, 1, 6],⟨areaIndex (3,5,8),true,(7199/62500)⟩⟩, .regular ⟨.polynomial 7,[36, 19, 31, 1, 7],⟨areaIndex (4,5,8),true,(114707/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 62, 33, 61, 4, 60, 10],⟨areaIndex (0,1,7),true,(104127/1000000)⟩⟩, .regular ⟨.polynomial 9,[34, 53, 21, 60, 33, 54, 14],⟨areaIndex (2,7,8),true,(13857/125000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 53, 32, 7, 39, 57, 12],⟨areaIndex (0,4,7),true,(60531/500000)⟩⟩, .regular ⟨.polynomial 11,[62, 45, 38, 63, 55, 51, 14],⟨areaIndex (0,2,8),true,(3049/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(3049/31250)⟩, ⟨areaIndex (0,4,7),true,(60531/500000)⟩, ⟨areaIndex (2,7,8),true,(13857/125000)⟩,
   ⟨areaIndex (0,1,7),true,(104127/1000000)⟩, ⟨areaIndex (4,5,8),true,(114707/1000000)⟩, ⟨areaIndex (3,5,8),true,(7199/62500)⟩,
   ⟨areaIndex (4,5,7),true,(111043/1000000)⟩, ⟨areaIndex (3,5,7),true,(11439/100000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩,
   ⟨areaIndex (0,2,7),true,(185547/1000000)⟩, ⟨areaIndex (0,2,5),true,(12527/125000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 40, 55, 44, 59, 41, 19],⟨areaIndex (3,5,7),true,(70061/500000)⟩⟩, .regular ⟨.polynomial 13,[64, 24, 57, 36, 1, 27, 12],⟨areaIndex (0,7,9),true,(497/5000)⟩⟩,
   .regular ⟨.polynomial 14,[61, 0, 31],⟨areaIndex (0,3,9),true,(1427/5000)⟩⟩, .regular ⟨.polynomial 15,[59, 57, 7],⟨areaIndex (0,4,5),true,(300707/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 6, 34],⟨areaIndex (2,3,8),true,(157273/500000)⟩⟩, .regular ⟨.polynomial 17,[41, 7, 29],⟨areaIndex (2,5,7),true,(37107/125000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (0,2,5),true,(300707/1000000)⟩⟩, .regular ⟨.polynomial 19,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[30, 56, 67, 11, 72, 24],⟨areaIndex (1,5,7),false,(37321/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[29, 17, 68, 18, 5, 50, 43],⟨areaIndex (4,5,7),true,(36661/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[29, 50, 11, 19, 7, 52, 41],⟨areaIndex (3,7,9),true,(7081/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[29, 0, 9, 70, 67, 43, 36],⟨areaIndex (4,7,8),true,(4599/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(4599/40000)⟩, ⟨areaIndex (3,7,9),true,(7081/62500)⟩, ⟨areaIndex (4,5,7),true,(36661/200000)⟩,
   ⟨areaIndex (1,5,7),false,(37321/50000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(300707/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(37107/125000)⟩, ⟨areaIndex (2,3,8),true,(157273/500000)⟩, ⟨areaIndex (0,4,5),true,(300707/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(1427/5000)⟩, ⟨areaIndex (0,7,9),true,(497/5000)⟩, ⟨areaIndex (3,5,7),true,(70061/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[29, 16, 66, 68, 71, 45, 11],⟨areaIndex (3,7,8),true,(12331/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 37, 58, 59, 63, 47, 46],⟨areaIndex (3,4,8),true,(99547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[6, 19, 50, 9, 58, 27],⟨areaIndex (2,4,8),false,(333543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[28, 5, 9, 55, 78, 8],⟨areaIndex (0,2,7),true,(27237/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[29, 6, 10, 56, 29],⟨areaIndex (2,5,7),false,(75659/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[2, 5, 19, 57, 59, 48, 45],⟨areaIndex (3,7,9),true,(11893/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[1, 42, 20, 54, 59, 8],⟨areaIndex (4,5,8),true,(134797/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 43],⟨areaIndex (2,3,5),true,(349249/500000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 44],⟨areaIndex (2,4,5),true,(28593/40000)⟩⟩, .regular ⟨.polynomial 22,[77, 75, 2],⟨areaIndex (0,4,5),true,(320797/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 4, 45],⟨areaIndex (3,8,9),true,(155289/500000)⟩⟩, .regular ⟨.polynomial 3,[67, 17, 3, 63, 36],⟨areaIndex (2,3,7),true,(113563/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(113563/1000000)⟩, ⟨areaIndex (3,8,9),true,(155289/500000)⟩, ⟨areaIndex (0,4,5),true,(320797/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(28593/40000)⟩, ⟨areaIndex (2,3,5),true,(349249/500000)⟩, ⟨areaIndex (4,5,8),true,(134797/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(11893/100000)⟩, ⟨areaIndex (2,5,7),false,(75659/125000)⟩, ⟨areaIndex (0,2,7),true,(27237/125000)⟩,
   ⟨areaIndex (2,4,8),false,(333543/500000)⟩, ⟨areaIndex (3,4,8),true,(99547/1000000)⟩, ⟨areaIndex (3,7,8),true,(12331/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 6,[4, 48, 60, 23, 7],⟨areaIndex (3,5,8),true,(128853/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 49, 61, 15, 8],⟨areaIndex (4,5,8),true,(137997/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 82, 50, 89, 62, 27, 43],⟨areaIndex (2,7,8),true,(116359/1000000)⟩⟩, .regular ⟨.polynomial 24,[88, 21, 60, 20, 86, 6, 19],⟨areaIndex (0,4,7),true,(145523/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 87, 6, 4, 21, 61, 47],⟨areaIndex (3,5,7),true,(29691/200000)⟩⟩, .regular ⟨.polynomial 15,[85, 83, 3],⟨areaIndex (0,4,5),true,(323997/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 66, 5],⟨areaIndex (2,3,8),false,(685147/1000000)⟩⟩, .regular ⟨.polynomial 27,[44, 67, 5],⟨areaIndex (2,4,8),false,(32529/50000)⟩⟩,
   .regular ⟨.polynomial 28,[72, 5, 20],⟨areaIndex (2,4,8),true,(162167/500000)⟩⟩, .regular ⟨.polynomial 17,[69, 6, 57],⟨areaIndex (2,5,7),true,(302359/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (0,2,5),true,(323997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[55, 11, 94, 19, 91, 2, 21],⟨areaIndex (4,7,8),true,(59631/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(59631/500000)⟩, ⟨areaIndex (0,2,5),true,(323997/1000000)⟩, ⟨areaIndex (2,5,7),true,(302359/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(162167/500000)⟩, ⟨areaIndex (2,4,8),false,(32529/50000)⟩, ⟨areaIndex (2,3,8),false,(685147/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(323997/1000000)⟩, ⟨areaIndex (3,5,7),true,(29691/200000)⟩, ⟨areaIndex (0,4,7),true,(145523/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(116359/1000000)⟩, ⟨areaIndex (4,5,8),true,(137997/1000000)⟩, ⟨areaIndex (3,5,8),true,(128853/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[53, 10, 90, 92, 95, 69, 7],⟨areaIndex (3,7,8),true,(49823/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[6, 0, 10, 13, 16, 71, 11],⟨areaIndex (4,5,7),true,(95447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[51, 0, 4, 78, 101, 3],⟨areaIndex (0,2,7),true,(55951/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[52, 1, 5, 79, 52],⟨areaIndex (2,5,7),false,(597683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[8, 4, 13, 80, 82, 71, 17],⟨areaIndex (3,7,9),true,(62051/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 65, 14, 77, 6, 96],⟨areaIndex (0,5,8),true,(46913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 66, 15, 78, 21, 4],⟨areaIndex (4,5,8),true,(14093/100000)⟩⟩, .regular ⟨.polynomial 20,[6, 67],⟨areaIndex (2,3,5),true,(87437/125000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 68],⟨areaIndex (2,4,5),true,(89889/125000)⟩⟩, .regular ⟨.polynomial 22,[101, 3, 2],⟨areaIndex (0,4,5),true,(81939/250000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 99, 70],⟨areaIndex (0,5,7),true,(139913/500000)⟩⟩, .regular ⟨.polynomial 23,[10, 6, 70],⟨areaIndex (3,8,9),true,(79187/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(79187/250000)⟩, ⟨areaIndex (0,5,7),true,(139913/500000)⟩, ⟨areaIndex (0,4,5),true,(81939/250000)⟩,
   ⟨areaIndex (2,4,5),true,(89889/125000)⟩, ⟨areaIndex (2,3,5),true,(87437/125000)⟩, ⟨areaIndex (4,5,8),true,(14093/100000)⟩,
   ⟨areaIndex (0,5,8),true,(46913/500000)⟩, ⟨areaIndex (3,7,9),true,(62051/500000)⟩, ⟨areaIndex (2,5,7),false,(597683/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(55951/250000)⟩, ⟨areaIndex (4,5,7),true,(95447/500000)⟩, ⟨areaIndex (3,7,8),true,(49823/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 3,[92, 14, 4, 88, 61],⟨areaIndex (2,3,7),true,(114407/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 73, 2, 85, 9],⟨areaIndex (0,5,8),true,(18791/200000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 74, 86, 21, 10],⟨areaIndex (3,5,8),true,(131941/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 75, 87, 13, 11],⟨areaIndex (4,5,8),true,(141597/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 108, 76, 115, 88, 24, 69],⟨areaIndex (2,7,8),true,(119951/1000000)⟩⟩, .regular ⟨.polynomial 24,[114, 19, 86, 18, 112, 8, 45],⟨areaIndex (0,4,7),true,(74559/500000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 113, 8, 5, 19, 87, 73],⟨areaIndex (3,5,7),true,(6103/40000)⟩⟩, .regular ⟨.polynomial 15,[111, 5, 3],⟨areaIndex (0,4,5),true,(41069/125000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 109, 80],⟨areaIndex (0,5,7),true,(55991/200000)⟩⟩, .regular ⟨.polynomial 32,[73, 105, 2],⟨areaIndex (1,5,7),false,(186149/250000)⟩⟩,
   .regular ⟨.polynomial 26,[50, 94, 7],⟨areaIndex (2,3,8),false,(682059/1000000)⟩⟩, .regular ⟨.polynomial 27,[72, 95, 7],⟨areaIndex (2,4,8),false,(32349/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(32349/50000)⟩, ⟨areaIndex (2,3,8),false,(682059/1000000)⟩, ⟨areaIndex (1,5,7),false,(186149/250000)⟩,
   ⟨areaIndex (0,5,7),true,(55991/200000)⟩, ⟨areaIndex (0,4,5),true,(41069/125000)⟩, ⟨areaIndex (3,5,7),true,(6103/40000)⟩,
   ⟨areaIndex (0,4,7),true,(74559/500000)⟩, ⟨areaIndex (2,7,8),true,(119951/1000000)⟩, ⟨areaIndex (4,5,8),true,(141597/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(131941/1000000)⟩, ⟨areaIndex (0,5,8),true,(18791/200000)⟩, ⟨areaIndex (2,3,7),true,(114407/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[100, 7, 24],⟨areaIndex (2,4,8),true,(332213/1000000)⟩⟩, .regular ⟨.polynomial 17,[97, 8, 85],⟨areaIndex (2,5,7),true,(305951/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6],⟨areaIndex (0,2,5),true,(41069/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[83, 14, 122, 24, 119, 2, 49],⟨areaIndex (4,7,8),true,(24029/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[81, 12, 14, 120, 123, 97, 9],⟨areaIndex (3,7,8),true,(5007/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 89, 110, 111, 115, 99, 98],⟨areaIndex (3,4,8),true,(99563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[7, 1, 13, 17, 21, 100, 14],⟨areaIndex (4,5,7),true,(193077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[80, 0, 5, 107, 130, 4],⟨areaIndex (0,2,7),true,(113269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[81, 1, 6, 108, 81],⟨areaIndex (2,5,7),false,(1191/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[9, 5, 16, 109, 111, 100, 21],⟨areaIndex (3,7,9),true,(62581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 94, 17, 106, 7, 13],⟨areaIndex (0,5,8),true,(95031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 95, 18, 107, 26, 4],⟨areaIndex (4,5,8),true,(142457/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(142457/1000000)⟩, ⟨areaIndex (0,5,8),true,(95031/1000000)⟩, ⟨areaIndex (3,7,9),true,(62581/500000)⟩,
   ⟨areaIndex (2,5,7),false,(1191/2000)⟩, ⟨areaIndex (0,2,7),true,(113269/500000)⟩, ⟨areaIndex (4,5,7),true,(193077/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(99563/1000000)⟩, ⟨areaIndex (3,7,8),true,(5007/50000)⟩, ⟨areaIndex (4,7,8),true,(24029/200000)⟩,
   ⟨areaIndex (0,2,5),true,(41069/125000)⟩, ⟨areaIndex (2,5,7),true,(305951/1000000)⟩, ⟨areaIndex (2,4,8),true,(332213/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[7, 96],⟨areaIndex (2,3,5),true,(69999/100000)⟩⟩, .regular ⟨.polynomial 21,[9, 97],⟨areaIndex (2,4,5),true,(143999/200000)⟩⟩,
   .regular ⟨.polynomial 22,[130, 3, 2],⟨areaIndex (0,4,5),true,(41311/125000)⟩⟩, .regular ⟨.polynomial 29,[4, 128, 99],⟨areaIndex (0,5,7),true,(281031/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 6, 99],⟨areaIndex (3,8,9),true,(159151/500000)⟩⟩, .regular ⟨.polynomial 3,[121, 15, 4, 117, 90],⟨areaIndex (2,3,7),true,(57471/500000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 102, 2, 114, 9],⟨areaIndex (0,5,8),true,(95199/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 103, 115, 24, 10],⟨areaIndex (3,5,8),true,(66573/500000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 104, 116, 13, 11],⟨areaIndex (4,5,8),true,(28519/200000)⟩⟩, .regular ⟨.polynomial 9,[19, 137, 105, 144, 117, 27, 98],⟨areaIndex (2,7,8),true,(30203/250000)⟩⟩,
   .regular ⟨.polynomial 24,[143, 20, 115, 19, 141, 8, 74],⟨areaIndex (0,4,7),true,(150177/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 142, 8, 5, 20, 116, 102],⟨areaIndex (3,5,7),true,(153703/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(153703/1000000)⟩, ⟨areaIndex (0,4,7),true,(150177/1000000)⟩, ⟨areaIndex (2,7,8),true,(30203/250000)⟩,
   ⟨areaIndex (4,5,8),true,(28519/200000)⟩, ⟨areaIndex (3,5,8),true,(66573/500000)⟩, ⟨areaIndex (0,5,8),true,(95199/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(57471/500000)⟩, ⟨areaIndex (3,8,9),true,(159151/500000)⟩, ⟨areaIndex (0,5,7),true,(281031/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(41311/125000)⟩, ⟨areaIndex (2,4,5),true,(143999/200000)⟩, ⟨areaIndex (2,3,5),true,(69999/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[140, 5, 3],⟨areaIndex (0,4,5),true,(165397/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 138, 109],⟨areaIndex (0,5,7),true,(281199/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[102, 134, 2],⟨areaIndex (1,5,7),false,(185867/250000)⟩⟩, .regular ⟨.polynomial 26,[79, 123, 7],⟨areaIndex (2,3,8),false,(340427/500000)⟩⟩,
   .regular ⟨.polynomial 27,[101, 124, 7],⟨areaIndex (2,4,8),false,(322991/500000)⟩⟩, .regular ⟨.polynomial 28,[129, 7, 25],⟨areaIndex (2,4,8),true,(333957/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[126, 8, 114],⟨areaIndex (2,5,7),true,(76703/250000)⟩⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (0,2,5),true,(165397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[112, 14, 151, 24, 148, 2, 26],⟨areaIndex (4,7,8),true,(24071/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[110, 12, 14, 149, 152, 126, 9],⟨areaIndex (3,7,8),true,(4011/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 118, 139, 140, 144, 128, 127],⟨areaIndex (3,4,8),true,(99573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[7, 1, 13, 17, 21, 129, 14],⟨areaIndex (4,5,7),true,(38743/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(38743/200000)⟩, ⟨areaIndex (3,4,8),true,(99573/1000000)⟩, ⟨areaIndex (3,7,8),true,(4011/40000)⟩,
   ⟨areaIndex (4,7,8),true,(24071/200000)⟩, ⟨areaIndex (0,2,5),true,(165397/500000)⟩, ⟨areaIndex (2,5,7),true,(76703/250000)⟩,
   ⟨areaIndex (2,4,8),true,(333957/1000000)⟩, ⟨areaIndex (2,4,8),false,(322991/500000)⟩, ⟨areaIndex (2,3,8),false,(340427/500000)⟩,
   ⟨areaIndex (1,5,7),false,(185867/250000)⟩, ⟨areaIndex (0,5,7),true,(281199/1000000)⟩, ⟨areaIndex (0,4,5),true,(165397/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[109, 0, 5, 136, 159, 4],⟨areaIndex (0,2,7),true,(113657/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[110, 1, 6, 137, 110],⟨areaIndex (2,5,7),false,(297431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[9, 5, 16, 138, 140, 129, 21],⟨areaIndex (3,7,9),true,(31359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 123, 17, 135, 7, 13],⟨areaIndex (0,5,8),true,(47839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 124, 18, 136, 26, 4],⟨areaIndex (4,5,8),true,(2232/15625)⟩⟩, .regular ⟨.polynomial 20,[7, 125],⟨areaIndex (2,3,5),true,(5601/8000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 126],⟨areaIndex (2,4,5),true,(144041/200000)⟩⟩, .regular ⟨.polynomial 22,[159, 3, 2],⟨areaIndex (0,4,5),true,(165763/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 157, 128],⟨areaIndex (0,5,7),true,(140839/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 6, 128],⟨areaIndex (3,8,9),true,(318711/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[150, 15, 4, 146, 119],⟨areaIndex (2,3,7),true,(1798/15625)⟩⟩, .regular ⟨.polynomial 30,[15, 131, 2, 143, 9],⟨areaIndex (0,5,8),true,(95753/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(95753/1000000)⟩, ⟨areaIndex (2,3,7),true,(1798/15625)⟩, ⟨areaIndex (3,8,9),true,(318711/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(140839/500000)⟩, ⟨areaIndex (0,4,5),true,(165763/500000)⟩, ⟨areaIndex (2,4,5),true,(144041/200000)⟩,
   ⟨areaIndex (2,3,5),true,(5601/8000)⟩, ⟨areaIndex (4,5,8),true,(2232/15625)⟩, ⟨areaIndex (0,5,8),true,(47839/500000)⟩,
   ⟨areaIndex (3,7,9),true,(31359/250000)⟩, ⟨areaIndex (2,5,7),false,(297431/500000)⟩, ⟨areaIndex (0,2,7),true,(113657/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 6,[6, 132, 144, 24, 10],⟨areaIndex (3,5,8),true,(66743/500000)⟩⟩, .regular ⟨.polynomial 7,[6, 133, 145, 13, 11],⟨areaIndex (4,5,8),true,(142881/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[19, 166, 134, 173, 146, 27, 127],⟨areaIndex (2,7,8),true,(60521/500000)⟩⟩, .regular ⟨.polynomial 24,[172, 20, 144, 19, 170, 8, 103],⟨areaIndex (0,4,7),true,(37637/250000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 148, 19, 20, 168, 21, 125],⟨areaIndex (0,7,8),true,(2919/31250)⟩⟩, .regular ⟨.polynomial 25,[10, 172, 9, 6, 21, 146, 132],⟨areaIndex (3,5,7),true,(77073/500000)⟩⟩,
   .regular ⟨.polynomial 15,[170, 6, 4],⟨areaIndex (0,4,5),true,(165817/500000)⟩⟩, .regular ⟨.polynomial 31,[7, 2, 139],⟨areaIndex (0,5,7),true,(282161/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[132, 164, 2],⟨areaIndex (1,5,7),false,(29721/40000)⟩⟩, .regular ⟨.polynomial 26,[109, 153, 8],⟨areaIndex (2,3,8),false,(340257/500000)⟩⟩,
   .regular ⟨.polynomial 27,[131, 154, 8],⟨areaIndex (2,4,8),false,(10089/15625)⟩⟩, .regular ⟨.polynomial 28,[159, 8, 26],⟨areaIndex (2,4,8),true,(334397/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(334397/1000000)⟩, ⟨areaIndex (2,4,8),false,(10089/15625)⟩, ⟨areaIndex (2,3,8),false,(340257/500000)⟩,
   ⟨areaIndex (1,5,7),false,(29721/40000)⟩, ⟨areaIndex (0,5,7),true,(282161/1000000)⟩, ⟨areaIndex (0,4,5),true,(165817/500000)⟩,
   ⟨areaIndex (3,5,7),true,(77073/500000)⟩, ⟨areaIndex (0,7,8),true,(2919/31250)⟩, ⟨areaIndex (0,4,7),true,(37637/250000)⟩,
   ⟨areaIndex (2,7,8),true,(60521/500000)⟩, ⟨areaIndex (4,5,8),true,(142881/1000000)⟩, ⟨areaIndex (3,5,8),true,(66743/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 17,[156, 9, 144],⟨areaIndex (2,5,7),true,(153521/500000)⟩⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (0,2,5),true,(165817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[142, 15, 181, 25, 178, 2, 27],⟨areaIndex (4,7,8),true,(12041/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[140, 13, 15, 179, 182, 156, 9],⟨areaIndex (3,7,8),true,(12541/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 148, 169, 170, 174, 158, 157],⟨areaIndex (3,4,8),true,(99577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[7, 1, 14, 18, 22, 159, 15],⟨areaIndex (4,5,7),true,(193903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[139, 0, 5, 166, 189, 4],⟨areaIndex (0,2,7),true,(227547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[140, 1, 6, 167, 140],⟨areaIndex (2,5,7),false,(297337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[9, 5, 17, 168, 170, 159, 22],⟨areaIndex (3,7,9),true,(125509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 153, 18, 165, 7, 13],⟨areaIndex (0,5,8),true,(9599/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 154, 19, 166, 27, 4],⟨areaIndex (4,5,8),true,(28591/200000)⟩⟩, .regular ⟨.polynomial 20,[7, 155],⟨areaIndex (2,3,5),true,(350089/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(350089/500000)⟩, ⟨areaIndex (4,5,8),true,(28591/200000)⟩, ⟨areaIndex (0,5,8),true,(9599/100000)⟩,
   ⟨areaIndex (3,7,9),true,(125509/1000000)⟩, ⟨areaIndex (2,5,7),false,(297337/500000)⟩, ⟨areaIndex (0,2,7),true,(227547/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(193903/1000000)⟩, ⟨areaIndex (3,4,8),true,(99577/1000000)⟩, ⟨areaIndex (3,7,8),true,(12541/125000)⟩,
   ⟨areaIndex (4,7,8),true,(12041/100000)⟩, ⟨areaIndex (0,2,5),true,(165817/500000)⟩, ⟨areaIndex (2,5,7),true,(153521/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[9, 156],⟨areaIndex (2,4,5),true,(36013/50000)⟩⟩, .regular ⟨.polynomial 22,[189, 3, 2],⟨areaIndex (0,4,5),true,(66389/200000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 21, 158],⟨areaIndex (0,5,7),true,(141199/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 6, 158],⟨areaIndex (3,8,9),true,(318837/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[180, 15, 4, 176, 149],⟨areaIndex (2,3,7),true,(28777/250000)⟩⟩, .regular ⟨.polynomial 30,[15, 161, 2, 173, 9],⟨areaIndex (0,5,8),true,(96027/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 162, 174, 24, 10],⟨areaIndex (3,5,8),true,(66803/500000)⟩⟩, .regular ⟨.polynomial 7,[6, 163, 175, 13, 11],⟨areaIndex (4,5,8),true,(35741/250000)⟩⟩,
   .regular ⟨.polynomial 9,[19, 196, 164, 203, 176, 28, 157],⟨areaIndex (2,7,8),true,(60557/500000)⟩⟩, .regular ⟨.polynomial 24,[202, 20, 174, 19, 200, 8, 133],⟨areaIndex (0,4,7),true,(9417/62500)⟩⟩,
   .regular ⟨.polynomial 33,[0, 178, 19, 20, 198, 21, 155],⟨areaIndex (0,7,8),true,(93581/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 202, 9, 6, 21, 176, 162],⟨areaIndex (3,5,7),true,(154309/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(154309/1000000)⟩, ⟨areaIndex (0,7,8),true,(93581/1000000)⟩, ⟨areaIndex (0,4,7),true,(9417/62500)⟩,
   ⟨areaIndex (2,7,8),true,(60557/500000)⟩, ⟨areaIndex (4,5,8),true,(35741/250000)⟩, ⟨areaIndex (3,5,8),true,(66803/500000)⟩,
   ⟨areaIndex (0,5,8),true,(96027/1000000)⟩, ⟨areaIndex (2,3,7),true,(28777/250000)⟩, ⟨areaIndex (3,8,9),true,(318837/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(141199/500000)⟩, ⟨areaIndex (0,4,5),true,(66389/200000)⟩, ⟨areaIndex (2,4,5),true,(36013/50000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 15,[200, 6, 4],⟨areaIndex (0,4,5),true,(331991/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 2, 169],⟨areaIndex (0,5,7),true,(17663/62500)⟩⟩,
   .regular ⟨.polynomial 32,[162, 194, 2],⟨areaIndex (1,5,7),false,(371431/500000)⟩⟩, .regular ⟨.polynomial 26,[139, 183, 8],⟨areaIndex (2,3,8),false,(340197/500000)⟩⟩,
   .regular ⟨.polynomial 27,[161, 184, 8],⟨areaIndex (2,4,8),false,(645613/1000000)⟩⟩, .regular ⟨.polynomial 28,[189, 8, 26],⟨areaIndex (2,4,8),true,(83631/250000)⟩⟩,
   .regular ⟨.polynomial 17,[186, 9, 174],⟨areaIndex (2,5,7),true,(153557/500000)⟩⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (0,2,5),true,(331991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[172, 15, 211, 25, 208, 2, 27],⟨areaIndex (4,7,8),true,(120427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[170, 13, 15, 209, 212, 186, 9],⟨areaIndex (3,7,8),true,(25087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 178, 199, 200, 204, 188, 187],⟨areaIndex (3,4,8),true,(99579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[7, 1, 14, 18, 22, 189, 15],⟨areaIndex (4,5,7),true,(48491/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(48491/250000)⟩, ⟨areaIndex (3,4,8),true,(99579/1000000)⟩, ⟨areaIndex (3,7,8),true,(25087/250000)⟩,
   ⟨areaIndex (4,7,8),true,(120427/1000000)⟩, ⟨areaIndex (0,2,5),true,(331991/1000000)⟩, ⟨areaIndex (2,5,7),true,(153557/500000)⟩,
   ⟨areaIndex (2,4,8),true,(83631/250000)⟩, ⟨areaIndex (2,4,8),false,(645613/1000000)⟩, ⟨areaIndex (2,3,8),false,(340197/500000)⟩,
   ⟨areaIndex (1,5,7),false,(371431/500000)⟩, ⟨areaIndex (0,5,7),true,(17663/62500)⟩, ⟨areaIndex (0,4,5),true,(331991/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[169, 0, 5, 196, 219, 4],⟨areaIndex (0,2,7),true,(22763/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[170, 1, 6, 197, 170],⟨areaIndex (2,5,7),false,(594613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[9, 5, 17, 198, 200, 189, 22],⟨areaIndex (3,7,9),true,(125531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 183, 18, 195, 7, 13],⟨areaIndex (0,5,8),true,(769/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 184, 19, 196, 27, 4],⟨areaIndex (4,5,8),true,(35747/250000)⟩⟩, .regular ⟨.polynomial 20,[7, 185],⟨areaIndex (2,3,5),true,(350099/500000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 186],⟨areaIndex (2,4,5),true,(720277/1000000)⟩⟩, .regular ⟨.polynomial 22,[219, 3, 2],⟨areaIndex (0,4,5),true,(332113/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 21, 188],⟨areaIndex (0,5,7),true,(141353/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 6, 188],⟨areaIndex (3,8,9),true,(318879/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[210, 15, 4, 206, 179],⟨areaIndex (2,3,7),true,(1439/12500)⟩⟩, .regular ⟨.polynomial 30,[15, 191, 2, 203, 9],⟨areaIndex (0,5,8),true,(96141/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(96141/1000000)⟩, ⟨areaIndex (2,3,7),true,(1439/12500)⟩, ⟨areaIndex (3,8,9),true,(318879/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(141353/500000)⟩, ⟨areaIndex (0,4,5),true,(332113/1000000)⟩, ⟨areaIndex (2,4,5),true,(720277/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(350099/500000)⟩, ⟨areaIndex (4,5,8),true,(35747/250000)⟩, ⟨areaIndex (0,5,8),true,(769/8000)⟩,
   ⟨areaIndex (3,7,9),true,(125531/1000000)⟩, ⟨areaIndex (2,5,7),false,(594613/1000000)⟩, ⟨areaIndex (0,2,7),true,(22763/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 6,[6, 192, 204, 24, 10],⟨areaIndex (3,5,8),true,(8353/62500)⟩⟩, .regular ⟨.polynomial 7,[6, 193, 205, 13, 11],⟨areaIndex (4,5,8),true,(142991/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[19, 226, 194, 233, 206, 28, 187],⟨areaIndex (2,7,8),true,(60569/500000)⟩⟩, .regular ⟨.polynomial 24,[232, 20, 204, 19, 230, 8, 163],⟨areaIndex (0,4,7),true,(471/3125)⟩⟩,
   .regular ⟨.polynomial 33,[0, 208, 19, 20, 228, 21, 185],⟨areaIndex (0,7,8),true,(93649/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 232, 9, 6, 21, 206, 192],⟨areaIndex (3,5,7),true,(247/1600)⟩⟩,
   .regular ⟨.polynomial 15,[230, 6, 4],⟨areaIndex (0,4,5),true,(83033/250000)⟩⟩, .regular ⟨.polynomial 31,[7, 2, 199],⟨areaIndex (0,5,7),true,(28279/100000)⟩⟩,
   .regular ⟨.polynomial 26,[168, 212, 7],⟨areaIndex (2,3,8),false,(21261/31250)⟩⟩, .regular ⟨.polynomial 27,[190, 213, 7],⟨areaIndex (2,4,8),false,(322793/500000)⟩⟩,
   .regular ⟨.polynomial 28,[218, 7, 25],⟨areaIndex (2,4,8),true,(66913/200000)⟩⟩, .regular ⟨.polynomial 17,[215, 8, 203],⟨areaIndex (2,5,7),true,(153569/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(153569/500000)⟩, ⟨areaIndex (2,4,8),true,(66913/200000)⟩, ⟨areaIndex (2,4,8),false,(322793/500000)⟩,
   ⟨areaIndex (2,3,8),false,(21261/31250)⟩, ⟨areaIndex (0,5,7),true,(28279/100000)⟩, ⟨areaIndex (0,4,5),true,(83033/250000)⟩,
   ⟨areaIndex (3,5,7),true,(247/1600)⟩, ⟨areaIndex (0,7,8),true,(93649/1000000)⟩, ⟨areaIndex (0,4,7),true,(471/3125)⟩,
   ⟨areaIndex (2,7,8),true,(60569/500000)⟩, ⟨areaIndex (4,5,8),true,(142991/1000000)⟩, ⟨areaIndex (3,5,8),true,(8353/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 18,[5],⟨areaIndex (0,2,5),true,(83033/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[201, 14, 240, 24, 237, 2, 26],⟨areaIndex (4,7,8),true,(7527/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[199, 12, 14, 238, 241, 215, 8],⟨areaIndex (3,7,8),true,(25089/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[6, 0, 12, 16, 20, 217, 13],⟨areaIndex (4,5,7),true,(38797/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[197, 0, 4, 224, 247, 3],⟨areaIndex (0,2,7),true,(11383/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[198, 1, 5, 225, 198],⟨areaIndex (2,5,7),false,(18581/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[8, 4, 15, 226, 228, 217, 20],⟨areaIndex (3,7,9),true,(125539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 211, 16, 223, 6, 11],⟨areaIndex (0,5,8),true,(96179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[2, 212, 17, 224, 25, 4],⟨areaIndex (4,5,8),true,(142999/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 213],⟨areaIndex (2,3,5),true,(350103/500000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 214],⟨areaIndex (2,4,5),true,(360141/500000)⟩⟩, .regular ⟨.polynomial 22,[247, 3, 2],⟨areaIndex (0,4,5),true,(166089/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(166089/500000)⟩, ⟨areaIndex (2,4,5),true,(360141/500000)⟩, ⟨areaIndex (2,3,5),true,(350103/500000)⟩,
   ⟨areaIndex (4,5,8),true,(142999/1000000)⟩, ⟨areaIndex (0,5,8),true,(96179/1000000)⟩, ⟨areaIndex (3,7,9),true,(125539/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(18581/31250)⟩, ⟨areaIndex (0,2,7),true,(11383/50000)⟩, ⟨areaIndex (4,5,7),true,(38797/200000)⟩,
   ⟨areaIndex (3,7,8),true,(25089/250000)⟩, ⟨areaIndex (4,7,8),true,(7527/62500)⟩, ⟨areaIndex (0,2,5),true,(83033/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[4, 19, 216],⟨areaIndex (0,5,7),true,(70707/250000)⟩⟩, .regular ⟨.polynomial 23,[10, 6, 216],⟨areaIndex (3,8,9),true,(63779/200000)⟩⟩,
   .regular ⟨.polynomial 3,[238, 14, 4, 234, 207],⟨areaIndex (2,3,7),true,(28781/250000)⟩⟩, .regular ⟨.polynomial 30,[14, 219, 2, 231, 9],⟨areaIndex (0,5,8),true,(19237/200000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 220, 232, 22, 10],⟨areaIndex (3,5,8),true,(4177/31250)⟩⟩, .regular ⟨.polynomial 7,[6, 221, 233, 13, 11],⟨areaIndex (4,5,8),true,(143/1000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 254, 222, 261, 234, 26, 215],⟨areaIndex (2,7,8),true,(121147/1000000)⟩⟩, .regular ⟨.polynomial 24,[260, 19, 232, 18, 258, 8, 191],⟨areaIndex (0,4,7),true,(150739/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 236, 18, 19, 256, 20, 213],⟨areaIndex (0,7,8),true,(3747/40000)⟩⟩, .regular ⟨.polynomial 25,[10, 260, 9, 6, 20, 234, 220],⟨areaIndex (3,5,7),true,(193/1250)⟩⟩,
   .regular ⟨.polynomial 15,[258, 6, 4],⟨areaIndex (0,4,5),true,(66437/200000)⟩⟩, .regular ⟨.polynomial 31,[7, 2, 227],⟨areaIndex (0,5,7),true,(14143/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(14143/50000)⟩, ⟨areaIndex (0,4,5),true,(66437/200000)⟩, ⟨areaIndex (3,5,7),true,(193/1250)⟩,
   ⟨areaIndex (0,7,8),true,(3747/40000)⟩, ⟨areaIndex (0,4,7),true,(150739/1000000)⟩, ⟨areaIndex (2,7,8),true,(121147/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(143/1000)⟩, ⟨areaIndex (3,5,8),true,(4177/31250)⟩, ⟨areaIndex (0,5,8),true,(19237/200000)⟩,
   ⟨areaIndex (2,3,7),true,(28781/250000)⟩, ⟨areaIndex (3,8,9),true,(63779/200000)⟩, ⟨areaIndex (0,5,7),true,(70707/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[196, 240, 7],⟨areaIndex (2,3,8),false,(42521/62500)⟩⟩, .regular ⟨.polynomial 27,[218, 241, 7],⟨areaIndex (2,4,8),false,(645577/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[246, 7, 24],⟨areaIndex (2,4,8),true,(334579/1000000)⟩⟩, .regular ⟨.polynomial 17,[243, 8, 231],⟨areaIndex (2,5,7),true,(307147/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5],⟨areaIndex (0,2,5),true,(66437/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[229, 14, 268, 24, 265, 2, 54],⟨areaIndex (4,7,8),true,(60217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[227, 12, 14, 266, 269, 243, 8],⟨areaIndex (3,7,8),true,(100359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[6, 0, 12, 16, 20, 245, 13],⟨areaIndex (4,5,7),true,(193993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[225, 0, 4, 252, 275, 3],⟨areaIndex (0,2,7),true,(227671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[226, 1, 5, 253, 226],⟨areaIndex (2,5,7),false,(74323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[8, 4, 15, 254, 256, 245, 20],⟨areaIndex (3,7,9),true,(125541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 239, 16, 251, 6, 11],⟨areaIndex (0,5,8),true,(481/5000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(481/5000)⟩, ⟨areaIndex (3,7,9),true,(125541/1000000)⟩, ⟨areaIndex (2,5,7),false,(74323/125000)⟩,
   ⟨areaIndex (0,2,7),true,(227671/1000000)⟩, ⟨areaIndex (4,5,7),true,(193993/1000000)⟩, ⟨areaIndex (3,7,8),true,(100359/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(60217/500000)⟩, ⟨areaIndex (0,2,5),true,(66437/200000)⟩, ⟨areaIndex (2,5,7),true,(307147/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(334579/1000000)⟩, ⟨areaIndex (2,4,8),false,(645577/1000000)⟩, ⟨areaIndex (2,3,8),false,(42521/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 240, 17, 252, 26, 14],⟨areaIndex (3,5,8),true,(13367/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 241, 18, 253, 26, 5],⟨areaIndex (4,5,8),true,(143003/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 242],⟨areaIndex (2,3,5),true,(700209/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 243],⟨areaIndex (2,4,5),true,(180071/250000)⟩⟩,
   .regular ⟨.polynomial 22,[276, 4, 2],⟨areaIndex (0,4,5),true,(332203/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 20, 245],⟨areaIndex (0,5,7),true,(2263/8000)⟩⟩,
   .regular ⟨.polynomial 34,[214, 258, 5],⟨areaIndex (2,3,8),false,(68033/100000)⟩⟩, .regular ⟨.polynomial 0,[236, 259, 5],⟨areaIndex (2,4,8),false,(322787/500000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 9, 247],⟨areaIndex (3,8,9),true,(3189/10000)⟩⟩, .regular ⟨.polynomial 35,[16, 263, 287, 5, 244],⟨areaIndex (2,5,9),true,(111027/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[270, 18, 7, 266, 239],⟨areaIndex (2,3,7),true,(57563/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 251, 5, 263, 13],⟨areaIndex (0,5,8),true,(48101/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(48101/500000)⟩, ⟨areaIndex (2,3,7),true,(57563/500000)⟩, ⟨areaIndex (2,5,9),true,(111027/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(3189/10000)⟩, ⟨areaIndex (2,4,8),false,(322787/500000)⟩, ⟨areaIndex (2,3,8),false,(68033/100000)⟩,
   ⟨areaIndex (0,5,7),true,(2263/8000)⟩, ⟨areaIndex (0,4,5),true,(332203/1000000)⟩, ⟨areaIndex (2,4,5),true,(180071/250000)⟩,
   ⟨areaIndex (2,3,5),true,(700209/1000000)⟩, ⟨areaIndex (4,5,8),true,(143003/1000000)⟩, ⟨areaIndex (3,5,8),true,(13367/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 9,[20, 284, 252, 291, 264, 28, 245],⟨areaIndex (2,7,8),true,(2423/20000)⟩⟩, .regular ⟨.polynomial 24,[290, 21, 262, 20, 288, 9, 221],⟨areaIndex (0,4,7),true,(75373/500000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 266, 20, 21, 286, 22, 243],⟨areaIndex (0,7,8),true,(23421/250000)⟩⟩, .regular ⟨.polynomial 25,[11, 290, 10, 4, 22, 264, 250],⟨areaIndex (3,5,7),true,(15441/100000)⟩⟩,
   .regular ⟨.polynomial 15,[288, 4, 14],⟨areaIndex (0,4,5),true,(66441/200000)⟩⟩, .regular ⟨.polynomial 31,[5, 2, 257],⟨areaIndex (0,5,7),true,(141443/500000)⟩⟩,
   .regular ⟨.polynomial 28,[274, 5, 24],⟨areaIndex (2,4,8),true,(41823/125000)⟩⟩, .regular ⟨.polynomial 17,[271, 6, 259],⟨areaIndex (2,5,7),true,(6143/20000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (0,2,5),true,(66441/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[257, 10, 296, 24, 293, 2, 82],⟨areaIndex (4,7,8),true,(24087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[255, 20, 10, 294, 297, 271, 6],⟨areaIndex (3,7,8),true,(2509/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[255, 7, 286, 287, 290, 281, 13],⟨areaIndex (2,7,9),true,(94693/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(94693/1000000)⟩, ⟨areaIndex (3,7,8),true,(2509/25000)⟩, ⟨areaIndex (4,7,8),true,(24087/200000)⟩,
   ⟨areaIndex (0,2,5),true,(66441/200000)⟩, ⟨areaIndex (2,5,7),true,(6143/20000)⟩, ⟨areaIndex (2,4,8),true,(41823/125000)⟩,
   ⟨areaIndex (0,5,7),true,(141443/500000)⟩, ⟨areaIndex (0,4,5),true,(66441/200000)⟩, ⟨areaIndex (3,5,7),true,(15441/100000)⟩,
   ⟨areaIndex (0,7,8),true,(23421/250000)⟩, ⟨areaIndex (0,4,7),true,(75373/500000)⟩, ⟨areaIndex (2,7,8),true,(2423/20000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[17, 1, 11, 13, 20, 274, 22],⟨areaIndex (4,5,7),true,(48499/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[254, 0, 5, 281, 254],⟨areaIndex (2,5,7),false,(594581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[18, 4, 13, 282, 284, 273, 17],⟨areaIndex (3,7,9),true,(62771/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 267, 14, 279, 6, 9],⟨areaIndex (0,5,8),true,(6013/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 268, 15, 280, 25, 12],⟨areaIndex (3,5,8),true,(133673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 269, 16, 281, 25, 4],⟨areaIndex (4,5,8),true,(35751/250000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 270],⟨areaIndex (2,3,5),true,(70021/100000)⟩⟩, .regular ⟨.polynomial 21,[9, 271],⟨areaIndex (2,4,5),true,(144057/200000)⟩⟩,
   .regular ⟨.polynomial 34,[240, 284, 3],⟨areaIndex (2,3,8),false,(680327/1000000)⟩⟩, .regular ⟨.polynomial 0,[262, 285, 3],⟨areaIndex (2,4,8),false,(645573/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[290, 21, 12],⟨areaIndex (2,4,8),true,(66917/200000)⟩⟩, .regular ⟨.polynomial 23,[12, 8, 274],⟨areaIndex (3,8,9),true,(159451/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(159451/500000)⟩, ⟨areaIndex (2,4,8),true,(66917/200000)⟩, ⟨areaIndex (2,4,8),false,(645573/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(680327/1000000)⟩, ⟨areaIndex (2,4,5),true,(144057/200000)⟩, ⟨areaIndex (2,3,5),true,(70021/100000)⟩,
   ⟨areaIndex (4,5,8),true,(35751/250000)⟩, ⟨areaIndex (3,5,8),true,(133673/1000000)⟩, ⟨areaIndex (0,5,8),true,(6013/62500)⟩,
   ⟨areaIndex (3,7,9),true,(62771/500000)⟩, ⟨areaIndex (2,5,7),false,(594581/1000000)⟩, ⟨areaIndex (4,5,7),true,(48499/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 37,[315, 288, 15, 1, 265],⟨areaIndex (0,2,8),true,(184407/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 277, 289, 12, 11],⟨areaIndex (4,5,8),true,(28601/200000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 310, 278, 317, 290, 24, 271],⟨areaIndex (2,7,8),true,(121151/1000000)⟩⟩, .regular ⟨.polynomial 24,[316, 19, 288, 18, 314, 7, 247],⟨areaIndex (0,4,7),true,(37687/250000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 292, 18, 19, 312, 20, 269],⟨areaIndex (0,7,8),true,(11711/125000)⟩⟩, .regular ⟨.polynomial 13,[320, 280, 313, 17, 4, 283, 7],⟨areaIndex (0,7,9),true,(59927/500000)⟩⟩,
   .regular ⟨.polynomial 15,[314, 14, 4],⟨areaIndex (0,4,5),true,(332213/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 2, 283],⟨areaIndex (0,5,7),true,(17681/62500)⟩⟩,
   .regular ⟨.polynomial 28,[300, 5, 22],⟨areaIndex (2,4,8),true,(167293/500000)⟩⟩, .regular ⟨.polynomial 17,[297, 6, 285],⟨areaIndex (2,5,7),true,(307151/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (0,2,5),true,(332213/1000000)⟩⟩, .regular ⟨.polynomial 19,[16],⟨areaIndex (3,4,5),false,(29979/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(29979/100000)⟩, ⟨areaIndex (0,2,5),true,(332213/1000000)⟩, ⟨areaIndex (2,5,7),true,(307151/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(167293/500000)⟩, ⟨areaIndex (0,5,7),true,(17681/62500)⟩, ⟨areaIndex (0,4,5),true,(332213/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(59927/500000)⟩, ⟨areaIndex (0,7,8),true,(11711/125000)⟩, ⟨areaIndex (0,4,7),true,(37687/250000)⟩,
   ⟨areaIndex (2,7,8),true,(121151/1000000)⟩, ⟨areaIndex (4,5,8),true,(28601/200000)⟩, ⟨areaIndex (0,2,8),true,(184407/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[15, 25, 9, 37, 16, 298, 10],⟨areaIndex (4,5,7),true,(193997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[278, 0, 3, 305, 278],⟨areaIndex (2,5,7),false,(29729/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[0, 290, 11, 302, 3, 6],⟨areaIndex (0,5,8),true,(96211/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(96211/1000000)⟩, ⟨areaIndex (2,5,7),false,(29729/50000)⟩, ⟨areaIndex (4,5,7),true,(193997/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(332213/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(17681/62500)⟩, ⟨areaIndex (0,5,8),true,(96211/1000000)⟩, ⟨areaIndex (0,7,9),true,(59927/500000)⟩,
   ⟨areaIndex (2,3,5),true,(70021/100000)⟩, ⟨areaIndex (2,4,5),true,(144057/200000)⟩, ⟨areaIndex (2,4,8),true,(167293/500000)⟩,
   ⟨areaIndex (3,4,5),false,(29979/100000)⟩, ⟨areaIndex (3,8,9),true,(159451/500000)⟩, ⟨areaIndex (4,5,8),true,(28601/200000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppppStage1
