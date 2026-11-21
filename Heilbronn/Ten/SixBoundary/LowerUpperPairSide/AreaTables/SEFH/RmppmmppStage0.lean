module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmppmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341553/500000)), ((21139/200000),(201211/500000)), ((475741/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(880419/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((460289/1000000),(881851/1000000)), ((195639/1000000),(683183/1000000)), ((21133/200000),(634979/1000000)), ((2649/8000),(907/1000)), ((71/100),(1)), ((119863/1000000),(461543/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(410998478481/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,9),false,(119505328707/200000000000)⟩,
   ⟨areaIndex (2,4,5),false,(440437590681/500000000000)⟩, ⟨areaIndex (2,3,9),false,(412663656483/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(955756087/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(133648143/200000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(774889337403/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(193301467817/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(58661634611/250000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(36730133803/100000000000)⟩, ⟨areaIndex (0,2,3),true,(175583661359/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (410998478481/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (119505328707/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440437590681/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (412663656483/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955756087/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (133648143/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868977828237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (774889337403/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (193301467817/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (58661634611/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (36730133803/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (175583661359/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 8 1 2 3 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 8 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 2 3 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 1 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 8 9 2 3 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (3,7,8,9)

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

def terms21 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (4,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (4,8,9) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 5 0 3 4 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 9 1 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,3,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,3,5,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (3,5,8,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (0,3,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,3,5) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 3 5 7 8 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,2,3) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 0 8 2 4 5 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 9 0 2 4 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (4,5,7,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 22, 15],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 26, 15],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 45, 57, 47, 14],⟨areaIndex (1,2,5),true,(106453/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 37, 40, 38, 9],⟨areaIndex (2,5,7),true,(140701/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 28, 40, 30, 9],⟨areaIndex (3,7,9),true,(94677/1000000)⟩⟩, .regular ⟨.polynomial 5,[57, 24, 53, 38, 15],⟨areaIndex (2,4,5),true,(23629/62500)⟩⟩,
   .regular ⟨.polynomial 6,[3, 32, 49, 2, 11],⟨areaIndex (1,5,7),true,(15037/125000)⟩⟩, .regular ⟨.polynomial 7,[50, 23, 0, 32, 6],⟨areaIndex (1,5,8),true,(107547/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 23, 32, 24, 7],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩, .regular ⟨.polynomial 9,[53, 28, 49, 42, 16],⟨areaIndex (2,5,9),true,(14961/100000)⟩⟩,
   .regular ⟨.polynomial 10,[34, 23, 5, 1, 8],⟨areaIndex (5,7,9),true,(376/3125)⟩⟩, .regular ⟨.polynomial 11,[56, 57, 49, 65, 8, 60, 20],⟨areaIndex (0,2,8),true,(20277/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(20277/200000)⟩, ⟨areaIndex (5,7,9),true,(376/3125)⟩, ⟨areaIndex (2,5,9),true,(14961/100000)⟩,
   ⟨areaIndex (5,8,9),true,(58263/500000)⟩, ⟨areaIndex (1,5,8),true,(107547/1000000)⟩, ⟨areaIndex (1,5,7),true,(15037/125000)⟩,
   ⟨areaIndex (2,4,5),true,(23629/62500)⟩, ⟨areaIndex (3,7,9),true,(94677/1000000)⟩, ⟨areaIndex (2,5,7),true,(140701/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(106453/1000000)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 58, 42, 0, 50, 59, 15],⟨areaIndex (0,3,8),true,(11343/100000)⟩⟩, .regular ⟨.polynomial 13,[51, 26, 3, 36, 49, 29, 14],⟨areaIndex (2,7,8),true,(53497/500000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 3, 57, 46, 11, 9, 19],⟨areaIndex (1,7,9),true,(104641/1000000)⟩⟩, .regular ⟨.polynomial 15,[53, 28, 41, 46, 52, 6, 13],⟨areaIndex (2,5,7),true,(161319/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 62, 41],⟨areaIndex (0,3,5),true,(29943/100000)⟩⟩, .regular ⟨.polynomial 17,[58, 9, 37],⟨areaIndex (1,4,5),true,(293547/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 13, 7],⟨areaIndex (3,5,7),false,(59911/100000)⟩⟩, .regular ⟨.polynomial 19,[42, 14, 32],⟨areaIndex (3,8,9),true,(280677/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[65],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[69],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 22,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[61],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(280677/1000000)⟩, ⟨areaIndex (3,5,7),false,(59911/100000)⟩,
   ⟨areaIndex (1,4,5),true,(293547/1000000)⟩, ⟨areaIndex (0,3,5),true,(29943/100000)⟩, ⟨areaIndex (2,5,7),true,(161319/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(104641/1000000)⟩, ⟨areaIndex (2,7,8),true,(53497/500000)⟩, ⟨areaIndex (0,3,8),true,(11343/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[63],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[19],⟨areaIndex (2,3,4),false,(38871/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[37, 46, 72, 73, 76, 55, 52],⟨areaIndex (3,7,8),true,(115323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[35, 22, 12, 69, 68, 55, 44],⟨areaIndex (4,7,8),true,(117573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 57, 62, 65, 6, 11, 76],⟨areaIndex (0,5,7),true,(141027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 58, 63, 66, 8, 72, 11],⟨areaIndex (1,5,7),true,(330081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 59, 64, 67, 5, 6],⟨areaIndex (4,5,7),false,(551131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[8, 57, 15, 68, 8],⟨areaIndex (2,5,7),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[9, 58, 16, 69, 71, 62],⟨areaIndex (3,4,7),true,(47679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[10, 59, 17, 70, 69, 57],⟨areaIndex (3,7,9),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[15, 50, 7, 59, 77, 4],⟨areaIndex (1,5,8),true,(145317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[16, 51, 8, 60, 73, 19],⟨areaIndex (2,5,8),true,(132771/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(132771/1000000)⟩, ⟨areaIndex (1,5,8),true,(145317/1000000)⟩, ⟨areaIndex (3,7,9),true,(99767/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(47679/500000)⟩, ⟨areaIndex (2,5,7),false,(107/200)⟩, ⟨areaIndex (4,5,7),false,(551131/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(330081/1000000)⟩, ⟨areaIndex (0,5,7),true,(141027/500000)⟩, ⟨areaIndex (4,7,8),true,(117573/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(115323/1000000)⟩, ⟨areaIndex (2,3,4),false,(38871/62500)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[17, 52, 9, 61, 60, 25],⟨areaIndex (5,8,9),true,(126407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[38, 26, 3, 63, 82, 16, 81],⟨areaIndex (1,2,7),true,(143283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[39, 1, 18, 63, 39],⟨areaIndex (3,8,9),false,(5947/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[40, 2, 19, 64, 69, 58],⟨areaIndex (4,5,8),true,(93719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[41, 3, 20, 65, 67, 40],⟨areaIndex (4,8,9),false,(73253/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 54, 7, 14, 79, 5, 31],⟨areaIndex (2,5,7),true,(111901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[3, 55, 8, 15, 66, 5],⟨areaIndex (5,7,9),true,(64867/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[12, 59, 15, 3, 91, 14],⟨areaIndex (0,5,8),true,(47521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[13, 60, 16, 4, 63, 1],⟨areaIndex (5,8,9),true,(139169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,5, true⟩,[45, 2, 63, 66, 75, 46],⟨areaIndex (3,5,7),false,(578833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[5, 59, 64, 18, 65, 1],⟨areaIndex (5,7,9),true,(132221/1000000)⟩⟩, .regular ⟨.polynomial 24,[33, 63],⟨areaIndex (2,3,5),true,(176711/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(176711/250000)⟩, ⟨areaIndex (5,7,9),true,(132221/1000000)⟩, ⟨areaIndex (3,5,7),false,(578833/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(139169/1000000)⟩, ⟨areaIndex (0,5,8),true,(47521/500000)⟩, ⟨areaIndex (5,7,9),true,(64867/500000)⟩,
   ⟨areaIndex (2,5,7),true,(111901/500000)⟩, ⟨areaIndex (4,8,9),false,(73253/125000)⟩, ⟨areaIndex (4,5,8),true,(93719/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(5947/10000)⟩, ⟨areaIndex (1,2,7),true,(143283/1000000)⟩, ⟨areaIndex (5,8,9),true,(126407/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[95, 4, 8],⟨areaIndex (0,4,5),true,(281761/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 91, 86],⟨areaIndex (1,2,3),true,(329283/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[91, 15, 10],⟨areaIndex (1,4,5),true,(83009/250000)⟩⟩, .regular ⟨.polynomial 28,[88, 85, 18],⟨areaIndex (2,3,4),true,(140679/500000)⟩⟩,
   .regular ⟨.polynomial 29,[77, 25, 68],⟨areaIndex (3,5,7),true,(301323/1000000)⟩⟩, .regular ⟨.polynomial 1,[54, 78, 8],⟨areaIndex (3,8,9),false,(290969/500000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 26, 70],⟨areaIndex (4,5,7),true,(76073/250000)⟩⟩, .regular ⟨.polynomial 31,[27, 73, 68],⟨areaIndex (4,8,9),true,(303573/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[93, 80, 92, 3, 33],⟨areaIndex (3,7,9),true,(12757/125000)⟩⟩, .regular ⟨.polynomial 32,[109, 87, 8, 5, 32],⟨areaIndex (0,3,4),true,(157329/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[110, 2, 105, 91, 68],⟨areaIndex (2,4,8),true,(19521/125000)⟩⟩, .regular ⟨.polynomial 34,[10, 75, 30, 19, 28],⟨areaIndex (0,5,8),true,(23877/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(23877/250000)⟩, ⟨areaIndex (2,4,8),true,(19521/125000)⟩, ⟨areaIndex (0,3,4),true,(157329/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(12757/125000)⟩, ⟨areaIndex (4,8,9),true,(303573/1000000)⟩, ⟨areaIndex (4,5,7),true,(76073/250000)⟩,
   ⟨areaIndex (3,8,9),false,(290969/500000)⟩, ⟨areaIndex (3,5,7),true,(301323/1000000)⟩, ⟨areaIndex (2,3,4),true,(140679/500000)⟩,
   ⟨areaIndex (1,4,5),true,(83009/250000)⟩, ⟨areaIndex (1,2,3),true,(329283/1000000)⟩, ⟨areaIndex (0,4,5),true,(281761/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[39, 79, 9, 50, 35],⟨areaIndex (1,5,9),true,(6749/20000)⟩⟩, .regular ⟨.polynomial 7,[104, 77, 31, 86, 15],⟨areaIndex (1,5,8),true,(18801/125000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 78, 20, 87, 16],⟨areaIndex (2,5,8),true,(5981/40000)⟩⟩, .regular ⟨.polynomial 37,[93, 18, 88, 82, 64],⟨areaIndex (4,5,8),true,(95177/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 17, 83, 80, 33],⟨areaIndex (5,8,9),true,(69971/500000)⟩⟩, .regular ⟨.polynomial 39,[102, 10, 99, 12, 33],⟨areaIndex (3,4,7),true,(4211/40000)⟩⟩,
   .regular ⟨.polynomial 9,[110, 85, 5, 99, 73],⟨areaIndex (2,5,9),true,(182617/1000000)⟩⟩, .regular ⟨.polynomial 10,[91, 80, 10, 2, 13],⟨areaIndex (5,7,9),true,(2709/20000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 5, 96, 46, 115, 20, 43],⟨areaIndex (0,3,8),true,(159789/1000000)⟩⟩, .regular ⟨.polynomial 41,[19, 88, 112, 102, 48, 96, 46],⟨areaIndex (1,4,9),true,(46699/100000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 83, 3, 43, 106, 86, 71],⟨areaIndex (2,7,8),true,(117239/1000000)⟩⟩, .regular ⟨.polynomial 14,[21, 3, 114, 103, 50, 14, 48],⟨areaIndex (1,7,9),true,(14271/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(14271/100000)⟩, ⟨areaIndex (2,7,8),true,(117239/1000000)⟩, ⟨areaIndex (1,4,9),true,(46699/100000)⟩,
   ⟨areaIndex (0,3,8),true,(159789/1000000)⟩, ⟨areaIndex (5,7,9),true,(2709/20000)⟩, ⟨areaIndex (2,5,9),true,(182617/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(4211/40000)⟩, ⟨areaIndex (5,8,9),true,(69971/500000)⟩, ⟨areaIndex (4,5,8),true,(95177/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(5981/40000)⟩, ⟨areaIndex (1,5,8),true,(18801/125000)⟩, ⟨areaIndex (1,5,9),true,(6749/20000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[3, 12, 97],⟨areaIndex (0,3,5),true,(348297/1000000)⟩⟩, .regular ⟨.polynomial 42,[120, 13, 9],⟨areaIndex (0,4,5),true,(56737/200000)⟩⟩,
   .regular ⟨.polynomial 17,[115, 12, 10],⟨areaIndex (1,4,5),true,(67717/200000)⟩⟩, .regular ⟨.polynomial 43,[112, 109, 9],⟨areaIndex (2,3,4),true,(11651/40000)⟩⟩,
   .regular ⟨.polynomial 44,[53, 113, 23],⟨areaIndex (2,5,7),false,(512677/1000000)⟩⟩, .regular ⟨.polynomial 45,[18, 14, 13],⟨areaIndex (2,4,5),true,(40087/100000)⟩⟩,
   .regular ⟨.polynomial 18,[79, 21, 10],⟨areaIndex (3,5,7),false,(576601/1000000)⟩⟩, .regular ⟨.polynomial 46,[104, 80, 14],⟨areaIndex (3,8,9),false,(116233/200000)⟩⟩,
   .regular ⟨.polynomial 19,[53, 23, 93],⟨areaIndex (3,8,9),true,(310379/1000000)⟩⟩, .regular ⟨.polynomial 20,[31],⟨areaIndex (1,2,5),true,(329283/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8],⟨areaIndex (0,2,5),true,(56737/200000)⟩⟩, .regular ⟨.polynomial 22,[35],⟨areaIndex (3,4,5),false,(73289/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(73289/250000)⟩, ⟨areaIndex (0,2,5),true,(56737/200000)⟩, ⟨areaIndex (1,2,5),true,(329283/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(310379/1000000)⟩, ⟨areaIndex (3,8,9),false,(116233/200000)⟩, ⟨areaIndex (3,5,7),false,(576601/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(40087/100000)⟩, ⟨areaIndex (2,5,7),false,(512677/1000000)⟩, ⟨areaIndex (2,3,4),true,(11651/40000)⟩,
   ⟨areaIndex (1,4,5),true,(67717/200000)⟩, ⟨areaIndex (0,4,5),true,(56737/200000)⟩, ⟨areaIndex (0,3,5),true,(348297/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[8],⟨areaIndex (2,4,5),false,(28349/40000)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (2,3,4),false,(59913/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[97, 22, 26, 133, 136, 20, 33],⟨areaIndex (3,7,8),true,(23903/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[95, 30, 15, 129, 128, 115, 31],⟨areaIndex (4,7,8),true,(120819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 22, 122, 125, 5, 15, 14],⟨areaIndex (0,5,7),true,(146857/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 23, 123, 126, 7, 132, 14],⟨areaIndex (1,5,7),true,(373689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[67, 37, 48, 127, 14, 120],⟨areaIndex (3,4,7),true,(106303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[68, 38, 49, 128, 6, 7],⟨areaIndex (4,5,7),false,(266757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[13, 108, 5, 117, 19, 3],⟨areaIndex (0,5,8),true,(103549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[14, 109, 6, 118, 136, 3],⟨areaIndex (1,5,8),true,(158023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[15, 110, 7, 119, 46, 52],⟨areaIndex (2,5,8),true,(150103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[96, 27, 38, 42, 45, 13, 139],⟨areaIndex (1,2,7),true,(40483/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(40483/250000)⟩, ⟨areaIndex (2,5,8),true,(150103/1000000)⟩, ⟨areaIndex (1,5,8),true,(158023/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(103549/1000000)⟩, ⟨areaIndex (4,5,7),false,(266757/500000)⟩, ⟨areaIndex (3,4,7),true,(106303/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(373689/1000000)⟩, ⟨areaIndex (0,5,7),true,(146857/500000)⟩, ⟨areaIndex (4,7,8),true,(120819/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(23903/200000)⟩, ⟨areaIndex (2,3,4),false,(59913/100000)⟩, ⟨areaIndex (2,4,5),false,(28349/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[97, 31, 15, 121, 73, 132],⟨areaIndex (2,3,8),false,(127371/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[98, 32, 16, 122, 127, 116],⟨areaIndex (4,5,8),true,(19053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[99, 33, 17, 123, 125, 98],⟨areaIndex (4,8,9),false,(142703/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[19, 112, 42, 12, 51, 4, 32],⟨areaIndex (2,5,7),true,(245881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[20, 113, 43, 13, 124, 35],⟨areaIndex (5,7,9),true,(13563/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[9, 117, 13, 3, 120, 0],⟨areaIndex (5,8,9),true,(145193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[3, 115, 120, 14, 121, 0],⟨areaIndex (5,7,9),true,(68363/500000)⟩⟩, .regular ⟨.polynomial 24,[32, 119],⟨areaIndex (2,3,5),true,(717089/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[35, 11, 129],⟨areaIndex (0,3,5),true,(178169/500000)⟩⟩, .regular ⟨.polynomial 25,[152, 12, 7],⟨areaIndex (0,4,5),true,(145907/500000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 148, 143],⟨areaIndex (1,2,3),true,(86983/250000)⟩⟩, .regular ⟨.polynomial 27,[148, 13, 9],⟨areaIndex (1,4,5),true,(21643/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(21643/62500)⟩, ⟨areaIndex (1,2,3),true,(86983/250000)⟩, ⟨areaIndex (0,4,5),true,(145907/500000)⟩,
   ⟨areaIndex (0,3,5),true,(178169/500000)⟩, ⟨areaIndex (2,3,5),true,(717089/1000000)⟩, ⟨areaIndex (5,7,9),true,(68363/500000)⟩,
   ⟨areaIndex (5,8,9),true,(145193/1000000)⟩, ⟨areaIndex (5,7,9),true,(13563/100000)⟩, ⟨areaIndex (2,5,7),true,(245881/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(142703/250000)⟩, ⟨areaIndex (4,5,8),true,(19053/200000)⟩, ⟨areaIndex (2,3,8),false,(127371/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[145, 142, 17],⟨areaIndex (2,3,4),true,(292303/1000000)⟩⟩, .regular ⟨.polynomial 48,[86, 146, 9],⟨areaIndex (3,5,7),false,(568119/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[135, 23, 126],⟨areaIndex (3,5,7),true,(61103/200000)⟩⟩, .regular ⟨.polynomial 30,[13, 23, 127],⟨areaIndex (4,5,7),true,(77271/250000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 130, 125],⟨areaIndex (4,8,9),true,(306819/1000000)⟩⟩, .regular ⟨.polynomial 4,[150, 137, 149, 2, 90],⟨areaIndex (3,7,9),true,(51243/500000)⟩⟩,
   .regular ⟨.polynomial 49,[170, 1, 161, 44, 124],⟨areaIndex (1,4,8),true,(95019/1000000)⟩⟩, .regular ⟨.polynomial 32,[167, 145, 9, 6, 30],⟨areaIndex (0,3,4),true,(21069/125000)⟩⟩,
   .regular ⟨.polynomial 33,[168, 3, 163, 149, 126],⟨areaIndex (2,4,8),true,(157523/1000000)⟩⟩, .regular ⟨.polynomial 50,[12, 133, 28, 142, 7],⟨areaIndex (0,5,8),true,(26603/250000)⟩⟩,
   .regular ⟨.polynomial 35,[36, 137, 10, 51, 33],⟨areaIndex (1,5,9),true,(411669/1000000)⟩⟩, .regular ⟨.polynomial 7,[162, 135, 29, 144, 9],⟨areaIndex (1,5,8),true,(160383/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(160383/1000000)⟩, ⟨areaIndex (1,5,9),true,(411669/1000000)⟩, ⟨areaIndex (0,5,8),true,(26603/250000)⟩,
   ⟨areaIndex (2,4,8),true,(157523/1000000)⟩, ⟨areaIndex (0,3,4),true,(21069/125000)⟩, ⟨areaIndex (1,4,8),true,(95019/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(51243/500000)⟩, ⟨areaIndex (4,8,9),true,(306819/1000000)⟩, ⟨areaIndex (4,5,7),true,(77271/250000)⟩,
   ⟨areaIndex (3,5,7),true,(61103/200000)⟩, ⟨areaIndex (3,5,7),false,(568119/1000000)⟩, ⟨areaIndex (2,3,4),true,(292303/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[16, 136, 20, 145, 10],⟨areaIndex (2,5,8),true,(39409/250000)⟩⟩, .regular ⟨.polynomial 37,[151, 19, 146, 140, 122],⟨areaIndex (4,5,8),true,(19173/200000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 19, 141, 138, 30],⟨areaIndex (5,8,9),true,(145543/1000000)⟩⟩, .regular ⟨.polynomial 39,[160, 11, 157, 12, 46],⟨areaIndex (3,4,7),true,(1742/15625)⟩⟩,
   .regular ⟨.polynomial 9,[168, 143, 5, 157, 131],⟨areaIndex (2,5,9),true,(103223/500000)⟩⟩, .regular ⟨.polynomial 51,[141, 161, 138, 21, 2, 162, 28],⟨areaIndex (5,7,9),true,(139551/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 5, 154, 43, 173, 22, 41],⟨areaIndex (0,3,8),true,(42203/250000)⟩⟩, .regular ⟨.polynomial 41,[20, 146, 170, 160, 45, 154, 104],⟨areaIndex (1,4,9),true,(97283/200000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 141, 3, 41, 164, 144, 129],⟨areaIndex (2,7,8),true,(3839/31250)⟩⟩, .regular ⟨.polynomial 14,[22, 3, 172, 161, 47, 15, 106],⟨areaIndex (1,7,9),true,(76441/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 12, 155],⟨areaIndex (0,3,5),true,(11507/31250)⟩⟩, .regular ⟨.polynomial 42,[178, 13, 9],⟨areaIndex (0,4,5),true,(295277/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(295277/1000000)⟩, ⟨areaIndex (0,3,5),true,(11507/31250)⟩, ⟨areaIndex (1,7,9),true,(76441/500000)⟩,
   ⟨areaIndex (2,7,8),true,(3839/31250)⟩, ⟨areaIndex (1,4,9),true,(97283/200000)⟩, ⟨areaIndex (0,3,8),true,(42203/250000)⟩,
   ⟨areaIndex (5,7,9),true,(139551/1000000)⟩, ⟨areaIndex (2,5,9),true,(103223/500000)⟩, ⟨areaIndex (3,4,7),true,(1742/15625)⟩,
   ⟨areaIndex (5,8,9),true,(145543/1000000)⟩, ⟨areaIndex (4,5,8),true,(19173/200000)⟩, ⟨areaIndex (2,5,8),true,(39409/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 17,[17, 12, 10],⟨areaIndex (1,4,5),true,(351267/1000000)⟩⟩, .regular ⟨.polynomial 43,[170, 167, 9],⟨areaIndex (2,3,4),true,(18593/62500)⟩⟩,
   .regular ⟨.polynomial 44,[111, 171, 23],⟨areaIndex (2,5,7),false,(101697/200000)⟩⟩, .regular ⟨.polynomial 45,[18, 14, 13],⟨areaIndex (2,4,5),true,(25689/62500)⟩⟩,
   .regular ⟨.polynomial 46,[161, 137, 13],⟨areaIndex (3,8,9),false,(143891/250000)⟩⟩, .regular ⟨.polynomial 19,[50, 23, 150],⟨areaIndex (3,8,9),true,(315001/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[31],⟨areaIndex (1,2,5),true,(86983/250000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,2,5),true,(295277/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[36],⟨areaIndex (3,4,5),false,(282911/1000000)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (2,4,5),false,(43907/62500)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(36811/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[154, 21, 25, 190, 193, 19, 32],⟨areaIndex (3,7,8),true,(30261/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(30261/250000)⟩, ⟨areaIndex (2,3,4),false,(36811/62500)⟩, ⟨areaIndex (2,4,5),false,(43907/62500)⟩,
   ⟨areaIndex (3,4,5),false,(282911/1000000)⟩, ⟨areaIndex (0,2,5),true,(295277/1000000)⟩, ⟨areaIndex (1,2,5),true,(86983/250000)⟩,
   ⟨areaIndex (3,8,9),true,(315001/1000000)⟩, ⟨areaIndex (3,8,9),false,(143891/250000)⟩, ⟨areaIndex (2,4,5),true,(25689/62500)⟩,
   ⟨areaIndex (2,5,7),false,(101697/200000)⟩, ⟨areaIndex (2,3,4),true,(18593/62500)⟩, ⟨areaIndex (1,4,5),true,(351267/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[152, 30, 14, 186, 29, 172, 31],⟨areaIndex (4,7,8),true,(60771/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 21, 179, 182, 5, 14, 13],⟨areaIndex (0,5,7),true,(61359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 22, 180, 183, 7, 189, 13],⟨areaIndex (1,5,7),true,(389217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[124, 36, 47, 184, 5, 6],⟨areaIndex (4,5,7),false,(516729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[38, 164, 4, 173, 17, 2],⟨areaIndex (0,5,8),true,(110499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[39, 165, 5, 174, 192, 2],⟨areaIndex (1,5,8),true,(6517/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[151, 24, 36, 39, 43, 11, 194],⟨areaIndex (1,2,7),true,(21099/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[152, 28, 13, 176, 128, 187],⟨areaIndex (2,3,8),false,(126123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[153, 29, 14, 177, 182, 171],⟨areaIndex (4,5,8),true,(19181/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[16, 166, 39, 9, 49, 32, 28],⟨areaIndex (2,5,7),true,(258297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[6, 170, 9, 1, 173, 28],⟨areaIndex (5,8,9),true,(30161/200000)⟩⟩, .regular ⟨.polynomial 24,[26, 171],⟨areaIndex (2,3,5),true,(361349/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(361349/500000)⟩, ⟨areaIndex (5,8,9),true,(30161/200000)⟩, ⟨areaIndex (2,5,7),true,(258297/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(19181/200000)⟩, ⟨areaIndex (2,3,8),false,(126123/200000)⟩, ⟨areaIndex (1,2,7),true,(21099/125000)⟩,
   ⟨areaIndex (1,5,8),true,(6517/40000)⟩, ⟨areaIndex (0,5,8),true,(110499/1000000)⟩, ⟨areaIndex (4,5,7),false,(516729/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(389217/1000000)⟩, ⟨areaIndex (0,5,7),true,(61359/200000)⟩, ⟨areaIndex (4,7,8),true,(60771/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[29, 7, 181],⟨areaIndex (0,3,5),true,(372311/1000000)⟩⟩, .regular ⟨.polynomial 25,[204, 8, 4],⟨areaIndex (0,4,5),true,(74851/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 200, 195],⟨areaIndex (1,2,3),true,(44349/125000)⟩⟩, .regular ⟨.polynomial 27,[44, 9, 6],⟨areaIndex (1,4,5),true,(353849/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[137, 197, 6],⟨areaIndex (3,5,7),false,(555703/1000000)⟩⟩, .regular ⟨.polynomial 29,[186, 17, 177],⟨areaIndex (3,5,7),true,(76761/250000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 17, 178],⟨areaIndex (4,5,7),true,(310447/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 181, 176],⟨areaIndex (4,8,9),true,(153771/500000)⟩⟩,
   .regular ⟨.polynomial 52,[30, 188, 168, 23, 141],⟨areaIndex (3,4,9),true,(24727/250000)⟩⟩, .regular ⟨.polynomial 4,[202, 189, 201, 3, 142],⟨areaIndex (3,7,9),true,(51321/500000)⟩⟩,
   .regular ⟨.polynomial 49,[222, 2, 213, 38, 176],⟨areaIndex (1,4,8),true,(97179/1000000)⟩⟩, .regular ⟨.polynomial 32,[219, 197, 9, 33, 25],⟨areaIndex (0,3,4),true,(17541/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(17541/100000)⟩, ⟨areaIndex (1,4,8),true,(97179/1000000)⟩, ⟨areaIndex (3,7,9),true,(51321/500000)⟩,
   ⟨areaIndex (3,4,9),true,(24727/250000)⟩, ⟨areaIndex (4,8,9),true,(153771/500000)⟩, ⟨areaIndex (4,5,7),true,(310447/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(76761/250000)⟩, ⟨areaIndex (3,5,7),false,(555703/1000000)⟩, ⟨areaIndex (1,4,5),true,(353849/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(44349/125000)⟩, ⟨areaIndex (0,4,5),true,(74851/250000)⟩, ⟨areaIndex (0,3,5),true,(372311/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[220, 4, 215, 201, 178],⟨areaIndex (2,4,8),true,(2466/15625)⟩⟩, .regular ⟨.polynomial 50,[12, 185, 23, 194, 8],⟨areaIndex (0,5,8),true,(28413/250000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 189, 10, 45, 28],⟨areaIndex (1,5,9),true,(447701/1000000)⟩⟩, .regular ⟨.polynomial 7,[214, 187, 24, 196, 10],⟨areaIndex (1,5,8),true,(33313/200000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 188, 18, 197, 11],⟨areaIndex (2,5,8),true,(82087/500000)⟩⟩, .regular ⟨.polynomial 37,[203, 18, 198, 192, 174],⟨areaIndex (4,5,8),true,(48253/500000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 48, 193, 190, 26],⟨areaIndex (5,8,9),true,(150967/1000000)⟩⟩, .regular ⟨.polynomial 39,[212, 12, 209, 13, 40],⟨areaIndex (3,4,7),true,(14117/125000)⟩⟩,
   .regular ⟨.polynomial 9,[220, 195, 5, 209, 183],⟨areaIndex (2,5,9),true,(43603/200000)⟩⟩, .regular ⟨.polynomial 51,[193, 213, 190, 21, 2, 214, 25],⟨areaIndex (5,7,9),true,(142559/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 5, 206, 38, 225, 22, 36],⟨areaIndex (0,3,8),true,(87877/500000)⟩⟩, .regular ⟨.polynomial 41,[20, 198, 222, 212, 40, 14, 156],⟨areaIndex (1,4,9),true,(495843/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(495843/1000000)⟩, ⟨areaIndex (0,3,8),true,(87877/500000)⟩, ⟨areaIndex (5,7,9),true,(142559/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(43603/200000)⟩, ⟨areaIndex (3,4,7),true,(14117/125000)⟩, ⟨areaIndex (5,8,9),true,(150967/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(48253/500000)⟩, ⟨areaIndex (2,5,8),true,(82087/500000)⟩, ⟨areaIndex (1,5,8),true,(33313/200000)⟩,
   ⟨areaIndex (1,5,9),true,(447701/1000000)⟩, ⟨areaIndex (0,5,8),true,(28413/250000)⟩, ⟨areaIndex (2,4,8),true,(2466/15625)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 13,[24, 193, 3, 36, 216, 196, 181],⟨areaIndex (2,7,8),true,(31399/250000)⟩⟩, .regular ⟨.polynomial 14,[22, 3, 224, 213, 42, 15, 158],⟨areaIndex (1,7,9),true,(78641/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 12, 207],⟨areaIndex (0,3,5),true,(191203/500000)⟩⟩, .regular ⟨.polynomial 42,[230, 13, 9],⟨areaIndex (0,4,5),true,(151579/500000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 12, 10],⟨areaIndex (1,4,5),true,(1441/4000)⟩⟩, .regular ⟨.polynomial 43,[222, 219, 9],⟨areaIndex (2,3,4),true,(37367/125000)⟩⟩,
   .regular ⟨.polynomial 44,[163, 223, 24],⟨areaIndex (2,5,7),false,(126739/250000)⟩⟩, .regular ⟨.polynomial 45,[18, 14, 13],⟨areaIndex (2,4,5),true,(52313/125000)⟩⟩,
   .regular ⟨.polynomial 46,[213, 189, 13],⟨areaIndex (3,8,9),false,(28507/50000)⟩⟩, .regular ⟨.polynomial 19,[45, 23, 202],⟨areaIndex (3,8,9),true,(158343/500000)⟩⟩,
   .regular ⟨.polynomial 20,[31],⟨areaIndex (1,2,5),true,(44349/125000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,2,5),true,(151579/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(151579/500000)⟩, ⟨areaIndex (1,2,5),true,(44349/125000)⟩, ⟨areaIndex (3,8,9),true,(158343/500000)⟩,
   ⟨areaIndex (3,8,9),false,(28507/50000)⟩, ⟨areaIndex (2,4,5),true,(52313/125000)⟩, ⟨areaIndex (2,5,7),false,(126739/250000)⟩,
   ⟨areaIndex (2,3,4),true,(37367/125000)⟩, ⟨areaIndex (1,4,5),true,(1441/4000)⟩, ⟨areaIndex (0,4,5),true,(151579/500000)⟩,
   ⟨areaIndex (0,3,5),true,(191203/500000)⟩, ⟨areaIndex (1,7,9),true,(78641/500000)⟩, ⟨areaIndex (2,7,8),true,(31399/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[36],⟨areaIndex (3,4,5),false,(138651/500000)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (2,4,5),false,(87633/125000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(72687/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[206, 21, 25, 242, 245, 19, 33],⟨areaIndex (3,7,8),true,(30403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[204, 30, 14, 238, 29, 224, 32],⟨areaIndex (4,7,8),true,(121953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 21, 231, 234, 5, 14, 13],⟨areaIndex (0,5,7),true,(39479/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 22, 232, 235, 7, 241, 13],⟨areaIndex (1,5,7),true,(7917/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[176, 37, 45, 236, 5, 6],⟨areaIndex (4,5,7),false,(508501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[39, 216, 4, 225, 17, 2],⟨areaIndex (0,5,8),true,(58427/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[40, 217, 5, 226, 244, 2],⟨areaIndex (1,5,8),true,(6707/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[203, 24, 36, 40, 43, 11, 246],⟨areaIndex (1,2,7),true,(171849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[204, 28, 13, 228, 180, 239],⟨areaIndex (2,3,8),false,(156143/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(156143/250000)⟩, ⟨areaIndex (1,2,7),true,(171849/1000000)⟩, ⟨areaIndex (1,5,8),true,(6707/40000)⟩,
   ⟨areaIndex (0,5,8),true,(58427/500000)⟩, ⟨areaIndex (4,5,7),false,(508501/1000000)⟩, ⟨areaIndex (1,5,7),true,(7917/20000)⟩,
   ⟨areaIndex (0,5,7),true,(39479/125000)⟩, ⟨areaIndex (4,7,8),true,(121953/1000000)⟩, ⟨areaIndex (3,7,8),true,(30403/250000)⟩,
   ⟨areaIndex (2,3,4),false,(72687/125000)⟩, ⟨areaIndex (2,4,5),false,(87633/125000)⟩, ⟨areaIndex (3,4,5),false,(138651/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[205, 29, 14, 229, 234, 223],⟨areaIndex (4,5,8),true,(3861/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[16, 218, 39, 9, 49, 32, 28],⟨areaIndex (2,5,7),true,(266763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[6, 222, 9, 1, 225, 28],⟨areaIndex (5,8,9),true,(76993/500000)⟩⟩, .regular ⟨.polynomial 24,[26, 223],⟨areaIndex (2,3,5),true,(362723/500000)⟩⟩,
   .regular ⟨.polynomial 47,[29, 7, 233],⟨areaIndex (0,3,5),true,(48201/125000)⟩⟩, .regular ⟨.polynomial 25,[256, 8, 4],⟨areaIndex (0,4,5),true,(306379/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 252, 247],⟨areaIndex (1,2,3),true,(357849/1000000)⟩⟩, .regular ⟨.polynomial 27,[44, 9, 6],⟨areaIndex (1,4,5),true,(361379/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[189, 249, 6],⟨areaIndex (3,5,7),false,(547237/1000000)⟩⟩, .regular ⟨.polynomial 29,[238, 17, 229],⟨areaIndex (3,5,7),true,(76903/250000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 17, 230],⟨areaIndex (4,5,7),true,(155739/500000)⟩⟩, .regular ⟨.polynomial 31,[18, 233, 228],⟨areaIndex (4,8,9),true,(307953/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(307953/1000000)⟩, ⟨areaIndex (4,5,7),true,(155739/500000)⟩, ⟨areaIndex (3,5,7),true,(76903/250000)⟩,
   ⟨areaIndex (3,5,7),false,(547237/1000000)⟩, ⟨areaIndex (1,4,5),true,(361379/1000000)⟩, ⟨areaIndex (1,2,3),true,(357849/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(306379/1000000)⟩, ⟨areaIndex (0,3,5),true,(48201/125000)⟩, ⟨areaIndex (2,3,5),true,(362723/500000)⟩,
   ⟨areaIndex (5,8,9),true,(76993/500000)⟩, ⟨areaIndex (2,5,7),true,(266763/1000000)⟩, ⟨areaIndex (4,5,8),true,(3861/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 52,[30, 240, 220, 23, 193],⟨areaIndex (3,4,9),true,(102567/1000000)⟩⟩, .regular ⟨.polynomial 4,[254, 241, 253, 3, 194],⟨areaIndex (3,7,9),true,(102701/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[274, 2, 265, 38, 228],⟨areaIndex (1,4,8),true,(98237/1000000)⟩⟩, .regular ⟨.polynomial 32,[271, 249, 9, 33, 25],⟨areaIndex (0,3,4),true,(35873/200000)⟩⟩,
   .regular ⟨.polynomial 33,[272, 4, 267, 253, 230],⟨areaIndex (2,4,8),true,(39499/250000)⟩⟩, .regular ⟨.polynomial 53,[29, 240, 11, 44, 27],⟨areaIndex (0,5,9),true,(19769/50000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 238, 24, 247, 9],⟨areaIndex (0,5,8),true,(23841/200000)⟩⟩, .regular ⟨.polynomial 35,[32, 242, 11, 46, 29],⟨areaIndex (1,5,9),true,(463597/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[267, 240, 25, 249, 11],⟨areaIndex (1,5,8),true,(170269/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 241, 19, 250, 12],⟨areaIndex (2,5,8),true,(8431/50000)⟩⟩,
   .regular ⟨.polynomial 37,[256, 19, 251, 245, 227],⟨areaIndex (4,5,8),true,(9687/100000)⟩⟩, .regular ⟨.polynomial 38,[0, 49, 246, 243, 27],⟨areaIndex (5,8,9),true,(154083/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(154083/1000000)⟩, ⟨areaIndex (4,5,8),true,(9687/100000)⟩, ⟨areaIndex (2,5,8),true,(8431/50000)⟩,
   ⟨areaIndex (1,5,8),true,(170269/1000000)⟩, ⟨areaIndex (1,5,9),true,(463597/1000000)⟩, ⟨areaIndex (0,5,8),true,(23841/200000)⟩,
   ⟨areaIndex (0,5,9),true,(19769/50000)⟩, ⟨areaIndex (2,4,8),true,(39499/250000)⟩, ⟨areaIndex (0,3,4),true,(35873/200000)⟩,
   ⟨areaIndex (1,4,8),true,(98237/1000000)⟩, ⟨areaIndex (3,7,9),true,(102701/1000000)⟩, ⟨areaIndex (3,4,9),true,(102567/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[265, 13, 262, 14, 41],⟨areaIndex (3,4,7),true,(11357/100000)⟩⟩, .regular ⟨.polynomial 9,[273, 248, 5, 262, 236],⟨areaIndex (2,5,9),true,(223119/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[246, 266, 243, 22, 2, 267, 26],⟨areaIndex (5,7,9),true,(144811/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 5, 259, 39, 278, 23, 37],⟨areaIndex (0,3,8),true,(17959/100000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 251, 275, 265, 41, 15, 209],⟨areaIndex (1,4,9),true,(500361/1000000)⟩⟩, .regular ⟨.polynomial 13,[25, 246, 3, 37, 269, 249, 234],⟨areaIndex (2,7,8),true,(5073/40000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 3, 277, 266, 43, 16, 211],⟨areaIndex (1,7,9),true,(3189/20000)⟩⟩, .regular ⟨.polynomial 16,[3, 12, 260],⟨areaIndex (0,3,5),true,(78359/200000)⟩⟩,
   .regular ⟨.polynomial 42,[283, 13, 9],⟨areaIndex (0,4,5),true,(12363/40000)⟩⟩, .regular ⟨.polynomial 17,[18, 12, 10],⟨areaIndex (1,4,5),true,(5709/15625)⟩⟩,
   .regular ⟨.polynomial 43,[275, 272, 9],⟨areaIndex (2,3,4),true,(29957/100000)⟩⟩, .regular ⟨.polynomial 44,[216, 276, 25],⟨areaIndex (2,5,7),false,(126597/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(126597/250000)⟩, ⟨areaIndex (2,3,4),true,(29957/100000)⟩, ⟨areaIndex (1,4,5),true,(5709/15625)⟩,
   ⟨areaIndex (0,4,5),true,(12363/40000)⟩, ⟨areaIndex (0,3,5),true,(78359/200000)⟩, ⟨areaIndex (1,7,9),true,(3189/20000)⟩,
   ⟨areaIndex (2,7,8),true,(5073/40000)⟩, ⟨areaIndex (1,4,9),true,(500361/1000000)⟩, ⟨areaIndex (0,3,8),true,(17959/100000)⟩,
   ⟨areaIndex (5,7,9),true,(144811/1000000)⟩, ⟨areaIndex (2,5,9),true,(223119/1000000)⟩, ⟨areaIndex (3,4,7),true,(11357/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 45,[19, 14, 13],⟨areaIndex (2,4,5),true,(211743/500000)⟩⟩, .regular ⟨.polynomial 46,[266, 242, 13],⟨areaIndex (3,8,9),false,(35439/62500)⟩⟩,
   .regular ⟨.polynomial 19,[46, 24, 255],⟨areaIndex (3,8,9),true,(317313/1000000)⟩⟩, .regular ⟨.polynomial 20,[32],⟨areaIndex (1,2,5),true,(357849/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (0,2,5),true,(12363/40000)⟩⟩, .regular ⟨.polynomial 22,[37],⟨areaIndex (3,4,5),false,(137277/500000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (2,4,5),false,(70043/100000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(288257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[259, 21, 25, 295, 298, 19, 34],⟨areaIndex (3,7,8),true,(121921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[257, 31, 14, 291, 30, 277, 33],⟨areaIndex (4,7,8),true,(61081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 21, 284, 287, 6, 293, 12],⟨areaIndex (1,5,7),true,(399103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[228, 37, 45, 288, 4, 5],⟨areaIndex (4,5,7),false,(251677/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(251677/500000)⟩, ⟨areaIndex (1,5,7),true,(399103/1000000)⟩, ⟨areaIndex (4,7,8),true,(61081/500000)⟩,
   ⟨areaIndex (3,7,8),true,(121921/1000000)⟩, ⟨areaIndex (2,3,4),false,(288257/500000)⟩, ⟨areaIndex (2,4,5),false,(70043/100000)⟩,
   ⟨areaIndex (3,4,5),false,(137277/500000)⟩, ⟨areaIndex (0,2,5),true,(12363/40000)⟩, ⟨areaIndex (1,2,5),true,(357849/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(317313/1000000)⟩, ⟨areaIndex (3,8,9),false,(35439/62500)⟩, ⟨areaIndex (2,4,5),true,(211743/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[254, 270, 284, 286, 7, 15, 30],⟨areaIndex (0,5,7),true,(322507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[40, 269, 4, 278, 17, 0],⟨areaIndex (0,5,8),true,(121391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[41, 270, 5, 279, 297, 3],⟨areaIndex (1,5,8),true,(85411/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[256, 24, 37, 41, 308, 10, 306],⟨areaIndex (0,2,7),true,(8309/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[257, 25, 38, 42, 45, 12, 300],⟨areaIndex (1,2,7),true,(173521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[258, 29, 14, 282, 234, 293],⟨areaIndex (2,3,8),false,(6211/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[259, 30, 15, 283, 288, 277],⟨areaIndex (4,5,8),true,(96881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[17, 272, 41, 10, 51, 33, 29],⟨areaIndex (2,5,7),true,(54333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[8, 276, 10, 1, 279, 29],⟨areaIndex (5,8,9),true,(31219/200000)⟩⟩, .regular ⟨.polynomial 24,[27, 277],⟨areaIndex (2,3,5),true,(29067/40000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 312, 299],⟨areaIndex (0,2,3),true,(17609/50000)⟩⟩, .regular ⟨.polynomial 47,[31, 9, 288],⟨areaIndex (0,3,5),true,(393981/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(393981/1000000)⟩, ⟨areaIndex (0,2,3),true,(17609/50000)⟩, ⟨areaIndex (2,3,5),true,(29067/40000)⟩,
   ⟨areaIndex (5,8,9),true,(31219/200000)⟩, ⟨areaIndex (2,5,7),true,(54333/200000)⟩, ⟨areaIndex (4,5,8),true,(96881/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(6211/10000)⟩, ⟨areaIndex (1,2,7),true,(173521/1000000)⟩, ⟨areaIndex (0,2,7),true,(8309/50000)⟩,
   ⟨areaIndex (1,5,8),true,(85411/500000)⟩, ⟨areaIndex (0,5,8),true,(121391/1000000)⟩, ⟨areaIndex (0,5,7),true,(322507/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 25,[311, 10, 5],⟨areaIndex (0,4,5),true,(38909/125000)⟩⟩, .regular ⟨.polynomial 26,[8, 307, 302],⟨areaIndex (1,2,3),true,(359521/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[47, 11, 7],⟨areaIndex (1,4,5),true,(18297/50000)⟩⟩, .regular ⟨.polynomial 48,[244, 304, 7],⟨areaIndex (3,5,7),false,(108467/200000)⟩⟩,
   .regular ⟨.polynomial 29,[293, 19, 284],⟨areaIndex (3,5,7),true,(307921/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 19, 285],⟨areaIndex (4,5,7),true,(312043/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 288, 283],⟨areaIndex (4,8,9),true,(154081/500000)⟩⟩, .regular ⟨.polynomial 52,[32, 295, 275, 25, 248],⟨areaIndex (3,4,9),true,(104303/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[309, 296, 308, 3, 249],⟨areaIndex (3,7,9),true,(25683/250000)⟩⟩, .regular ⟨.polynomial 49,[329, 2, 320, 40, 283],⟨areaIndex (1,4,8),true,(19749/200000)⟩⟩,
   .regular ⟨.polynomial 32,[326, 304, 9, 35, 27],⟨areaIndex (0,3,4),true,(181897/1000000)⟩⟩, .regular ⟨.polynomial 33,[327, 4, 322, 308, 285],⟨areaIndex (2,4,8),true,(158083/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(158083/1000000)⟩, ⟨areaIndex (0,3,4),true,(181897/1000000)⟩, ⟨areaIndex (1,4,8),true,(19749/200000)⟩,
   ⟨areaIndex (3,7,9),true,(25683/250000)⟩, ⟨areaIndex (3,4,9),true,(104303/1000000)⟩, ⟨areaIndex (4,8,9),true,(154081/500000)⟩,
   ⟨areaIndex (4,5,7),true,(312043/1000000)⟩, ⟨areaIndex (3,5,7),true,(307921/1000000)⟩, ⟨areaIndex (3,5,7),false,(108467/200000)⟩,
   ⟨areaIndex (1,4,5),true,(18297/50000)⟩, ⟨areaIndex (1,2,3),true,(359521/1000000)⟩, ⟨areaIndex (0,4,5),true,(38909/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 53,[31, 295, 11, 46, 29],⟨areaIndex (0,5,9),true,(25337/62500)⟩⟩, .regular ⟨.polynomial 50,[13, 293, 24, 302, 9],⟨areaIndex (0,5,8),true,(122863/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[34, 297, 11, 48, 31],⟨areaIndex (1,5,9),true,(117783/250000)⟩⟩, .regular ⟨.polynomial 7,[322, 295, 28, 304, 11],⟨areaIndex (1,5,8),true,(86183/500000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 296, 20, 305, 12],⟨areaIndex (2,5,8),true,(42799/250000)⟩⟩, .regular ⟨.polynomial 37,[311, 20, 306, 300, 282],⟨areaIndex (4,5,8),true,(97111/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 51, 301, 298, 30],⟨areaIndex (5,8,9),true,(156161/1000000)⟩⟩, .regular ⟨.polynomial 39,[320, 13, 317, 14, 43],⟨areaIndex (3,4,7),true,(56929/500000)⟩⟩,
   .regular ⟨.polynomial 9,[328, 303, 5, 317, 291],⟨areaIndex (2,5,9),true,(112769/500000)⟩⟩, .regular ⟨.polynomial 51,[301, 321, 298, 23, 2, 322, 27],⟨areaIndex (5,7,9),true,(36529/250000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 5, 314, 41, 333, 24, 39],⟨areaIndex (0,3,8),true,(9099/50000)⟩⟩, .regular ⟨.polynomial 41,[21, 306, 330, 320, 43, 15, 264],⟨areaIndex (1,4,9),true,(502671/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(502671/1000000)⟩, ⟨areaIndex (0,3,8),true,(9099/50000)⟩, ⟨areaIndex (5,7,9),true,(36529/250000)⟩,
   ⟨areaIndex (2,5,9),true,(112769/500000)⟩, ⟨areaIndex (3,4,7),true,(56929/500000)⟩, ⟨areaIndex (5,8,9),true,(156161/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(97111/1000000)⟩, ⟨areaIndex (2,5,8),true,(42799/250000)⟩, ⟨areaIndex (1,5,8),true,(86183/500000)⟩,
   ⟨areaIndex (1,5,9),true,(117783/250000)⟩, ⟨areaIndex (0,5,8),true,(122863/1000000)⟩, ⟨areaIndex (0,5,9),true,(25337/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 13,[26, 301, 3, 39, 324, 304, 289],⟨areaIndex (2,7,8),true,(31853/250000)⟩⟩, .regular ⟨.polynomial 14,[23, 3, 332, 321, 45, 16, 266],⟨areaIndex (1,7,9),true,(160593/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 12, 315],⟨areaIndex (0,3,5),true,(397843/1000000)⟩⟩, .regular ⟨.polynomial 42,[338, 13, 9],⟨areaIndex (0,4,5),true,(156487/500000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 12, 10],⟨areaIndex (1,4,5),true,(184111/500000)⟩⟩, .regular ⟨.polynomial 43,[330, 327, 9],⟨areaIndex (2,3,4),true,(149929/500000)⟩⟩,
   .regular ⟨.polynomial 44,[271, 331, 25],⟨areaIndex (2,5,7),false,(506079/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 14, 13],⟨areaIndex (2,4,5),true,(42639/100000)⟩⟩,
   .regular ⟨.polynomial 46,[321, 297, 13],⟨areaIndex (3,8,9),false,(282473/500000)⟩⟩, .regular ⟨.polynomial 19,[48, 24, 310],⟨areaIndex (3,8,9),true,(317653/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[32],⟨areaIndex (1,2,5),true,(359521/1000000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,2,5),true,(156487/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(156487/500000)⟩, ⟨areaIndex (1,2,5),true,(359521/1000000)⟩, ⟨areaIndex (3,8,9),true,(317653/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(282473/500000)⟩, ⟨areaIndex (2,4,5),true,(42639/100000)⟩, ⟨areaIndex (2,5,7),false,(506079/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(149929/500000)⟩, ⟨areaIndex (1,4,5),true,(184111/500000)⟩, ⟨areaIndex (0,4,5),true,(156487/500000)⟩,
   ⟨areaIndex (0,3,5),true,(397843/1000000)⟩, ⟨areaIndex (1,7,9),true,(160593/1000000)⟩, ⟨areaIndex (2,7,8),true,(31853/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 22,[38],⟨areaIndex (3,4,5),false,(10933/40000)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (2,4,5),false,(350071/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(57361/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[314, 21, 25, 350, 353, 19, 34],⟨areaIndex (3,7,8),true,(122101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[312, 31, 14, 346, 30, 332, 33],⟨areaIndex (4,7,8),true,(15283/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 21, 339, 342, 6, 348, 12],⟨areaIndex (1,5,7),true,(400903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[283, 37, 46, 343, 4, 5],⟨areaIndex (4,5,7),false,(15641/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[309, 325, 339, 341, 7, 15, 30],⟨areaIndex (0,5,7),true,(163679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[40, 324, 4, 333, 17, 0],⟨areaIndex (0,5,8),true,(124357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[41, 325, 5, 334, 352, 3],⟨areaIndex (1,5,8),true,(86337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[311, 24, 37, 41, 47, 10, 361],⟨areaIndex (0,2,7),true,(41819/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[312, 25, 38, 42, 45, 12, 355],⟨areaIndex (1,2,7),true,(174467/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(174467/1000000)⟩, ⟨areaIndex (0,2,7),true,(41819/250000)⟩, ⟨areaIndex (1,5,8),true,(86337/500000)⟩,
   ⟨areaIndex (0,5,8),true,(124357/1000000)⟩, ⟨areaIndex (0,5,7),true,(163679/500000)⟩, ⟨areaIndex (4,5,7),false,(15641/31250)⟩,
   ⟨areaIndex (1,5,7),true,(400903/1000000)⟩, ⟨areaIndex (4,7,8),true,(15283/125000)⟩, ⟨areaIndex (3,7,8),true,(122101/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(57361/100000)⟩, ⟨areaIndex (2,4,5),false,(350071/500000)⟩, ⟨areaIndex (3,4,5),false,(10933/40000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[313, 29, 14, 337, 289, 348],⟨areaIndex (2,3,8),false,(123757/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[314, 30, 15, 338, 343, 332],⟨areaIndex (4,5,8),true,(48559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[17, 327, 41, 10, 52, 33, 29],⟨areaIndex (2,5,7),true,(137191/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[8, 331, 10, 1, 334, 29],⟨areaIndex (5,8,9),true,(157303/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[27, 332],⟨areaIndex (2,3,5),true,(363631/500000)⟩⟩, .regular ⟨.polynomial 54,[6, 367, 354],⟨areaIndex (0,2,3),true,(88319/250000)⟩⟩,
   .regular ⟨.polynomial 47,[31, 9, 343],⟨areaIndex (0,3,5),true,(399337/1000000)⟩⟩, .regular ⟨.polynomial 25,[366, 10, 5],⟨areaIndex (0,4,5),true,(12579/40000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 362, 357],⟨areaIndex (1,2,3),true,(360467/1000000)⟩⟩, .regular ⟨.polynomial 27,[47, 11, 7],⟨areaIndex (1,4,5),true,(368537/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[299, 359, 7],⟨areaIndex (3,5,7),false,(269809/500000)⟩⟩, .regular ⟨.polynomial 29,[348, 19, 339],⟨areaIndex (3,5,7),true,(308101/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(308101/1000000)⟩, ⟨areaIndex (3,5,7),false,(269809/500000)⟩, ⟨areaIndex (1,4,5),true,(368537/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(360467/1000000)⟩, ⟨areaIndex (0,4,5),true,(12579/40000)⟩, ⟨areaIndex (0,3,5),true,(399337/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(88319/250000)⟩, ⟨areaIndex (2,3,5),true,(363631/500000)⟩, ⟨areaIndex (5,8,9),true,(157303/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(137191/500000)⟩, ⟨areaIndex (4,5,8),true,(48559/500000)⟩, ⟨areaIndex (2,3,8),false,(123757/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 30,[10, 19, 340],⟨areaIndex (4,5,7),true,(156191/500000)⟩⟩, .regular ⟨.polynomial 31,[20, 343, 338],⟨areaIndex (4,8,9),true,(38533/125000)⟩⟩,
   .regular ⟨.polynomial 52,[32, 350, 330, 25, 303],⟨areaIndex (3,4,9),true,(52541/500000)⟩⟩, .regular ⟨.polynomial 4,[364, 351, 363, 3, 304],⟨areaIndex (3,7,9),true,(102751/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[384, 2, 375, 40, 338],⟨areaIndex (1,4,8),true,(24751/250000)⟩⟩, .regular ⟨.polynomial 32,[381, 359, 9, 35, 27],⟨areaIndex (0,3,4),true,(11467/62500)⟩⟩,
   .regular ⟨.polynomial 33,[382, 4, 377, 363, 340],⟨areaIndex (2,4,8),true,(79063/500000)⟩⟩, .regular ⟨.polynomial 53,[31, 350, 11, 46, 29],⟨areaIndex (0,5,9),true,(41153/100000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 348, 24, 357, 9],⟨areaIndex (0,5,8),true,(125241/1000000)⟩⟩, .regular ⟨.polynomial 35,[34, 352, 11, 48, 31],⟨areaIndex (1,5,9),true,(118771/250000)⟩⟩,
   .regular ⟨.polynomial 7,[377, 350, 28, 359, 11],⟨areaIndex (1,5,8),true,(21693/125000)⟩⟩, .regular ⟨.polynomial 36,[18, 351, 20, 360, 12],⟨areaIndex (2,5,8),true,(172627/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(172627/1000000)⟩, ⟨areaIndex (1,5,8),true,(21693/125000)⟩, ⟨areaIndex (1,5,9),true,(118771/250000)⟩,
   ⟨areaIndex (0,5,8),true,(125241/1000000)⟩, ⟨areaIndex (0,5,9),true,(41153/100000)⟩, ⟨areaIndex (2,4,8),true,(79063/500000)⟩,
   ⟨areaIndex (0,3,4),true,(11467/62500)⟩, ⟨areaIndex (1,4,8),true,(24751/250000)⟩, ⟨areaIndex (3,7,9),true,(102751/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(52541/500000)⟩, ⟨areaIndex (4,8,9),true,(38533/125000)⟩, ⟨areaIndex (4,5,7),true,(156191/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 37,[366, 20, 361, 355, 337],⟨areaIndex (4,5,8),true,(97249/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 51, 356, 353, 30],⟨areaIndex (5,8,9),true,(78671/500000)⟩⟩,
   .regular ⟨.polynomial 39,[375, 13, 372, 14, 43],⟨areaIndex (3,4,7),true,(114023/1000000)⟩⟩, .regular ⟨.polynomial 9,[383, 358, 5, 372, 346],⟨areaIndex (2,5,9),true,(226807/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[356, 376, 353, 23, 2, 377, 27],⟨areaIndex (5,7,9),true,(9183/62500)⟩⟩, .regular ⟨.polynomial 40,[11, 5, 369, 41, 388, 24, 39],⟨areaIndex (0,3,8),true,(183411/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 361, 385, 375, 43, 15, 319],⟨areaIndex (1,4,9),true,(62987/125000)⟩⟩, .regular ⟨.polynomial 13,[26, 356, 3, 39, 379, 359, 344],⟨areaIndex (2,7,8),true,(127719/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 3, 387, 376, 45, 16, 321],⟨areaIndex (1,7,9),true,(32253/200000)⟩⟩, .regular ⟨.polynomial 16,[3, 12, 370],⟨areaIndex (0,3,5),true,(100413/250000)⟩⟩,
   .regular ⟨.polynomial 42,[393, 13, 9],⟨areaIndex (0,4,5),true,(31549/100000)⟩⟩, .regular ⟨.polynomial 17,[18, 12, 10],⟨areaIndex (1,4,5),true,(369797/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(369797/1000000)⟩, ⟨areaIndex (0,4,5),true,(31549/100000)⟩, ⟨areaIndex (0,3,5),true,(100413/250000)⟩,
   ⟨areaIndex (1,7,9),true,(32253/200000)⟩, ⟨areaIndex (2,7,8),true,(127719/1000000)⟩, ⟨areaIndex (1,4,9),true,(62987/125000)⟩,
   ⟨areaIndex (0,3,8),true,(183411/1000000)⟩, ⟨areaIndex (5,7,9),true,(9183/62500)⟩, ⟨areaIndex (2,5,9),true,(226807/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(114023/1000000)⟩, ⟨areaIndex (5,8,9),true,(78671/500000)⟩, ⟨areaIndex (4,5,8),true,(97249/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 43,[385, 382, 9],⟨areaIndex (2,3,4),true,(300023/1000000)⟩⟩, .regular ⟨.polynomial 44,[326, 386, 25],⟨areaIndex (2,5,7),false,(505899/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 14, 13],⟨areaIndex (2,4,5),true,(214001/500000)⟩⟩, .regular ⟨.polynomial 46,[376, 352, 13],⟨areaIndex (3,8,9),false,(112753/200000)⟩⟩,
   .regular ⟨.polynomial 19,[48, 24, 365],⟨areaIndex (3,8,9),true,(79463/250000)⟩⟩, .regular ⟨.polynomial 20,[32],⟨areaIndex (1,2,5),true,(360467/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (0,2,5),true,(31549/100000)⟩⟩, .regular ⟨.polynomial 22,[38],⟨areaIndex (3,4,5),false,(136369/500000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (2,4,5),false,(699977/1000000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(285999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[369, 21, 25, 405, 408, 19, 34],⟨areaIndex (3,7,8),true,(122213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[367, 31, 14, 401, 30, 387, 33],⟨areaIndex (4,7,8),true,(24463/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(24463/200000)⟩, ⟨areaIndex (3,7,8),true,(122213/1000000)⟩, ⟨areaIndex (2,3,4),false,(285999/500000)⟩,
   ⟨areaIndex (2,4,5),false,(699977/1000000)⟩, ⟨areaIndex (3,4,5),false,(136369/500000)⟩, ⟨areaIndex (0,2,5),true,(31549/100000)⟩,
   ⟨areaIndex (1,2,5),true,(360467/1000000)⟩, ⟨areaIndex (3,8,9),true,(79463/250000)⟩, ⟨areaIndex (3,8,9),false,(112753/200000)⟩,
   ⟨areaIndex (2,4,5),true,(214001/500000)⟩, ⟨areaIndex (2,5,7),false,(505899/1000000)⟩, ⟨areaIndex (2,3,4),true,(300023/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 21, 394, 397, 6, 403, 12],⟨areaIndex (1,5,7),true,(200957/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[338, 37, 46, 398, 4, 5],⟨areaIndex (4,5,7),false,(249479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[364, 380, 394, 396, 7, 15, 30],⟨areaIndex (0,5,7),true,(330437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[40, 379, 4, 388, 17, 0],⟨areaIndex (0,5,8),true,(126171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[41, 380, 5, 389, 407, 3],⟨areaIndex (1,5,8),true,(86859/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[366, 24, 37, 41, 47, 10, 416],⟨areaIndex (0,2,7),true,(33611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[367, 25, 38, 42, 45, 12, 410],⟨areaIndex (1,2,7),true,(175029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[368, 29, 14, 392, 344, 403],⟨areaIndex (2,3,8),false,(61747/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[369, 30, 15, 393, 398, 387],⟨areaIndex (4,5,8),true,(97253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[17, 382, 41, 10, 52, 33, 29],⟨areaIndex (2,5,7),true,(137933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[8, 386, 10, 1, 389, 29],⟨areaIndex (5,8,9),true,(157991/1000000)⟩⟩, .regular ⟨.polynomial 24,[27, 387],⟨areaIndex (2,3,5),true,(727569/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(727569/1000000)⟩, ⟨areaIndex (5,8,9),true,(157991/1000000)⟩, ⟨areaIndex (2,5,7),true,(137933/500000)⟩,
   ⟨areaIndex (4,5,8),true,(97253/1000000)⟩, ⟨areaIndex (2,3,8),false,(61747/100000)⟩, ⟨areaIndex (1,2,7),true,(175029/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(33611/200000)⟩, ⟨areaIndex (1,5,8),true,(86859/500000)⟩, ⟨areaIndex (0,5,8),true,(126171/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(330437/1000000)⟩, ⟨areaIndex (4,5,7),false,(249479/500000)⟩, ⟨areaIndex (1,5,7),true,(200957/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 54,[6, 422, 409],⟨areaIndex (0,2,3),true,(70811/200000)⟩⟩, .regular ⟨.polynomial 47,[31, 9, 398],⟨areaIndex (0,3,5),true,(201291/500000)⟩⟩,
   .regular ⟨.polynomial 25,[421, 10, 5],⟨areaIndex (0,4,5),true,(39553/125000)⟩⟩, .regular ⟨.polynomial 26,[8, 417, 412],⟨areaIndex (1,2,3),true,(361029/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[47, 11, 7],⟨areaIndex (1,4,5),true,(14799/40000)⟩⟩, .regular ⟨.polynomial 48,[354, 414, 7],⟨areaIndex (3,5,7),false,(269067/500000)⟩⟩,
   .regular ⟨.polynomial 29,[403, 19, 394],⟨areaIndex (3,5,7),true,(308213/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 19, 395],⟨areaIndex (4,5,7),true,(39071/125000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 398, 393],⟨areaIndex (4,8,9),true,(61663/200000)⟩⟩, .regular ⟨.polynomial 52,[32, 405, 385, 25, 358],⟨areaIndex (3,4,9),true,(26369/250000)⟩⟩,
   .regular ⟨.polynomial 4,[419, 406, 418, 3, 359],⟨areaIndex (3,7,9),true,(51381/500000)⟩⟩, .regular ⟨.polynomial 49,[439, 2, 430, 40, 393],⟨areaIndex (1,4,8),true,(99141/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(99141/1000000)⟩, ⟨areaIndex (3,7,9),true,(51381/500000)⟩, ⟨areaIndex (3,4,9),true,(26369/250000)⟩,
   ⟨areaIndex (4,8,9),true,(61663/200000)⟩, ⟨areaIndex (4,5,7),true,(39071/125000)⟩, ⟨areaIndex (3,5,7),true,(308213/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(269067/500000)⟩, ⟨areaIndex (1,4,5),true,(14799/40000)⟩, ⟨areaIndex (1,2,3),true,(361029/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(39553/125000)⟩, ⟨areaIndex (0,3,5),true,(201291/500000)⟩, ⟨areaIndex (0,2,3),true,(70811/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 32,[436, 414, 9, 35, 27],⟨areaIndex (0,3,4),true,(7377/40000)⟩⟩, .regular ⟨.polynomial 33,[437, 4, 432, 418, 395],⟨areaIndex (2,4,8),true,(158147/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[31, 405, 11, 46, 29],⟨areaIndex (0,5,9),true,(415323/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 403, 24, 412, 9],⟨areaIndex (0,5,8),true,(126679/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[34, 407, 11, 48, 31],⟨areaIndex (1,5,9),true,(119317/250000)⟩⟩, .regular ⟨.polynomial 7,[432, 405, 28, 414, 11],⟨areaIndex (1,5,8),true,(174197/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 406, 20, 415, 12],⟨areaIndex (2,5,8),true,(173413/1000000)⟩⟩, .regular ⟨.polynomial 37,[421, 20, 416, 410, 392],⟨areaIndex (4,5,8),true,(97327/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 51, 411, 408, 30],⟨areaIndex (5,8,9),true,(158013/1000000)⟩⟩, .regular ⟨.polynomial 39,[430, 13, 427, 14, 43],⟨areaIndex (3,4,7),true,(57059/500000)⟩⟩,
   .regular ⟨.polynomial 9,[438, 413, 5, 427, 401],⟨areaIndex (2,5,9),true,(56877/250000)⟩⟩, .regular ⟨.polynomial 51,[411, 431, 408, 23, 2, 432, 27],⟨areaIndex (5,7,9),true,(36847/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(36847/250000)⟩, ⟨areaIndex (2,5,9),true,(56877/250000)⟩, ⟨areaIndex (3,4,7),true,(57059/500000)⟩,
   ⟨areaIndex (5,8,9),true,(158013/1000000)⟩, ⟨areaIndex (4,5,8),true,(97327/1000000)⟩, ⟨areaIndex (2,5,8),true,(173413/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(174197/1000000)⟩, ⟨areaIndex (1,5,9),true,(119317/250000)⟩, ⟨areaIndex (0,5,8),true,(126679/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(415323/1000000)⟩, ⟨areaIndex (2,4,8),true,(158147/1000000)⟩, ⟨areaIndex (0,3,4),true,(7377/40000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 40,[11, 5, 424, 41, 443, 24, 39],⟨areaIndex (0,3,8),true,(11517/62500)⟩⟩, .regular ⟨.polynomial 41,[21, 416, 440, 430, 43, 15, 374],⟨areaIndex (1,4,9),true,(31537/62500)⟩⟩,
   .regular ⟨.polynomial 13,[26, 411, 3, 39, 434, 414, 399],⟨areaIndex (2,7,8),true,(127891/1000000)⟩⟩, .regular ⟨.polynomial 14,[23, 3, 442, 431, 45, 16, 376],⟨areaIndex (1,7,9),true,(3233/20000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 12, 425],⟨areaIndex (0,3,5),true,(403951/1000000)⟩⟩, .regular ⟨.polynomial 42,[448, 13, 9],⟨areaIndex (0,4,5),true,(158503/500000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 12, 10],⟨areaIndex (1,4,5),true,(74133/200000)⟩⟩, .regular ⟨.polynomial 43,[440, 437, 9],⟨areaIndex (2,3,4),true,(150059/500000)⟩⟩,
   .regular ⟨.polynomial 44,[381, 441, 25],⟨areaIndex (2,5,7),false,(505787/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 14, 13],⟨areaIndex (2,4,5),true,(428887/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[431, 407, 13],⟨areaIndex (3,8,9),false,(281547/500000)⟩⟩, .regular ⟨.polynomial 19,[48, 24, 420],⟨areaIndex (3,8,9),true,(12719/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(12719/40000)⟩, ⟨areaIndex (3,8,9),false,(281547/500000)⟩, ⟨areaIndex (2,4,5),true,(428887/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(505787/1000000)⟩, ⟨areaIndex (2,3,4),true,(150059/500000)⟩, ⟨areaIndex (1,4,5),true,(74133/200000)⟩,
   ⟨areaIndex (0,4,5),true,(158503/500000)⟩, ⟨areaIndex (0,3,5),true,(403951/1000000)⟩, ⟨areaIndex (1,7,9),true,(3233/20000)⟩,
   ⟨areaIndex (2,7,8),true,(127891/1000000)⟩, ⟨areaIndex (1,4,9),true,(31537/62500)⟩, ⟨areaIndex (0,3,8),true,(11517/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 20,[32],⟨areaIndex (1,2,5),true,(361029/1000000)⟩⟩, .regular ⟨.polynomial 21,[7],⟨areaIndex (0,2,5),true,(158503/500000)⟩⟩,
   .regular ⟨.polynomial 22,[38],⟨areaIndex (3,4,5),false,(272431/1000000)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (2,4,5),false,(349941/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(571113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[424, 21, 25, 460, 463, 19, 34],⟨areaIndex (3,7,8),true,(122281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[422, 31, 14, 456, 30, 442, 33],⟨areaIndex (4,7,8),true,(61171/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 21, 449, 452, 6, 458, 12],⟨areaIndex (1,5,7),true,(402499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[393, 37, 46, 453, 4, 5],⟨areaIndex (4,5,7),false,(498109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[419, 435, 449, 451, 7, 15, 30],⟨areaIndex (0,5,7),true,(83077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[40, 434, 4, 443, 17, 0],⟨areaIndex (0,5,8),true,(127239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[41, 435, 5, 444, 462, 3],⟨areaIndex (1,5,8),true,(87149/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(87149/500000)⟩, ⟨areaIndex (0,5,8),true,(127239/1000000)⟩, ⟨areaIndex (0,5,7),true,(83077/250000)⟩,
   ⟨areaIndex (4,5,7),false,(498109/1000000)⟩, ⟨areaIndex (1,5,7),true,(402499/1000000)⟩, ⟨areaIndex (4,7,8),true,(61171/500000)⟩,
   ⟨areaIndex (3,7,8),true,(122281/1000000)⟩, ⟨areaIndex (2,3,4),false,(571113/1000000)⟩, ⟨areaIndex (2,4,5),false,(349941/500000)⟩,
   ⟨areaIndex (3,4,5),false,(272431/1000000)⟩, ⟨areaIndex (0,2,5),true,(158503/500000)⟩, ⟨areaIndex (1,2,5),true,(361029/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[421, 24, 37, 41, 47, 10, 471],⟨areaIndex (0,2,7),true,(168537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[422, 25, 38, 42, 45, 12, 465],⟨areaIndex (1,2,7),true,(175357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[423, 29, 14, 447, 399, 458],⟨areaIndex (2,3,8),false,(308361/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[424, 30, 15, 448, 453, 442],⟨areaIndex (4,5,8),true,(9733/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[17, 437, 41, 10, 52, 33, 29],⟨areaIndex (2,5,7),true,(69171/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[8, 441, 10, 1, 444, 29],⟨areaIndex (5,8,9),true,(158373/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[27, 442],⟨areaIndex (2,3,5),true,(727741/1000000)⟩⟩, .regular ⟨.polynomial 54,[6, 477, 464],⟨areaIndex (0,2,3),true,(354537/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[31, 9, 453],⟨areaIndex (0,3,5),true,(404511/1000000)⟩⟩, .regular ⟨.polynomial 25,[476, 10, 5],⟨areaIndex (0,4,5),true,(317569/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 472, 467],⟨areaIndex (1,2,3),true,(361357/1000000)⟩⟩, .regular ⟨.polynomial 27,[47, 11, 7],⟨areaIndex (1,4,5),true,(370769/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(370769/1000000)⟩, ⟨areaIndex (1,2,3),true,(361357/1000000)⟩, ⟨areaIndex (0,4,5),true,(317569/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(404511/1000000)⟩, ⟨areaIndex (0,2,3),true,(354537/1000000)⟩, ⟨areaIndex (2,3,5),true,(727741/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(158373/1000000)⟩, ⟨areaIndex (2,5,7),true,(69171/250000)⟩, ⟨areaIndex (4,5,8),true,(9733/100000)⟩,
   ⟨areaIndex (2,3,8),false,(308361/500000)⟩, ⟨areaIndex (1,2,7),true,(175357/1000000)⟩, ⟨areaIndex (0,2,7),true,(168537/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 48,[409, 469, 7],⟨areaIndex (3,5,7),false,(134329/250000)⟩⟩, .regular ⟨.polynomial 29,[458, 19, 449],⟨areaIndex (3,5,7),true,(308281/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 19, 450],⟨areaIndex (4,5,7),true,(9771/31250)⟩⟩, .regular ⟨.polynomial 31,[20, 453, 448],⟨areaIndex (4,8,9),true,(154171/500000)⟩⟩,
   .regular ⟨.polynomial 52,[32, 460, 440, 25, 413],⟨areaIndex (3,4,9),true,(13211/125000)⟩⟩, .regular ⟨.polynomial 4,[474, 461, 473, 3, 414],⟨areaIndex (3,7,9),true,(102769/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[494, 2, 485, 40, 448],⟨areaIndex (1,4,8),true,(99219/1000000)⟩⟩, .regular ⟨.polynomial 32,[491, 469, 9, 35, 27],⟨areaIndex (0,3,4),true,(23123/125000)⟩⟩,
   .regular ⟨.polynomial 33,[492, 4, 487, 473, 450],⟨areaIndex (2,4,8),true,(79079/500000)⟩⟩, .regular ⟨.polynomial 53,[31, 460, 11, 46, 29],⟨areaIndex (0,5,9),true,(104393/250000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 458, 24, 467, 9],⟨areaIndex (0,5,8),true,(12753/100000)⟩⟩, .regular ⟨.polynomial 35,[34, 462, 11, 48, 31],⟨areaIndex (1,5,9),true,(478519/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(478519/1000000)⟩, ⟨areaIndex (0,5,8),true,(12753/100000)⟩, ⟨areaIndex (0,5,9),true,(104393/250000)⟩,
   ⟨areaIndex (2,4,8),true,(79079/500000)⟩, ⟨areaIndex (0,3,4),true,(23123/125000)⟩, ⟨areaIndex (1,4,8),true,(99219/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(102769/1000000)⟩, ⟨areaIndex (3,4,9),true,(13211/125000)⟩, ⟨areaIndex (4,8,9),true,(154171/500000)⟩,
   ⟨areaIndex (4,5,7),true,(9771/31250)⟩, ⟨areaIndex (3,5,7),true,(308281/1000000)⟩, ⟨areaIndex (3,5,7),false,(134329/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 7,[487, 460, 28, 469, 11],⟨areaIndex (1,5,8),true,(43641/250000)⟩⟩, .regular ⟨.polynomial 36,[18, 461, 20, 470, 12],⟨areaIndex (2,5,8),true,(21731/125000)⟩⟩,
   .regular ⟨.polynomial 37,[476, 20, 471, 465, 447],⟨areaIndex (4,5,8),true,(97371/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 51, 466, 463, 30],⟨areaIndex (5,8,9),true,(31677/200000)⟩⟩,
   .regular ⟨.polynomial 39,[485, 13, 482, 14, 43],⟨areaIndex (3,4,7),true,(4567/40000)⟩⟩, .regular ⟨.polynomial 9,[493, 468, 5, 482, 456],⟨areaIndex (2,5,9),true,(22791/100000)⟩⟩,
   .regular ⟨.polynomial 51,[466, 486, 463, 23, 2, 487, 27],⟨areaIndex (5,7,9),true,(147649/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 5, 479, 41, 498, 24, 39],⟨areaIndex (0,3,8),true,(92387/500000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 471, 495, 485, 43, 15, 429],⟨areaIndex (1,4,9),true,(504993/1000000)⟩⟩, .regular ⟨.polynomial 13,[26, 466, 3, 39, 489, 469, 454],⟨areaIndex (2,7,8),true,(12799/100000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 3, 497, 486, 45, 16, 431],⟨areaIndex (1,7,9),true,(80937/500000)⟩⟩, .regular ⟨.polynomial 16,[3, 12, 480],⟨areaIndex (0,3,5),true,(50663/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(50663/125000)⟩, ⟨areaIndex (1,7,9),true,(80937/500000)⟩, ⟨areaIndex (2,7,8),true,(12799/100000)⟩,
   ⟨areaIndex (1,4,9),true,(504993/1000000)⟩, ⟨areaIndex (0,3,8),true,(92387/500000)⟩, ⟨areaIndex (5,7,9),true,(147649/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(22791/100000)⟩, ⟨areaIndex (3,4,7),true,(4567/40000)⟩, ⟨areaIndex (5,8,9),true,(31677/200000)⟩,
   ⟨areaIndex (4,5,8),true,(97371/1000000)⟩, ⟨areaIndex (2,5,8),true,(21731/125000)⟩, ⟨areaIndex (1,5,8),true,(43641/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 42,[503, 13, 9],⟨areaIndex (0,4,5),true,(317901/1000000)⟩⟩, .regular ⟨.polynomial 17,[18, 12, 10],⟨areaIndex (1,4,5),true,(185577/500000)⟩⟩,
   .regular ⟨.polynomial 43,[495, 492, 9],⟨areaIndex (2,3,4),true,(12007/40000)⟩⟩, .regular ⟨.polynomial 44,[436, 496, 25],⟨areaIndex (2,5,7),false,(505719/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 14, 13],⟨areaIndex (2,4,5),true,(429377/1000000)⟩⟩, .regular ⟨.polynomial 46,[486, 462, 13],⟨areaIndex (3,8,9),false,(281361/500000)⟩⟩,
   .regular ⟨.polynomial 19,[48, 24, 475],⟨areaIndex (3,8,9),true,(6361/20000)⟩⟩, .regular ⟨.polynomial 20,[32],⟨areaIndex (1,2,5),true,(361357/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (0,2,5),true,(317901/1000000)⟩⟩, .regular ⟨.polynomial 22,[38],⟨areaIndex (3,4,5),false,(272259/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (2,4,5),false,(27993/40000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(570623/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(570623/1000000)⟩, ⟨areaIndex (2,4,5),false,(27993/40000)⟩, ⟨areaIndex (3,4,5),false,(272259/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(317901/1000000)⟩, ⟨areaIndex (1,2,5),true,(361357/1000000)⟩, ⟨areaIndex (3,8,9),true,(6361/20000)⟩,
   ⟨areaIndex (3,8,9),false,(281361/500000)⟩, ⟨areaIndex (2,4,5),true,(429377/1000000)⟩, ⟨areaIndex (2,5,7),false,(505719/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(12007/40000)⟩, ⟨areaIndex (1,4,5),true,(185577/500000)⟩, ⟨areaIndex (0,4,5),true,(317901/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[479, 21, 25, 515, 518, 19, 34],⟨areaIndex (3,7,8),true,(61161/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[477, 31, 14, 511, 30, 497, 33],⟨areaIndex (4,7,8),true,(122357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 21, 504, 507, 6, 513, 12],⟨areaIndex (1,5,7),true,(80567/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[448, 37, 46, 508, 4, 5],⟨areaIndex (4,5,7),false,(248819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[474, 490, 504, 506, 7, 15, 30],⟨areaIndex (0,5,7),true,(333413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[40, 489, 4, 498, 17, 0],⟨areaIndex (0,5,8),true,(63929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[41, 490, 5, 499, 517, 3],⟨areaIndex (1,5,8),true,(87311/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[42, 491, 6, 500, 16, 8, 509],⟨areaIndex (2,4,8),false,(389519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[477, 25, 38, 42, 48, 11, 527],⟨areaIndex (0,2,7),true,(168823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[478, 26, 39, 43, 46, 13, 521],⟨areaIndex (1,2,7),true,(87773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[479, 30, 15, 503, 455, 514],⟨areaIndex (2,3,8),false,(154077/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[480, 31, 16, 504, 509, 498],⟨areaIndex (4,5,8),true,(24343/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(24343/250000)⟩, ⟨areaIndex (2,3,8),false,(154077/250000)⟩, ⟨areaIndex (1,2,7),true,(87773/500000)⟩,
   ⟨areaIndex (0,2,7),true,(168823/1000000)⟩, ⟨areaIndex (2,4,8),false,(389519/1000000)⟩, ⟨areaIndex (1,5,8),true,(87311/500000)⟩,
   ⟨areaIndex (0,5,8),true,(63929/500000)⟩, ⟨areaIndex (0,5,7),true,(333413/1000000)⟩, ⟨areaIndex (4,5,7),false,(248819/500000)⟩,
   ⟨areaIndex (1,5,7),true,(80567/200000)⟩, ⟨areaIndex (4,7,8),true,(122357/1000000)⟩, ⟨areaIndex (3,7,8),true,(61161/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[18, 493, 42, 11, 53, 34, 30],⟨areaIndex (2,5,7),true,(13857/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[9, 497, 11, 1, 533, 16, 4],⟨areaIndex (0,2,8),true,(242569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[10, 498, 12, 2, 501, 31],⟨areaIndex (5,8,9),true,(79293/500000)⟩⟩, .regular ⟨.polynomial 24,[29, 499],⟨areaIndex (2,3,5),true,(4549/6250)⟩⟩,
   .regular ⟨.polynomial 54,[7, 534, 521],⟨areaIndex (0,2,3),true,(354823/1000000)⟩⟩, .regular ⟨.polynomial 47,[33, 11, 510],⟨areaIndex (0,3,5),true,(6338/15625)⟩⟩,
   .regular ⟨.polynomial 25,[533, 12, 6],⟨areaIndex (0,4,5),true,(31823/100000)⟩⟩, .regular ⟨.polynomial 26,[9, 529, 524],⟨areaIndex (1,2,3),true,(180773/500000)⟩⟩,
   .regular ⟨.polynomial 27,[49, 13, 8],⟨areaIndex (1,4,5),true,(371213/1000000)⟩⟩, .regular ⟨.polynomial 48,[466, 526, 8],⟨areaIndex (3,5,7),false,(26843/50000)⟩⟩,
   .regular ⟨.polynomial 29,[515, 21, 506],⟨areaIndex (3,5,7),true,(154161/500000)⟩⟩, .regular ⟨.polynomial 30,[11, 21, 507],⟨areaIndex (4,5,7),true,(312729/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(312729/1000000)⟩, ⟨areaIndex (3,5,7),true,(154161/500000)⟩, ⟨areaIndex (3,5,7),false,(26843/50000)⟩,
   ⟨areaIndex (1,4,5),true,(371213/1000000)⟩, ⟨areaIndex (1,2,3),true,(180773/500000)⟩, ⟨areaIndex (0,4,5),true,(31823/100000)⟩,
   ⟨areaIndex (0,3,5),true,(6338/15625)⟩, ⟨areaIndex (0,2,3),true,(354823/1000000)⟩, ⟨areaIndex (2,3,5),true,(4549/6250)⟩,
   ⟨areaIndex (5,8,9),true,(79293/500000)⟩, ⟨areaIndex (0,2,8),true,(242569/1000000)⟩, ⟨areaIndex (2,5,7),true,(13857/50000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 31,[22, 510, 505],⟨areaIndex (4,8,9),true,(308357/1000000)⟩⟩, .regular ⟨.polynomial 4,[530, 517, 529, 2, 470],⟨areaIndex (3,7,9),true,(102773/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[550, 1, 541, 41, 504],⟨areaIndex (1,4,8),true,(1551/15625)⟩⟩, .regular ⟨.polynomial 32,[547, 525, 8, 36, 28],⟨areaIndex (0,3,4),true,(46327/250000)⟩⟩,
   .regular ⟨.polynomial 33,[548, 3, 543, 529, 506],⟨areaIndex (2,4,8),true,(31633/200000)⟩⟩, .regular ⟨.polynomial 53,[32, 516, 10, 47, 30],⟨areaIndex (0,5,9),true,(418891/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 514, 25, 523, 8],⟨areaIndex (0,5,8),true,(16003/125000)⟩⟩, .regular ⟨.polynomial 35,[35, 518, 10, 49, 32],⟨areaIndex (1,5,9),true,(479241/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[543, 516, 29, 525, 10],⟨areaIndex (1,5,8),true,(17477/100000)⟩⟩, .regular ⟨.polynomial 36,[17, 517, 20, 526, 11],⟨areaIndex (2,5,8),true,(43523/250000)⟩⟩,
   .regular ⟨.polynomial 37,[532, 19, 527, 521, 503],⟨areaIndex (4,5,8),true,(19479/200000)⟩⟩, .regular ⟨.polynomial 38,[0, 52, 522, 519, 31],⟨areaIndex (5,8,9),true,(158593/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(158593/1000000)⟩, ⟨areaIndex (4,5,8),true,(19479/200000)⟩, ⟨areaIndex (2,5,8),true,(43523/250000)⟩,
   ⟨areaIndex (1,5,8),true,(17477/100000)⟩, ⟨areaIndex (1,5,9),true,(479241/1000000)⟩, ⟨areaIndex (0,5,8),true,(16003/125000)⟩,
   ⟨areaIndex (0,5,9),true,(418891/1000000)⟩, ⟨areaIndex (2,4,8),true,(31633/200000)⟩, ⟨areaIndex (0,3,4),true,(46327/250000)⟩,
   ⟨areaIndex (1,4,8),true,(1551/15625)⟩, ⟨areaIndex (3,7,9),true,(102773/1000000)⟩, ⟨areaIndex (4,8,9),true,(308357/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 39,[541, 12, 538, 13, 44],⟨areaIndex (3,4,7),true,(114209/1000000)⟩⟩, .regular ⟨.polynomial 9,[549, 524, 5, 538, 512],⟨areaIndex (2,5,9),true,(228141/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[525, 24, 0, 553, 539, 7, 39],⟨areaIndex (0,8,9),true,(321907/1000000)⟩⟩, .regular ⟨.polynomial 51,[523, 543, 520, 23, 3, 544, 28],⟨areaIndex (5,7,9),true,(29559/200000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 6, 536, 43, 555, 24, 41],⟨areaIndex (0,3,8),true,(185067/1000000)⟩⟩, .regular ⟨.polynomial 56,[561, 522, 556, 541, 27, 527, 33],⟨areaIndex (0,7,9),true,(83907/500000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 2, 553, 542, 46, 16, 487],⟨areaIndex (1,7,9),true,(81001/500000)⟩⟩, .regular ⟨.polynomial 16,[2, 12, 536],⟨areaIndex (0,3,5),true,(406091/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[559, 13, 9],⟨areaIndex (0,4,5),true,(318419/1000000)⟩⟩, .regular ⟨.polynomial 17,[18, 12, 10],⟨areaIndex (1,4,5),true,(371429/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[551, 548, 9],⟨areaIndex (2,3,4),true,(300209/1000000)⟩⟩, .regular ⟨.polynomial 45,[18, 13, 12],⟨areaIndex (2,4,5),true,(107413/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(107413/250000)⟩, ⟨areaIndex (2,3,4),true,(300209/1000000)⟩, ⟨areaIndex (1,4,5),true,(371429/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(318419/1000000)⟩, ⟨areaIndex (0,3,5),true,(406091/1000000)⟩, ⟨areaIndex (1,7,9),true,(81001/500000)⟩,
   ⟨areaIndex (0,7,9),true,(83907/500000)⟩, ⟨areaIndex (0,3,8),true,(185067/1000000)⟩, ⟨areaIndex (5,7,9),true,(29559/200000)⟩,
   ⟨areaIndex (0,8,9),true,(321907/1000000)⟩, ⟨areaIndex (2,5,9),true,(228141/1000000)⟩, ⟨areaIndex (3,4,7),true,(114209/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 19,[47, 22, 529],⟨areaIndex (3,8,9),true,(63619/200000)⟩⟩, .regular ⟨.polynomial 57,[14, 47, 533],⟨areaIndex (4,5,7),true,(19547/62500)⟩⟩,
   .regular ⟨.polynomial 20,[30],⟨areaIndex (1,2,5),true,(180773/500000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(318419/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[36],⟨areaIndex (3,4,5),false,(1701/6250)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (2,4,5),false,(699791/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(142587/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[534, 20, 24, 570, 38, 8, 39],⟨areaIndex (2,3,8),true,(89599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[535, 21, 25, 571, 574, 19, 33],⟨areaIndex (3,7,8),true,(61173/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[533, 31, 14, 567, 30, 553, 32],⟨areaIndex (4,7,8),true,(61183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 21, 560, 563, 7, 569, 12],⟨areaIndex (1,5,7),true,(403027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[504, 36, 46, 564, 5, 6],⟨areaIndex (4,5,7),false,(124343/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(124343/250000)⟩, ⟨areaIndex (1,5,7),true,(403027/1000000)⟩, ⟨areaIndex (4,7,8),true,(61183/500000)⟩,
   ⟨areaIndex (3,7,8),true,(61173/500000)⟩, ⟨areaIndex (2,3,8),true,(89599/250000)⟩, ⟨areaIndex (2,3,4),false,(142587/250000)⟩,
   ⟨areaIndex (2,4,5),false,(699791/1000000)⟩, ⟨areaIndex (3,4,5),false,(1701/6250)⟩, ⟨areaIndex (0,2,5),true,(318419/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(180773/500000)⟩, ⟨areaIndex (4,5,7),true,(19547/62500)⟩, ⟨areaIndex (3,8,9),true,(63619/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[530, 546, 560, 562, 8, 15, 30],⟨areaIndex (0,5,7),true,(41757/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[39, 545, 4, 554, 17, 0],⟨areaIndex (0,5,8),true,(25643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[40, 546, 5, 555, 573, 3],⟨areaIndex (1,5,8),true,(174803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[41, 547, 6, 556, 16, 9, 565],⟨areaIndex (2,4,8),false,(389227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[533, 24, 38, 41, 44, 13, 576],⟨areaIndex (1,2,7),true,(175653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[534, 29, 16, 558, 563, 552],⟨areaIndex (4,5,8),true,(24349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[6, 550, 8, 0, 553, 26],⟨areaIndex (5,8,9),true,(158707/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(158707/1000000)⟩, ⟨areaIndex (4,5,8),true,(24349/250000)⟩, ⟨areaIndex (1,2,7),true,(175653/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(389227/1000000)⟩, ⟨areaIndex (1,5,8),true,(174803/1000000)⟩, ⟨areaIndex (0,5,8),true,(25643/200000)⟩,
   ⟨areaIndex (0,5,7),true,(41757/125000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(318419/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(318419/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(41757/125000)⟩,
   ⟨areaIndex (0,5,8),true,(25643/200000)⟩, ⟨areaIndex (0,5,9),true,(418891/1000000)⟩, ⟨areaIndex (0,7,9),true,(83907/500000)⟩,
   ⟨areaIndex (0,8,9),true,(321907/1000000)⟩, ⟨areaIndex (1,2,3),true,(180773/500000)⟩, ⟨areaIndex (1,2,7),true,(175653/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(174803/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(300209/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(89599/250000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(389227/1000000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,7),true,(154161/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,7,9),true,(102773/1000000)⟩, ⟨areaIndex (3,8,9),true,(63619/200000)⟩, ⟨areaIndex (4,5,7),true,(19547/62500)⟩,
   ⟨areaIndex (4,5,8),true,(24349/250000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,8,9),true,(308357/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(29559/200000)⟩, ⟨areaIndex (5,8,9),true,(158707/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmmppStage0
