module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmppmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmmmmStage0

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
   Bracket.fact (3,5,8) false, Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (3,4,5),false,(393939/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(440437590681/500000000000)⟩, ⟨areaIndex (2,3,4),false,(133648143/200000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(880419/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,4),false,(766243704639/1000000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(774889337403/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(90751772349/125000000000)⟩, ⟨areaIndex (0,1,3),false,(193301467817/250000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(58661634611/250000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(36730133803/100000000000)⟩,
   ⟨areaIndex (0,2,3),true,(175583661359/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (141146929887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (880419/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (766243704639/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (90751772349/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (58661634611/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 3 4 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 2 4 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 0 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 9 1 2 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 0 2 3 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 9 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (4,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (4,5,9) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 8 2 3 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 9 0 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((1),[(2,4,5),(4,5,7)]), ((-1023/1000),[(2,4,5)]), ((-1023/1000),[(2,5,7)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation41 : Relation := .fan (0,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 4 8 0 1 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 8 0 3 5 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (3,4,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 3 7 1 2 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (3,4,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 3 2 4 7 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 0 3 4 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 7 0 2 3 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 5 8 0 3 4 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 9 1 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,3,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (1,3,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 0 7 1 2 4 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 0 7 2 3 4 5

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 1 7 2 3 4 5

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 1 9 0 2 4 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 5 1 3 4 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 3 7 0 1 4 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 4 7 1 2 3 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,2,3,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,3,4,7)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (2,3,5,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def terms74 : SignedPoly := [((1),[(0,7,9),(2,7,9)]), ((1023/1000),[(0,7,9)]), ((1023/1000),[(0,2,7)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation75 : Relation := .fan (3,5,9) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 0 3 2 4 7 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 3 7 0 2 4 5

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 3 7 0 4 5 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 5 7 0 2 4 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (2,3,5,7)

def clause88 : Clause := [(relation88.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   clause74_holds S hs,
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 24, 20],⟨areaIndex (3,4,8),false,(207939/1000000)⟩⟩, .regular ⟨.polynomial 1,[54, 40, 51, 42, 17],⟨areaIndex (1,2,5),true,(106453/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 33, 42, 35, 12],⟨areaIndex (2,5,9),true,(2387/25000)⟩⟩, .regular ⟨.polynomial 3,[42, 35, 41, 36, 13],⟨areaIndex (3,5,7),true,(162431/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 31, 47, 38, 7],⟨areaIndex (0,3,4),true,(204703/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 32, 48, 44, 11],⟨areaIndex (0,3,5),true,(27691/125000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 26, 49, 30, 8],⟨areaIndex (0,5,8),true,(118163/1000000)⟩⟩, .regular ⟨.polynomial 7,[46, 27, 44, 31, 9],⟨areaIndex (1,5,8),true,(104471/500000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 28, 38, 32, 10],⟨areaIndex (2,5,8),true,(27239/125000)⟩⟩, .regular ⟨.polynomial 9,[33, 26, 31, 29, 8],⟨areaIndex (5,8,9),true,(1331/8000)⟩⟩,
   .regular ⟨.polynomial 10,[31, 41, 28, 43, 29, 42, 14],⟨areaIndex (5,7,9),true,(40501/250000)⟩⟩, .regular ⟨.polynomial 11,[29, 44, 39, 38, 40, 7, 11],⟨areaIndex (2,4,7),true,(5983/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(5983/50000)⟩, ⟨areaIndex (5,7,9),true,(40501/250000)⟩, ⟨areaIndex (5,8,9),true,(1331/8000)⟩,
   ⟨areaIndex (2,5,8),true,(27239/125000)⟩, ⟨areaIndex (1,5,8),true,(104471/500000)⟩, ⟨areaIndex (0,5,8),true,(118163/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(27691/125000)⟩, ⟨areaIndex (0,3,4),true,(204703/1000000)⟩, ⟨areaIndex (3,5,7),true,(162431/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(2387/25000)⟩, ⟨areaIndex (1,2,5),true,(106453/1000000)⟩, ⟨areaIndex (3,4,8),false,(207939/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 32, 45, 54, 58, 37, 26],⟨areaIndex (2,4,8),true,(27743/250000)⟩⟩, .regular ⟨.polynomial 13,[54, 2, 45, 48, 51, 10, 13],⟨areaIndex (1,2,7),true,(5827/62500)⟩⟩,
   .regular ⟨.polynomial 14,[62, 32, 9, 42, 61, 37, 18],⟨areaIndex (0,7,9),true,(128479/1000000)⟩⟩, .regular ⟨.polynomial 15,[42, 43, 45, 38, 48, 33, 19],⟨areaIndex (5,7,9),true,(167291/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[58, 9, 36],⟨areaIndex (0,4,5),true,(304163/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 55, 49],⟨areaIndex (1,2,3),true,(4363/15625)⟩⟩,
   .regular ⟨.polynomial 18,[54, 10, 38],⟨areaIndex (1,4,5),true,(197471/500000)⟩⟩, .regular ⟨.polynomial 19,[51, 7, 45],⟨areaIndex (2,3,4),true,(15283/50000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 11, 40],⟨areaIndex (2,4,5),true,(105471/250000)⟩⟩, .regular ⟨.polynomial 21,[17, 44, 5],⟨areaIndex (3,5,9),true,(211361/500000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 39, 12],⟨areaIndex (4,5,9),true,(2819/8000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(4363/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(4363/15625)⟩, ⟨areaIndex (4,5,9),true,(2819/8000)⟩, ⟨areaIndex (3,5,9),true,(211361/500000)⟩,
   ⟨areaIndex (2,4,5),true,(105471/250000)⟩, ⟨areaIndex (2,3,4),true,(15283/50000)⟩, ⟨areaIndex (1,4,5),true,(197471/500000)⟩,
   ⟨areaIndex (1,2,3),true,(4363/15625)⟩, ⟨areaIndex (0,4,5),true,(304163/1000000)⟩, ⟨areaIndex (5,7,9),true,(167291/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(128479/1000000)⟩, ⟨areaIndex (1,2,7),true,(5827/62500)⟩, ⟨areaIndex (2,4,8),true,(27743/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[7],⟨areaIndex (0,2,5),true,(304163/1000000)⟩⟩, .regular ⟨.polynomial 25,[52],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(34717/50000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(144529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[41, 51, 13, 72, 81, 10, 68],⟨areaIndex (1,2,7),true,(123397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[41, 49, 22, 71, 73, 55, 25],⟨areaIndex (3,7,8),true,(25333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[42, 50, 23, 72, 15, 48, 14],⟨areaIndex (7,8,9),true,(53087/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[41, 63, 69, 2, 12, 10, 58],⟨areaIndex (4,5,7),true,(78421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 58, 20, 64, 65, 11],⟨areaIndex (2,5,7),true,(193311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 59, 21, 65, 6, 35],⟨areaIndex (4,5,7),false,(260233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[8, 30, 1, 66, 8],⟨areaIndex (2,5,7),false,(465569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[9, 31, 2, 67, 15, 62],⟨areaIndex (3,4,7),true,(6553/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(6553/62500)⟩, ⟨areaIndex (2,5,7),false,(465569/1000000)⟩, ⟨areaIndex (4,5,7),false,(260233/500000)⟩,
   ⟨areaIndex (2,5,7),true,(193311/1000000)⟩, ⟨areaIndex (4,5,7),true,(78421/250000)⟩, ⟨areaIndex (7,8,9),true,(53087/500000)⟩,
   ⟨areaIndex (3,7,8),true,(25333/250000)⟩, ⟨areaIndex (1,2,7),true,(123397/1000000)⟩, ⟨areaIndex (2,3,4),false,(144529/250000)⟩,
   ⟨areaIndex (2,4,5),false,(34717/50000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(304163/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[38, 56, 60, 61, 88, 87, 86],⟨areaIndex (0,1,8),true,(120449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[39, 57, 61, 62, 85, 84, 12],⟨areaIndex (0,2,8),true,(66033/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[40, 58, 62, 63, 77, 19],⟨areaIndex (1,5,8),true,(236313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[41, 59, 63, 64, 19, 12],⟨areaIndex (2,4,8),false,(147173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[42, 60, 64, 65, 73, 19],⟨areaIndex (2,5,8),true,(121337/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[43, 61, 65, 66, 42, 41],⟨areaIndex (3,8,9),false,(56301/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[44, 62, 66, 67, 20, 19],⟨areaIndex (5,8,9),true,(91491/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[43, 27, 66, 39, 25, 19, 83],⟨areaIndex (1,2,7),true,(152543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[2, 13, 67, 14, 92, 6, 89],⟨areaIndex (0,2,7),true,(180861/1000000)⟩⟩, .regular ⟨.polynomial 27,[0, 89, 77],⟨areaIndex (0,2,3),true,(366861/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 84, 78],⟨areaIndex (1,2,3),true,(338543/1000000)⟩⟩, .regular ⟨.polynomial 29,[83, 8, 67],⟨areaIndex (1,4,5),true,(422313/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(422313/1000000)⟩, ⟨areaIndex (1,2,3),true,(338543/1000000)⟩, ⟨areaIndex (0,2,3),true,(366861/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(180861/1000000)⟩, ⟨areaIndex (1,2,7),true,(152543/1000000)⟩, ⟨areaIndex (5,8,9),true,(91491/500000)⟩,
   ⟨areaIndex (3,8,9),false,(56301/100000)⟩, ⟨areaIndex (2,5,8),true,(121337/500000)⟩, ⟨areaIndex (2,4,8),false,(147173/500000)⟩,
   ⟨areaIndex (1,5,8),true,(236313/1000000)⟩, ⟨areaIndex (0,2,8),true,(66033/200000)⟩, ⟨areaIndex (0,1,8),true,(120449/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[80, 36, 12],⟨areaIndex (2,3,4),true,(79377/250000)⟩⟩, .regular ⟨.polynomial 31,[36, 8, 69],⟨areaIndex (2,4,5),true,(223323/500000)⟩⟩,
   .regular ⟨.polynomial 32,[70, 67, 7],⟨areaIndex (4,5,9),true,(184491/500000)⟩⟩, .regular ⟨.polynomial 2,[27, 82, 91, 84, 61],⟨areaIndex (2,5,9),true,(59317/500000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 80, 40, 0, 17],⟨areaIndex (2,4,9),true,(119711/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 49, 85, 80, 27],⟨areaIndex (3,4,7),true,(107517/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[93, 74, 6, 78, 56],⟨areaIndex (1,5,8),true,(9711/40000)⟩⟩, .regular ⟨.polynomial 8,[88, 75, 5, 79, 57],⟨areaIndex (2,5,8),true,(6213/25000)⟩⟩,
   .regular ⟨.polynomial 35,[80, 5, 34, 76, 58],⟨areaIndex (5,8,9),true,(186903/1000000)⟩⟩, .regular ⟨.polynomial 36,[19, 77, 99, 1, 17],⟨areaIndex (0,5,8),true,(91419/500000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 89, 76, 91, 7, 90, 30],⟨areaIndex (5,7,9),true,(103657/500000)⟩⟩, .regular ⟨.polynomial 11,[77, 92, 87, 86, 6, 55, 59],⟨areaIndex (2,4,7),true,(12499/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(12499/100000)⟩, ⟨areaIndex (5,7,9),true,(103657/500000)⟩, ⟨areaIndex (0,5,8),true,(91419/500000)⟩,
   ⟨areaIndex (5,8,9),true,(186903/1000000)⟩, ⟨areaIndex (2,5,8),true,(6213/25000)⟩, ⟨areaIndex (1,5,8),true,(9711/40000)⟩,
   ⟨areaIndex (3,4,7),true,(107517/1000000)⟩, ⟨areaIndex (2,4,9),true,(119711/1000000)⟩, ⟨areaIndex (2,5,9),true,(59317/500000)⟩,
   ⟨areaIndex (4,5,9),true,(184491/500000)⟩, ⟨areaIndex (2,4,5),true,(223323/500000)⟩, ⟨areaIndex (2,3,4),true,(79377/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[14, 80, 93, 102, 35, 85, 20],⟨areaIndex (0,3,5),true,(807/2000)⟩⟩, .regular ⟨.polynomial 12,[15, 81, 94, 103, 36, 86, 75],⟨areaIndex (2,4,8),true,(134943/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[40, 0, 10, 87, 93, 82, 36],⟨areaIndex (4,8,9),true,(21283/200000)⟩⟩, .regular ⟨.polynomial 38,[17, 4, 2, 91, 38, 86, 37],⟨areaIndex (0,7,9),true,(39353/200000)⟩⟩,
   .regular ⟨.polynomial 15,[91, 92, 14, 87, 97, 82, 36],⟨areaIndex (5,7,9),true,(53557/250000)⟩⟩, .regular ⟨.polynomial 39,[109, 1, 88],⟨areaIndex (0,3,9),true,(76553/200000)⟩⟩,
   .regular ⟨.polynomial 16,[108, 8, 86],⟨areaIndex (0,4,5),true,(184419/500000)⟩⟩, .regular ⟨.polynomial 18,[103, 12, 87],⟨areaIndex (1,4,5),true,(17151/40000)⟩⟩,
   .regular ⟨.polynomial 19,[100, 8, 14],⟨areaIndex (2,3,4),true,(325507/1000000)⟩⟩, .regular ⟨.polynomial 20,[7, 13, 89],⟨areaIndex (2,4,5),true,(476463/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[66, 93, 5],⟨areaIndex (3,5,9),true,(469659/1000000)⟩⟩, .regular ⟨.polynomial 22,[91, 8, 14],⟨areaIndex (4,5,9),true,(193159/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(193159/500000)⟩, ⟨areaIndex (3,5,9),true,(469659/1000000)⟩, ⟨areaIndex (2,4,5),true,(476463/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(325507/1000000)⟩, ⟨areaIndex (1,4,5),true,(17151/40000)⟩, ⟨areaIndex (0,4,5),true,(184419/500000)⟩,
   ⟨areaIndex (0,3,9),true,(76553/200000)⟩, ⟨areaIndex (5,7,9),true,(53557/250000)⟩, ⟨areaIndex (0,7,9),true,(39353/200000)⟩,
   ⟨areaIndex (4,8,9),true,(21283/200000)⟩, ⟨areaIndex (2,4,8),true,(134943/1000000)⟩, ⟨areaIndex (0,3,5),true,(807/2000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 40 ⟨areaIndex (2,4,5), areaIndex (4,5,7), areaIndex (2,5,7), (1023/1000)⟩ [2, 38] ⟨areaIndex (2,5,7),true,(46811/200000)⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (1,2,5),true,(338543/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (0,2,5),true,(184419/500000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(674493/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,4),false,(523537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[90, 100, 13, 121, 130, 30, 117],⟨areaIndex (1,2,7),true,(154379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[90, 98, 20, 120, 32, 9, 111],⟨areaIndex (2,3,8),true,(364141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[91, 99, 21, 121, 123, 25, 75],⟨areaIndex (3,7,8),true,(52379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[92, 100, 22, 122, 16, 98, 15],⟨areaIndex (7,8,9),true,(120003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[91, 113, 119, 3, 13, 11, 108],⟨areaIndex (4,5,7),true,(325531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 28, 22, 114, 6, 84],⟨areaIndex (4,5,7),false,(243849/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[57, 79, 10, 115, 14, 110],⟨areaIndex (3,4,7),true,(109319/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(109319/1000000)⟩, ⟨areaIndex (4,5,7),false,(243849/500000)⟩, ⟨areaIndex (4,5,7),true,(325531/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(120003/1000000)⟩, ⟨areaIndex (3,7,8),true,(52379/500000)⟩, ⟨areaIndex (2,3,8),true,(364141/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(154379/1000000)⟩, ⟨areaIndex (2,3,4),false,(523537/1000000)⟩, ⟨areaIndex (2,4,5),false,(674493/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(184419/500000)⟩, ⟨areaIndex (1,2,5),true,(338543/1000000)⟩, ⟨areaIndex (2,5,7),true,(46811/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[8, 104, 28, 22, 9, 17],⟨areaIndex (0,5,8),true,(37351/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 105, 29, 23, 9],⟨areaIndex (2,5,8),false,(8931/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[10, 106, 30, 24, 17, 113],⟨areaIndex (3,4,8),true,(100699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[89, 107, 111, 0, 41, 134, 12],⟨areaIndex (0,2,8),true,(36747/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[90, 108, 112, 1, 127, 20],⟨areaIndex (1,5,8),true,(244301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[91, 109, 113, 2, 20, 13],⟨areaIndex (2,4,8),false,(17449/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[92, 110, 114, 3, 123, 20],⟨areaIndex (2,5,8),true,(255559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[93, 111, 115, 4, 20, 19],⟨areaIndex (5,8,9),true,(50519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[92, 27, 115, 88, 45, 18, 132],⟨areaIndex (1,2,7),true,(185663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[51, 12, 116, 13, 47, 5, 138],⟨areaIndex (0,2,7),true,(19671/100000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 138, 126],⟨areaIndex (0,2,3),true,(38271/100000)⟩⟩, .regular ⟨.polynomial 41,[137, 10, 115],⟨areaIndex (0,4,5),true,(74551/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(74551/200000)⟩, ⟨areaIndex (0,2,3),true,(38271/100000)⟩, ⟨areaIndex (0,2,7),true,(19671/100000)⟩,
   ⟨areaIndex (1,2,7),true,(185663/1000000)⟩, ⟨areaIndex (5,8,9),true,(50519/250000)⟩, ⟨areaIndex (2,5,8),true,(255559/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(17449/62500)⟩, ⟨areaIndex (1,5,8),true,(244301/1000000)⟩, ⟨areaIndex (0,2,8),true,(36747/100000)⟩,
   ⟨areaIndex (3,4,8),true,(100699/1000000)⟩, ⟨areaIndex (2,5,8),false,(8931/20000)⟩, ⟨areaIndex (0,5,8),true,(37351/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[3, 134, 128],⟨areaIndex (1,2,3),true,(371663/1000000)⟩⟩, .regular ⟨.polynomial 29,[133, 8, 117],⟨areaIndex (1,4,5),true,(430301/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[130, 38, 14],⟨areaIndex (2,3,4),true,(327309/1000000)⟩⟩, .regular ⟨.polynomial 31,[37, 8, 119],⟨areaIndex (2,4,5),true,(241751/500000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 124, 120],⟨areaIndex (3,4,5),true,(286699/1000000)⟩⟩, .regular ⟨.polynomial 32,[121, 38, 9],⟨areaIndex (4,5,9),true,(401491/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 2, 27, 3, 76],⟨areaIndex (0,2,4),true,(106021/250000)⟩⟩, .regular ⟨.polynomial 2,[29, 134, 143, 136, 113],⟨areaIndex (2,5,9),true,(63291/500000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 132, 44, 0, 69],⟨areaIndex (2,4,9),true,(26113/200000)⟩⟩, .regular ⟨.polynomial 34,[6, 101, 137, 4, 79],⟨areaIndex (3,4,7),true,(55359/500000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 5, 10, 139, 30],⟨areaIndex (0,3,5),true,(245857/500000)⟩⟩, .regular ⟨.polynomial 44,[32, 36, 0, 3, 81],⟨areaIndex (0,5,9),true,(81647/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(81647/250000)⟩, ⟨areaIndex (0,3,5),true,(245857/500000)⟩, ⟨areaIndex (3,4,7),true,(55359/500000)⟩,
   ⟨areaIndex (2,4,9),true,(26113/200000)⟩, ⟨areaIndex (2,5,9),true,(63291/500000)⟩, ⟨areaIndex (0,2,4),true,(106021/250000)⟩,
   ⟨areaIndex (4,5,9),true,(401491/1000000)⟩, ⟨areaIndex (3,4,5),true,(286699/1000000)⟩, ⟨areaIndex (2,4,5),true,(241751/500000)⟩,
   ⟨areaIndex (2,3,4),true,(327309/1000000)⟩, ⟨areaIndex (1,4,5),true,(430301/1000000)⟩, ⟨areaIndex (1,2,3),true,(371663/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[147, 128, 10, 132, 110],⟨areaIndex (1,5,8),true,(244661/1000000)⟩⟩, .regular ⟨.polynomial 8,[142, 129, 9, 133, 111],⟨areaIndex (2,5,8),true,(12861/50000)⟩⟩,
   .regular ⟨.polynomial 35,[134, 8, 39, 130, 112],⟨areaIndex (5,8,9),true,(102829/500000)⟩⟩, .regular ⟨.polynomial 36,[23, 131, 153, 1, 21],⟨areaIndex (0,5,8),true,(52023/250000)⟩⟩,
   .regular ⟨.polynomial 45,[33, 132, 50, 136, 26],⟨areaIndex (3,4,8),true,(5197/50000)⟩⟩, .regular ⟨.polynomial 10,[31, 144, 131, 146, 11, 145, 36],⟨areaIndex (5,7,9),true,(118403/500000)⟩⟩,
   .regular ⟨.polynomial 11,[132, 147, 142, 13, 9, 110, 114],⟨areaIndex (2,4,7),true,(25607/200000)⟩⟩, .regular ⟨.polynomial 46,[167, 135, 154, 157, 165, 2, 129],⟨areaIndex (1,4,8),true,(93117/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[21, 136, 149, 158, 41, 3, 130],⟨areaIndex (2,4,8),true,(37009/250000)⟩⟩, .regular ⟨.polynomial 47,[46, 159, 9, 4, 51, 137, 131],⟨areaIndex (4,8,9),true,(402/3125)⟩⟩,
   .regular ⟨.polynomial 38,[23, 4, 11, 146, 43, 141, 92],⟨areaIndex (0,7,9),true,(118349/500000)⟩⟩, .regular ⟨.polynomial 15,[18, 147, 19, 142, 152, 137, 42],⟨areaIndex (5,7,9),true,(61119/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(61119/250000)⟩, ⟨areaIndex (0,7,9),true,(118349/500000)⟩, ⟨areaIndex (4,8,9),true,(402/3125)⟩,
   ⟨areaIndex (2,4,8),true,(37009/250000)⟩, ⟨areaIndex (1,4,8),true,(93117/1000000)⟩, ⟨areaIndex (2,4,7),true,(25607/200000)⟩,
   ⟨areaIndex (5,7,9),true,(118403/500000)⟩, ⟨areaIndex (3,4,8),true,(5197/50000)⟩, ⟨areaIndex (0,5,8),true,(52023/250000)⟩,
   ⟨areaIndex (5,8,9),true,(102829/500000)⟩, ⟨areaIndex (2,5,8),true,(12861/50000)⟩, ⟨areaIndex (1,5,8),true,(244661/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[164, 1, 143],⟨areaIndex (0,3,9),true,(211349/500000)⟩⟩, .regular ⟨.polynomial 16,[163, 9, 141],⟨areaIndex (0,4,5),true,(98523/250000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 13, 142],⟨areaIndex (1,4,5),true,(215389/500000)⟩⟩, .regular ⟨.polynomial 19,[155, 8, 17],⟨areaIndex (2,3,4),true,(331753/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 14, 144],⟨areaIndex (2,4,5),true,(31141/62500)⟩⟩, .regular ⟨.polynomial 48,[12, 149, 145],⟨areaIndex (3,4,5),true,(14497/50000)⟩⟩,
   .regular ⟨.polynomial 21,[122, 149, 6],⟨areaIndex (3,5,9),true,(499907/1000000)⟩⟩, .regular ⟨.polynomial 22,[147, 9, 16],⟨areaIndex (4,5,9),true,(213649/500000)⟩⟩,
   .support 40 ⟨areaIndex (2,4,5), areaIndex (4,5,7), areaIndex (2,5,7), (1023/1000)⟩ [3, 45] ⟨areaIndex (2,5,7),true,(3259/12500)⟩, .regular ⟨.polynomial 23,[32],⟨areaIndex (1,2,5),true,(371663/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (0,2,5),true,(98523/250000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,5),false,(35503/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(35503/50000)⟩, ⟨areaIndex (0,2,5),true,(98523/250000)⟩, ⟨areaIndex (1,2,5),true,(371663/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(3259/12500)⟩, ⟨areaIndex (4,5,9),true,(213649/500000)⟩, ⟨areaIndex (3,5,9),true,(499907/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(14497/50000)⟩, ⟨areaIndex (2,4,5),true,(31141/62500)⟩, ⟨areaIndex (2,3,4),true,(331753/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(215389/500000)⟩, ⟨areaIndex (0,4,5),true,(98523/250000)⟩, ⟨areaIndex (0,3,9),true,(211349/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[8],⟨areaIndex (2,4,5),false,(668247/1000000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (2,3,4),false,(31359/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[146, 154, 22, 176, 39, 10, 167],⟨areaIndex (2,3,8),true,(37079/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[145, 167, 173, 42, 12, 10, 9],⟨areaIndex (4,5,7),true,(42091/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[2, 30, 21, 168, 3, 138],⟨areaIndex (4,5,7),false,(118597/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[5, 133, 8, 169, 5],⟨areaIndex (2,5,7),false,(454629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[6, 134, 9, 170, 14, 12],⟨areaIndex (3,4,7),true,(22773/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[6, 159, 29, 22, 6],⟨areaIndex (2,5,8),false,(427211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[7, 160, 30, 23, 16, 14],⟨areaIndex (3,4,8),true,(69/625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[143, 161, 165, 0, 46, 38, 10],⟨areaIndex (0,2,8),true,(395667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[144, 162, 166, 1, 35, 20],⟨areaIndex (0,5,8),true,(104559/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[145, 163, 167, 2, 182, 20],⟨areaIndex (1,5,8),true,(122387/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(122387/500000)⟩, ⟨areaIndex (0,5,8),true,(104559/500000)⟩, ⟨areaIndex (0,2,8),true,(395667/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(69/625)⟩, ⟨areaIndex (2,5,8),false,(427211/1000000)⟩, ⟨areaIndex (3,4,7),true,(22773/200000)⟩,
   ⟨areaIndex (2,5,7),false,(454629/1000000)⟩, ⟨areaIndex (4,5,7),false,(118597/250000)⟩, ⟨areaIndex (4,5,7),true,(42091/125000)⟩,
   ⟨areaIndex (2,3,8),true,(37079/100000)⟩, ⟨areaIndex (2,3,4),false,(31359/62500)⟩, ⟨areaIndex (2,4,5),false,(668247/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[146, 164, 168, 3, 20, 11],⟨areaIndex (2,4,8),false,(68603/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[147, 165, 169, 4, 178, 20],⟨areaIndex (2,5,8),true,(8147/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[148, 166, 170, 5, 19, 18],⟨areaIndex (5,8,9),true,(218891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[147, 27, 170, 143, 52, 16, 192],⟨areaIndex (0,2,7),true,(42879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[148, 28, 171, 144, 51, 18, 188],⟨areaIndex (1,2,7),true,(41703/200000)⟩⟩, .regular ⟨.polynomial 27,[1, 193, 181],⟨areaIndex (0,2,3),true,(80079/200000)⟩⟩,
   .regular ⟨.polynomial 41,[192, 7, 170],⟨areaIndex (0,4,5),true,(197559/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 189, 183],⟨areaIndex (1,2,3),true,(78903/200000)⟩⟩,
   .regular ⟨.polynomial 29,[36, 8, 172],⟨areaIndex (1,4,5),true,(430891/1000000)⟩⟩, .regular ⟨.polynomial 30,[185, 38, 14],⟨areaIndex (2,3,4),true,(3349/10000)⟩⟩,
   .regular ⟨.polynomial 31,[37, 8, 174],⟨areaIndex (2,4,5),true,(25087/50000)⟩⟩, .regular ⟨.polynomial 0,[14, 179, 175],⟨areaIndex (3,4,5),true,(741/2500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(741/2500)⟩, ⟨areaIndex (2,4,5),true,(25087/50000)⟩, ⟨areaIndex (2,3,4),true,(3349/10000)⟩,
   ⟨areaIndex (1,4,5),true,(430891/1000000)⟩, ⟨areaIndex (1,2,3),true,(78903/200000)⟩, ⟨areaIndex (0,4,5),true,(197559/500000)⟩,
   ⟨areaIndex (0,2,3),true,(80079/200000)⟩, ⟨areaIndex (1,2,7),true,(41703/200000)⟩, ⟨areaIndex (0,2,7),true,(42879/200000)⟩,
   ⟨areaIndex (5,8,9),true,(218891/1000000)⟩, ⟨areaIndex (2,5,8),true,(8147/31250)⟩, ⟨areaIndex (2,4,8),false,(68603/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[176, 38, 9],⟨areaIndex (4,5,9),true,(440531/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 2, 26, 3, 25],⟨areaIndex (0,2,4),true,(468799/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[28, 189, 198, 191, 168],⟨areaIndex (2,5,9),true,(6551/50000)⟩⟩, .regular ⟨.polynomial 33,[4, 187, 44, 0, 21],⟨areaIndex (2,4,9),true,(27907/200000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 156, 192, 4, 28],⟨areaIndex (3,4,7),true,(115431/1000000)⟩⟩, .regular ⟨.polynomial 43,[30, 5, 10, 194, 28],⟨areaIndex (0,3,5),true,(533147/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[31, 35, 0, 3, 30],⟨areaIndex (0,5,9),true,(37583/100000)⟩⟩, .regular ⟨.polynomial 7,[202, 183, 10, 187, 165],⟨areaIndex (1,5,8),true,(153/625)⟩⟩,
   .regular ⟨.polynomial 8,[197, 184, 9, 188, 166],⟨areaIndex (2,5,8),true,(130763/500000)⟩⟩, .regular ⟨.polynomial 35,[189, 8, 38, 185, 167],⟨areaIndex (5,8,9),true,(44403/200000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 186, 208, 1, 21],⟨areaIndex (0,5,8),true,(111363/500000)⟩⟩, .regular ⟨.polynomial 45,[32, 187, 50, 191, 27],⟨areaIndex (3,4,8),true,(112943/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(112943/1000000)⟩, ⟨areaIndex (0,5,8),true,(111363/500000)⟩, ⟨areaIndex (5,8,9),true,(44403/200000)⟩,
   ⟨areaIndex (2,5,8),true,(130763/500000)⟩, ⟨areaIndex (1,5,8),true,(153/625)⟩, ⟨areaIndex (0,5,9),true,(37583/100000)⟩,
   ⟨areaIndex (0,3,5),true,(533147/1000000)⟩, ⟨areaIndex (3,4,7),true,(115431/1000000)⟩, ⟨areaIndex (2,4,9),true,(27907/200000)⟩,
   ⟨areaIndex (2,5,9),true,(6551/50000)⟩, ⟨areaIndex (0,2,4),true,(468799/1000000)⟩, ⟨areaIndex (4,5,9),true,(440531/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 10,[32, 199, 186, 201, 11, 200, 34],⟨areaIndex (5,7,9),true,(256403/1000000)⟩⟩, .regular ⟨.polynomial 11,[187, 202, 197, 13, 9, 165, 169],⟨areaIndex (2,4,7),true,(130933/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 208, 17, 202, 40, 9, 179],⟨areaIndex (3,5,7),true,(83541/500000)⟩⟩, .regular ⟨.polynomial 46,[223, 191, 210, 213, 221, 3, 185],⟨areaIndex (1,4,8),true,(94069/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 192, 205, 214, 41, 4, 186],⟨areaIndex (2,4,8),true,(156919/1000000)⟩⟩, .regular ⟨.polynomial 47,[46, 215, 10, 5, 52, 193, 187],⟨areaIndex (4,8,9),true,(29143/200000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 5, 12, 202, 43, 197, 42],⟨areaIndex (0,7,9),true,(266027/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 203, 20, 198, 208, 193, 41],⟨areaIndex (5,7,9),true,(260273/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[220, 1, 199],⟨areaIndex (0,3,9),true,(452027/1000000)⟩⟩, .regular ⟨.polynomial 16,[219, 10, 197],⟨areaIndex (0,4,5),true,(204363/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 14, 198],⟨areaIndex (1,4,5),true,(431869/1000000)⟩⟩, .regular ⟨.polynomial 19,[211, 9, 18],⟨areaIndex (2,3,4),true,(84841/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(84841/250000)⟩, ⟨areaIndex (1,4,5),true,(431869/1000000)⟩, ⟨areaIndex (0,4,5),true,(204363/500000)⟩,
   ⟨areaIndex (0,3,9),true,(452027/1000000)⟩, ⟨areaIndex (5,7,9),true,(260273/1000000)⟩, ⟨areaIndex (0,7,9),true,(266027/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(29143/200000)⟩, ⟨areaIndex (2,4,8),true,(156919/1000000)⟩, ⟨areaIndex (1,4,8),true,(94069/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(83541/500000)⟩, ⟨areaIndex (2,4,7),true,(130933/1000000)⟩, ⟨areaIndex (5,7,9),true,(256403/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[7, 15, 200],⟨areaIndex (2,4,5),true,(102289/200000)⟩⟩, .regular ⟨.polynomial 48,[13, 205, 201],⟨areaIndex (3,4,5),true,(298943/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 205, 6],⟨areaIndex (3,5,9),true,(104071/200000)⟩⟩, .regular ⟨.polynomial 22,[203, 9, 17],⟨areaIndex (4,5,9),true,(46073/100000)⟩⟩,
   .support 40 ⟨areaIndex (2,4,5), areaIndex (4,5,7), areaIndex (2,5,7), (1023/1000)⟩ [3, 47] ⟨areaIndex (2,5,7),true,(68569/250000)⟩, .regular ⟨.polynomial 23,[33],⟨areaIndex (1,2,5),true,(78903/200000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (0,2,5),true,(204363/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,5),false,(701057/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (2,4,5),false,(165159/250000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (2,3,4),false,(97711/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[202, 210, 23, 232, 40, 10, 223],⟨areaIndex (2,3,8),true,(47337/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[201, 223, 229, 42, 12, 10, 9],⟨areaIndex (4,5,7),true,(21577/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(21577/62500)⟩, ⟨areaIndex (2,3,8),true,(47337/125000)⟩, ⟨areaIndex (2,3,4),false,(97711/200000)⟩,
   ⟨areaIndex (2,4,5),false,(165159/250000)⟩, ⟨areaIndex (2,3,5),false,(701057/1000000)⟩, ⟨areaIndex (0,2,5),true,(204363/500000)⟩,
   ⟨areaIndex (1,2,5),true,(78903/200000)⟩, ⟨areaIndex (2,5,7),true,(68569/250000)⟩, ⟨areaIndex (4,5,9),true,(46073/100000)⟩,
   ⟨areaIndex (3,5,9),true,(104071/200000)⟩, ⟨areaIndex (3,4,5),true,(298943/1000000)⟩, ⟨areaIndex (2,4,5),true,(102289/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[2, 31, 22, 224, 3, 194],⟨areaIndex (4,5,7),false,(92681/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[5, 22, 8, 225, 5],⟨areaIndex (2,5,7),false,(17639/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[6, 23, 9, 226, 14, 12],⟨areaIndex (3,4,7),true,(120537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[6, 215, 30, 22, 6],⟨areaIndex (2,5,8),false,(410717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[7, 216, 31, 23, 16, 14],⟨areaIndex (3,4,8),true,(5939/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[199, 217, 221, 0, 47, 39, 10],⟨areaIndex (0,2,8),true,(83811/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[200, 218, 222, 1, 237, 19],⟨areaIndex (1,5,8),true,(245031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[201, 219, 223, 2, 9, 11],⟨areaIndex (2,3,8),false,(485387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[202, 220, 224, 3, 20, 11],⟨areaIndex (2,4,8),false,(134299/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[203, 221, 225, 4, 234, 20],⟨areaIndex (2,5,8),true,(263817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[204, 222, 226, 5, 19, 18],⟨areaIndex (5,8,9),true,(231611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[203, 27, 226, 32, 53, 16, 248],⟨areaIndex (0,2,7),true,(113671/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(113671/500000)⟩, ⟨areaIndex (5,8,9),true,(231611/1000000)⟩, ⟨areaIndex (2,5,8),true,(263817/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(134299/500000)⟩, ⟨areaIndex (2,3,8),false,(485387/1000000)⟩, ⟨areaIndex (1,5,8),true,(245031/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(83811/200000)⟩, ⟨areaIndex (3,4,8),true,(5939/50000)⟩, ⟨areaIndex (2,5,8),false,(410717/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(120537/1000000)⟩, ⟨areaIndex (2,5,7),false,(17639/40000)⟩, ⟨areaIndex (4,5,7),false,(92681/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[204, 28, 227, 33, 52, 18, 244],⟨areaIndex (1,2,7),true,(223839/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 249, 237],⟨areaIndex (0,2,3),true,(206671/500000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 244, 238],⟨areaIndex (1,2,3),true,(409839/1000000)⟩⟩, .regular ⟨.polynomial 29,[35, 8, 227],⟨areaIndex (1,4,5),true,(4321/10000)⟩⟩,
   .regular ⟨.polynomial 30,[240, 38, 13],⟨areaIndex (2,3,4),true,(34447/100000)⟩⟩, .regular ⟨.polynomial 31,[36, 7, 229],⟨areaIndex (2,4,5),true,(64217/125000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 234, 230],⟨areaIndex (3,4,5),true,(15239/50000)⟩⟩, .regular ⟨.polynomial 50,[16, 234, 229],⟨areaIndex (3,4,9),true,(306537/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[232, 38, 9],⟨areaIndex (4,5,9),true,(235163/500000)⟩⟩, .regular ⟨.polynomial 42,[7, 3, 26, 4, 25],⟨areaIndex (0,2,4),true,(31483/62500)⟩⟩,
   .regular ⟨.polynomial 51,[7, 4, 28, 5, 26],⟨areaIndex (1,2,4),true,(247089/500000)⟩⟩, .regular ⟨.polynomial 2,[29, 246, 255, 248, 225],⟨areaIndex (2,5,9),true,(67041/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(67041/500000)⟩, ⟨areaIndex (1,2,4),true,(247089/500000)⟩, ⟨areaIndex (0,2,4),true,(31483/62500)⟩,
   ⟨areaIndex (4,5,9),true,(235163/500000)⟩, ⟨areaIndex (3,4,9),true,(306537/1000000)⟩, ⟨areaIndex (3,4,5),true,(15239/50000)⟩,
   ⟨areaIndex (2,4,5),true,(64217/125000)⟩, ⟨areaIndex (2,3,4),true,(34447/100000)⟩, ⟨areaIndex (1,4,5),true,(4321/10000)⟩,
   ⟨areaIndex (1,2,3),true,(409839/1000000)⟩, ⟨areaIndex (0,2,3),true,(206671/500000)⟩, ⟨areaIndex (1,2,7),true,(223839/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[6, 244, 46, 0, 22],⟨areaIndex (2,4,9),true,(37039/250000)⟩⟩, .regular ⟨.polynomial 52,[10, 6, 256, 8, 29],⟨areaIndex (1,3,4),true,(475967/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 47, 250, 7, 30],⟨areaIndex (3,4,7),true,(3829/31250)⟩⟩, .regular ⟨.polynomial 4,[5, 8, 41, 10, 30],⟨areaIndex (0,3,4),true,(44551/100000)⟩⟩,
   .regular ⟨.polynomial 43,[33, 9, 42, 253, 31],⟨areaIndex (0,3,5),true,(140881/250000)⟩⟩, .regular ⟨.polynomial 43,[235, 32, 34, 10, 254],⟨areaIndex (0,4,5),false,(15077/20000)⟩⟩,
   .regular ⟨.polynomial 44,[35, 39, 1, 6, 34],⟨areaIndex (0,5,9),true,(25697/62500)⟩⟩, .regular ⟨.polynomial 7,[262, 243, 15, 247, 225],⟨areaIndex (1,5,8),true,(122543/500000)⟩⟩,
   .regular ⟨.polynomial 8,[257, 244, 14, 248, 226],⟨areaIndex (2,5,8),true,(132179/500000)⟩⟩, .regular ⟨.polynomial 36,[27, 245, 267, 0, 24],⟨areaIndex (0,5,8),true,(118313/500000)⟩⟩,
   .regular ⟨.polynomial 45,[35, 246, 53, 250, 30],⟨areaIndex (3,4,8),true,(121281/1000000)⟩⟩, .regular ⟨.polynomial 53,[245, 20, 255, 9, 10, 265, 234],⟨areaIndex (2,4,7),true,(683/5000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(683/5000)⟩, ⟨areaIndex (3,4,8),true,(121281/1000000)⟩, ⟨areaIndex (0,5,8),true,(118313/500000)⟩,
   ⟨areaIndex (2,5,8),true,(132179/500000)⟩, ⟨areaIndex (1,5,8),true,(122543/500000)⟩, ⟨areaIndex (0,5,9),true,(25697/62500)⟩,
   ⟨areaIndex (0,4,5),false,(15077/20000)⟩, ⟨areaIndex (0,3,5),true,(140881/250000)⟩, ⟨areaIndex (0,3,4),true,(44551/100000)⟩,
   ⟨areaIndex (3,4,7),true,(3829/31250)⟩, ⟨areaIndex (1,3,4),true,(475967/1000000)⟩, ⟨areaIndex (2,4,9),true,(37039/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 10,[36, 259, 246, 261, 15, 260, 38],⟨areaIndex (5,7,9),true,(54123/200000)⟩⟩, .regular ⟨.polynomial 54,[9, 13, 17, 42, 52, 19, 41],⟨areaIndex (0,4,9),true,(18599/31250)⟩⟩,
   .regular ⟨.polynomial 49,[20, 268, 22, 262, 44, 11, 239],⟨areaIndex (3,5,7),true,(175673/1000000)⟩⟩, .regular ⟨.polynomial 55,[25, 39, 10, 3, 44, 12, 43],⟨areaIndex (0,4,7),true,(76957/200000)⟩⟩,
   .regular ⟨.polynomial 46,[284, 252, 271, 274, 282, 5, 246],⟨areaIndex (1,4,8),true,(1899/20000)⟩⟩, .regular ⟨.polynomial 12,[27, 253, 266, 275, 46, 6, 247],⟨areaIndex (2,4,8),true,(164037/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[51, 276, 11, 7, 57, 254, 248],⟨areaIndex (4,8,9),true,(79701/500000)⟩⟩, .regular ⟨.polynomial 56,[23, 9, 5, 259, 58, 255, 250],⟨areaIndex (5,8,9),true,(4681/20000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 7, 15, 264, 49, 259, 48],⟨areaIndex (0,7,9),true,(288529/1000000)⟩⟩, .regular ⟨.polynomial 57,[30, 8, 276, 265, 51, 260, 49],⟨areaIndex (1,7,9),true,(58187/200000)⟩⟩,
   .regular ⟨.polynomial 15,[27, 266, 28, 261, 271, 256, 48],⟨areaIndex (5,7,9),true,(135589/500000)⟩⟩, .regular ⟨.polynomial 16,[281, 13, 259],⟨areaIndex (0,4,5),true,(211313/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(211313/500000)⟩, ⟨areaIndex (5,7,9),true,(135589/500000)⟩, ⟨areaIndex (1,7,9),true,(58187/200000)⟩,
   ⟨areaIndex (0,7,9),true,(288529/1000000)⟩, ⟨areaIndex (5,8,9),true,(4681/20000)⟩, ⟨areaIndex (4,8,9),true,(79701/500000)⟩,
   ⟨areaIndex (2,4,8),true,(164037/1000000)⟩, ⟨areaIndex (1,4,8),true,(1899/20000)⟩, ⟨areaIndex (0,4,7),true,(76957/200000)⟩,
   ⟨areaIndex (3,5,7),true,(175673/1000000)⟩, ⟨areaIndex (0,4,9),true,(18599/31250)⟩, ⟨areaIndex (5,7,9),true,(54123/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 18,[7, 16, 260],⟨areaIndex (1,4,5),true,(108259/250000)⟩⟩, .regular ⟨.polynomial 19,[273, 13, 22],⟨areaIndex (2,3,4),true,(5502/15625)⟩⟩,
   .regular ⟨.polynomial 20,[8, 17, 262],⟨areaIndex (2,4,5),true,(104279/200000)⟩⟩, .regular ⟨.polynomial 48,[16, 267, 263],⟨areaIndex (3,4,5),true,(307281/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 267, 5],⟨areaIndex (3,5,9),true,(539851/1000000)⟩⟩, .regular ⟨.polynomial 22,[265, 10, 9],⟨areaIndex (4,5,9),true,(121613/250000)⟩⟩,
   .support 40 ⟨areaIndex (2,4,5), areaIndex (4,5,7), areaIndex (2,5,7), (1023/1000)⟩ [3, 53] ⟨areaIndex (2,5,7),true,(28521/100000)⟩, .regular ⟨.polynomial 23,[40],⟨areaIndex (1,2,5),true,(409839/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (0,2,5),true,(211313/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,5),false,(692719/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (2,4,5),false,(10123/15625)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (2,3,4),false,(95721/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(95721/200000)⟩, ⟨areaIndex (2,4,5),false,(10123/15625)⟩, ⟨areaIndex (2,3,5),false,(692719/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(211313/500000)⟩, ⟨areaIndex (1,2,5),true,(409839/1000000)⟩, ⟨areaIndex (2,5,7),true,(28521/100000)⟩,
   ⟨areaIndex (4,5,9),true,(121613/250000)⟩, ⟨areaIndex (3,5,9),true,(539851/1000000)⟩, ⟨areaIndex (3,4,5),true,(307281/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(104279/200000)⟩, ⟨areaIndex (2,3,4),true,(5502/15625)⟩, ⟨areaIndex (1,4,5),true,(108259/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[30, 272, 26, 294, 46, 10, 285],⟨areaIndex (2,3,8),true,(195503/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[31, 273, 27, 295, 49, 25, 6],⟨areaIndex (2,7,8),true,(10383/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[32, 274, 28, 296, 298, 35, 23],⟨areaIndex (3,7,8),true,(112467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[265, 287, 293, 50, 14, 12, 11],⟨areaIndex (4,5,7),true,(14113/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 37, 28, 288, 7, 35, 16],⟨areaIndex (0,5,7),true,(11571/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 38, 29, 289, 9, 296, 16],⟨areaIndex (1,5,7),true,(9407/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[6, 39, 30, 290, 6],⟨areaIndex (3,4,7),false,(49801/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 40, 31, 291, 8, 261],⟨areaIndex (4,5,7),false,(224753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 29, 13, 292, 313, 312, 310],⟨areaIndex (0,1,7),true,(62609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[11, 30, 14, 293, 9, 18],⟨areaIndex (2,4,7),false,(111489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[12, 31, 15, 294, 12],⟨areaIndex (2,5,7),false,(212023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[13, 32, 16, 295, 21, 19],⟨areaIndex (3,4,7),true,(16319/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(16319/125000)⟩, ⟨areaIndex (2,5,7),false,(212023/500000)⟩, ⟨areaIndex (2,4,7),false,(111489/500000)⟩,
   ⟨areaIndex (0,1,7),true,(62609/500000)⟩, ⟨areaIndex (4,5,7),false,(224753/500000)⟩, ⟨areaIndex (3,4,7),false,(49801/200000)⟩,
   ⟨areaIndex (1,5,7),true,(9407/20000)⟩, ⟨areaIndex (0,5,7),true,(11571/25000)⟩, ⟨areaIndex (4,5,7),true,(14113/40000)⟩,
   ⟨areaIndex (3,7,8),true,(112467/1000000)⟩, ⟨areaIndex (2,7,8),true,(10383/62500)⟩, ⟨areaIndex (2,3,8),true,(195503/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[14, 33, 17, 296, 295, 19],⟨areaIndex (3,7,9),true,(96061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, false⟩,[65, 10, 11, 297, 274, 273, 32],⟨areaIndex (1,4,7),false,(605733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 286, 41, 32, 15],⟨areaIndex (2,5,8),false,(78167/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[16, 287, 42, 33, 25, 23],⟨areaIndex (3,4,8),true,(32087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[270, 288, 292, 0, 62, 54, 19],⟨areaIndex (0,2,8),true,(54713/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[271, 289, 293, 1, 62, 54, 21],⟨areaIndex (1,2,8),true,(429749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[272, 290, 294, 2, 309, 29],⟨areaIndex (1,5,8),true,(245307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[273, 291, 295, 3, 19, 21],⟨areaIndex (2,3,8),false,(478637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[274, 292, 296, 4, 30, 21],⟨areaIndex (2,4,8),false,(8089/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[275, 293, 297, 5, 306, 30],⟨areaIndex (2,5,8),true,(133083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[276, 294, 298, 6, 29, 28],⟨areaIndex (5,8,9),true,(121143/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[275, 36, 10, 44, 69, 26, 320],⟨areaIndex (0,2,7),true,(238599/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(238599/1000000)⟩, ⟨areaIndex (5,8,9),true,(121143/500000)⟩, ⟨areaIndex (2,5,8),true,(133083/500000)⟩,
   ⟨areaIndex (2,4,8),false,(8089/31250)⟩, ⟨areaIndex (2,3,8),false,(478637/1000000)⟩, ⟨areaIndex (1,5,8),true,(245307/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(429749/1000000)⟩, ⟨areaIndex (0,2,8),true,(54713/125000)⟩, ⟨areaIndex (3,4,8),true,(32087/250000)⟩,
   ⟨areaIndex (2,5,8),false,(78167/200000)⟩, ⟨areaIndex (1,4,7),false,(605733/1000000)⟩, ⟨areaIndex (3,7,9),true,(96061/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[276, 37, 11, 45, 69, 28, 316],⟨areaIndex (1,2,7),true,(58981/250000)⟩⟩, .regular ⟨.polynomial 27,[1, 321, 309],⟨areaIndex (0,2,3),true,(424599/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[322, 41, 13],⟨areaIndex (0,3,9),true,(47759/100000)⟩⟩, .regular ⟨.polynomial 28,[2, 317, 311],⟨areaIndex (1,2,3),true,(105481/250000)⟩⟩,
   .regular ⟨.polynomial 59,[318, 42, 15],⟨areaIndex (1,3,9),true,(119999/250000)⟩⟩, .regular ⟨.polynomial 29,[48, 10, 301],⟨areaIndex (1,4,5),true,(433257/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[314, 54, 18],⟨areaIndex (2,3,4),true,(45019/125000)⟩⟩, .regular ⟨.polynomial 31,[49, 9, 303],⟨areaIndex (2,4,5),true,(523203/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 308, 304],⟨areaIndex (3,4,5),true,(78587/250000)⟩⟩, .regular ⟨.polynomial 50,[21, 20, 303],⟨areaIndex (3,4,9),true,(319613/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[306, 51, 11],⟨areaIndex (4,5,9),true,(15459/31250)⟩⟩, .regular ⟨.polynomial 42,[9, 3, 38, 4, 37],⟨areaIndex (0,2,4),true,(270211/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(270211/500000)⟩, ⟨areaIndex (4,5,9),true,(15459/31250)⟩, ⟨areaIndex (3,4,9),true,(319613/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(78587/250000)⟩, ⟨areaIndex (2,4,5),true,(523203/1000000)⟩, ⟨areaIndex (2,3,4),true,(45019/125000)⟩,
   ⟨areaIndex (1,4,5),true,(433257/1000000)⟩, ⟨areaIndex (1,3,9),true,(119999/250000)⟩, ⟨areaIndex (1,2,3),true,(105481/250000)⟩,
   ⟨areaIndex (0,3,9),true,(47759/100000)⟩, ⟨areaIndex (0,2,3),true,(424599/1000000)⟩, ⟨areaIndex (1,2,7),true,(58981/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 51,[8, 4, 40, 5, 38],⟨areaIndex (1,2,4),true,(265877/500000)⟩⟩, .regular ⟨.polynomial 60,[41, 72, 329, 5, 298],⟨areaIndex (2,5,9),true,(35243/250000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 318, 62, 0, 27],⟨areaIndex (2,4,9),true,(80079/500000)⟩⟩, .regular ⟨.polynomial 52,[11, 6, 330, 8, 41],⟨areaIndex (1,3,4),true,(506561/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 7, 52, 9, 41],⟨areaIndex (0,3,4),true,(9943/20000)⟩⟩, .regular ⟨.polynomial 43,[44, 8, 53, 326, 42],⟨areaIndex (0,3,5),true,(600409/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[308, 43, 45, 9, 327],⟨areaIndex (0,4,5),false,(721651/1000000)⟩⟩, .regular ⟨.polynomial 8,[328, 315, 11, 319, 297],⟨areaIndex (2,5,8),true,(266593/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[328, 40, 68, 65, 33],⟨areaIndex (3,4,7),true,(13397/100000)⟩⟩, .regular ⟨.polynomial 62,[329, 58, 325, 66, 34],⟨areaIndex (3,7,9),true,(98001/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 318, 340, 2, 25],⟨areaIndex (0,5,8),true,(126521/500000)⟩⟩, .regular ⟨.polynomial 63,[29, 319, 66, 3, 26],⟨areaIndex (1,5,8),true,(252193/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(252193/1000000)⟩, ⟨areaIndex (0,5,8),true,(126521/500000)⟩, ⟨areaIndex (3,7,9),true,(98001/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(13397/100000)⟩, ⟨areaIndex (2,5,8),true,(266593/1000000)⟩, ⟨areaIndex (0,4,5),false,(721651/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(600409/1000000)⟩, ⟨areaIndex (0,3,4),true,(9943/20000)⟩, ⟨areaIndex (1,3,4),true,(506561/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(80079/500000)⟩, ⟨areaIndex (2,5,9),true,(35243/250000)⟩, ⟨areaIndex (1,2,4),true,(265877/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 45,[47, 320, 66, 324, 33],⟨areaIndex (3,4,8),true,(132073/1000000)⟩⟩, .regular ⟨.polynomial 64,[12, 64, 10, 40, 341, 69, 306],⟨areaIndex (0,2,7),true,(120409/500000)⟩⟩,
   .regular ⟨.polynomial 65,[19, 45, 17, 0, 18, 346, 52],⟨areaIndex (0,4,7),true,(420157/1000000)⟩⟩, .regular ⟨.polynomial 53,[321, 23, 331, 11, 12, 341, 310],⟨areaIndex (2,4,7),true,(8989/62500)⟩⟩,
   .regular ⟨.polynomial 53,[42, 311, 322, 24, 13, 342, 12],⟨areaIndex (2,7,9),false,(50749/250000)⟩⟩, .regular ⟨.polynomial 66,[22, 47, 20, 28, 21, 343, 55],⟨areaIndex (1,4,7),true,(421841/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[18, 68, 2, 355, 3, 346, 311],⟨areaIndex (0,2,7),true,(60323/250000)⟩⟩, .regular ⟨.polynomial 10,[51, 338, 325, 340, 20, 339, 55],⟨areaIndex (5,7,9),true,(5649/20000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 18, 22, 59, 29, 24, 58],⟨areaIndex (0,4,9),true,(328443/500000)⟩⟩, .regular ⟨.polynomial 68,[17, 19, 23, 61, 28, 25, 59],⟨areaIndex (1,4,9),true,(327359/500000)⟩⟩,
   .regular ⟨.polynomial 69,[361, 12, 1, 348, 359, 13, 315],⟨areaIndex (0,3,7),true,(19883/200000)⟩⟩, .regular ⟨.polynomial 49,[27, 349, 29, 343, 63, 14, 320],⟨areaIndex (3,5,7),true,(18541/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(18541/100000)⟩, ⟨areaIndex (0,3,7),true,(19883/200000)⟩, ⟨areaIndex (1,4,9),true,(327359/500000)⟩,
   ⟨areaIndex (0,4,9),true,(328443/500000)⟩, ⟨areaIndex (5,7,9),true,(5649/20000)⟩, ⟨areaIndex (0,2,7),true,(60323/250000)⟩,
   ⟨areaIndex (1,4,7),true,(421841/1000000)⟩, ⟨areaIndex (2,7,9),false,(50749/250000)⟩, ⟨areaIndex (2,4,7),true,(8989/62500)⟩,
   ⟨areaIndex (0,4,7),true,(420157/1000000)⟩, ⟨areaIndex (0,2,7),true,(120409/500000)⟩, ⟨areaIndex (3,4,8),true,(132073/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 70,[319, 50, 32, 330, 352, 15, 6],⟨areaIndex (2,3,9),false,(124769/500000)⟩⟩, .regular ⟨.polynomial 46,[365, 333, 352, 355, 363, 12, 327],⟨areaIndex (1,4,8),true,(9609/100000)⟩⟩,
   .regular ⟨.polynomial 12,[36, 334, 347, 356, 65, 13, 328],⟨areaIndex (2,4,8),true,(43081/250000)⟩⟩, .regular ⟨.polynomial 38,[37, 7, 21, 343, 66, 17, 65],⟨areaIndex (0,7,9),true,(313523/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[31, 344, 32, 18, 349, 334, 64],⟨areaIndex (5,7,9),true,(142991/500000)⟩⟩, .regular ⟨.polynomial 71,[10, 6, 349],⟨areaIndex (0,2,3),true,(433707/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[360, 19, 338],⟨areaIndex (0,4,5),true,(219521/500000)⟩⟩, .regular ⟨.polynomial 72,[357, 53, 60],⟨areaIndex (1,3,4),false,(380869/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 20, 340],⟨areaIndex (1,4,5),true,(441283/1000000)⟩⟩, .regular ⟨.polynomial 19,[353, 17, 24],⟨areaIndex (2,3,4),true,(185397/500000)⟩⟩,
   .regular ⟨.polynomial 73,[72, 9, 32],⟨areaIndex (3,5,9),false,(160257/200000)⟩⟩, .regular ⟨.polynomial 20,[8, 27, 343],⟨areaIndex (2,4,5),true,(531917/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(531917/1000000)⟩, ⟨areaIndex (3,5,9),false,(160257/200000)⟩, ⟨areaIndex (2,3,4),true,(185397/500000)⟩,
   ⟨areaIndex (1,4,5),true,(441283/1000000)⟩, ⟨areaIndex (1,3,4),false,(380869/500000)⟩, ⟨areaIndex (0,4,5),true,(219521/500000)⟩,
   ⟨areaIndex (0,2,3),true,(433707/1000000)⟩, ⟨areaIndex (5,7,9),true,(142991/500000)⟩, ⟨areaIndex (0,7,9),true,(313523/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(43081/250000)⟩, ⟨areaIndex (1,4,8),true,(9609/100000)⟩, ⟨areaIndex (2,3,9),false,(124769/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 48,[23, 348, 344],⟨areaIndex (3,4,5),true,(318073/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 27, 8],⟨areaIndex (3,5,9),true,(569393/1000000)⟩⟩,
   .support 74 ⟨areaIndex (0,7,9), areaIndex (2,7,9), areaIndex (0,2,7), (1023/1000)⟩ [10, 21] ⟨areaIndex (0,2,7),true,(251309/1000000)⟩, .support 40 ⟨areaIndex (2,4,5), areaIndex (4,5,7), areaIndex (2,5,7), (1023/1000)⟩ [3, 67] ⟨areaIndex (2,5,7),true,(18637/62500)⟩,
   .regular ⟨.polynomial 23,[48],⟨areaIndex (1,2,5),true,(105481/250000)⟩⟩, .regular ⟨.polynomial 24,[10],⟨areaIndex (0,2,5),true,(219521/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,5),false,(681927/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (2,4,5),false,(314603/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (2,3,4),false,(468083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[38, 353, 34, 375, 15, 11, 366],⟨areaIndex (2,3,8),true,(20461/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[39, 354, 35, 376, 7, 30, 6],⟨areaIndex (2,7,8),true,(177569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[345, 367, 373, 58, 14, 11, 10],⟨areaIndex (4,5,7),true,(9081/25000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(9081/25000)⟩, ⟨areaIndex (2,7,8),true,(177569/1000000)⟩, ⟨areaIndex (2,3,8),true,(20461/50000)⟩,
   ⟨areaIndex (2,3,4),false,(468083/1000000)⟩, ⟨areaIndex (2,4,5),false,(314603/500000)⟩, ⟨areaIndex (2,3,5),false,(681927/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(219521/500000)⟩, ⟨areaIndex (1,2,5),true,(105481/250000)⟩, ⟨areaIndex (2,5,7),true,(18637/62500)⟩,
   ⟨areaIndex (0,2,7),true,(251309/1000000)⟩, ⟨areaIndex (3,5,9),true,(569393/1000000)⟩, ⟨areaIndex (3,4,5),true,(318073/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[3, 39, 32, 368, 6, 42, 17],⟨areaIndex (0,5,7),true,(488623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 40, 33, 369, 6, 12],⟨areaIndex (3,5,7),false,(54743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[7, 26, 10, 370, 5, 14],⟨areaIndex (2,4,7),false,(102219/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[8, 27, 11, 371, 8],⟨areaIndex (2,5,7),false,(403517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[9, 28, 12, 372, 18, 15],⟨areaIndex (3,4,7),true,(144193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,8, false⟩,[10, 29, 13, 373, 7, 365],⟨areaIndex (3,7,8),true,(61973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[11, 30, 14, 374, 373, 16],⟨areaIndex (3,7,9),true,(51469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[71, 1, 8, 375, 396, 395, 306],⟨areaIndex (0,1,7),true,(127363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, false⟩,[72, 2, 9, 376, 353, 24, 30],⟨areaIndex (1,4,7),false,(60121/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[13, 365, 49, 30, 13],⟨areaIndex (2,5,8),false,(181941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[14, 366, 50, 31, 24, 21],⟨areaIndex (3,4,8),true,(141917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[349, 367, 371, 0, 380, 23],⟨areaIndex (2,5,8),true,(5373/20000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(5373/20000)⟩, ⟨areaIndex (3,4,8),true,(141917/1000000)⟩, ⟨areaIndex (2,5,8),false,(181941/500000)⟩,
   ⟨areaIndex (1,4,7),false,(60121/100000)⟩, ⟨areaIndex (0,1,7),true,(127363/1000000)⟩, ⟨areaIndex (3,7,9),true,(51469/500000)⟩,
   ⟨areaIndex (3,7,8),true,(61973/500000)⟩, ⟨areaIndex (3,4,7),true,(144193/1000000)⟩, ⟨areaIndex (2,5,7),false,(403517/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(102219/500000)⟩, ⟨areaIndex (3,5,7),false,(54743/200000)⟩, ⟨areaIndex (0,5,7),true,(488623/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[25, 31, 5, 36, 30, 18, 393],⟨areaIndex (0,2,7),true,(129527/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 38, 381],⟨areaIndex (0,2,3),true,(451469/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[382, 46, 9],⟨areaIndex (2,3,4),true,(381017/1000000)⟩⟩, .regular ⟨.polynomial 31,[36, 3, 371],⟨areaIndex (2,4,5),true,(266987/500000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 376, 372],⟨areaIndex (3,4,5),true,(327917/1000000)⟩⟩, .regular ⟨.polynomial 50,[12, 10, 371],⟨areaIndex (3,4,9),true,(340131/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[42, 11, 37],⟨areaIndex (3,5,9),true,(57433/100000)⟩⟩, .regular ⟨.polynomial 76,[407, 36, 405, 62, 369],⟨areaIndex (0,1,4),true,(137957/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[409, 46, 0, 396, 365],⟨areaIndex (0,1,9),true,(23753/250000)⟩⟩, .regular ⟨.polynomial 42,[7, 5, 27, 6, 26],⟨areaIndex (0,2,4),true,(23953/40000)⟩⟩,
   .regular ⟨.polynomial 60,[29, 67, 398, 6, 367],⟨areaIndex (2,5,9),true,(151097/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 387, 55, 0, 19],⟨areaIndex (2,4,9),true,(176921/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(176921/1000000)⟩, ⟨areaIndex (2,5,9),true,(151097/1000000)⟩, ⟨areaIndex (0,2,4),true,(23953/40000)⟩,
   ⟨areaIndex (0,1,9),true,(23753/250000)⟩, ⟨areaIndex (0,1,4),true,(137957/1000000)⟩, ⟨areaIndex (3,5,9),true,(57433/100000)⟩,
   ⟨areaIndex (3,4,9),true,(340131/1000000)⟩, ⟨areaIndex (3,4,5),true,(327917/1000000)⟩, ⟨areaIndex (2,4,5),true,(266987/500000)⟩,
   ⟨areaIndex (2,3,4),true,(381017/1000000)⟩, ⟨areaIndex (0,2,3),true,(451469/1000000)⟩, ⟨areaIndex (0,2,7),true,(129527/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 34,[9, 48, 392, 7, 29],⟨areaIndex (3,4,7),true,(29663/200000)⟩⟩, .regular ⟨.polynomial 4,[3, 8, 42, 10, 29],⟨areaIndex (0,3,4),true,(288973/500000)⟩⟩,
   .regular ⟨.polynomial 78,[4, 26, 43, 58, 30],⟨areaIndex (0,4,7),true,(446057/1000000)⟩⟩, .regular ⟨.polynomial 79,[5, 381, 0, 3, 374],⟨areaIndex (2,4,7),true,(152939/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[12, 382, 4, 28, 25],⟨areaIndex (4,5,9),true,(69657/125000)⟩⟩, .regular ⟨.polynomial 43,[35, 12, 46, 398, 33],⟨areaIndex (0,3,5),true,(651703/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[36, 11, 0, 7, 35],⟨areaIndex (0,5,9),true,(64271/125000)⟩⟩, .regular ⟨.polynomial 81,[23, 6, 4, 405, 22],⟨areaIndex (0,3,7),true,(100419/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[400, 32, 4, 56, 28],⟨areaIndex (3,4,7),true,(15399/100000)⟩⟩, .regular ⟨.polynomial 82,[401, 387, 397, 0, 30],⟨areaIndex (3,7,9),true,(112357/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 390, 55, 394, 24],⟨areaIndex (3,4,8),true,(148629/1000000)⟩⟩, .regular ⟨.polynomial 83,[416, 6, 4, 11, 382],⟨areaIndex (2,5,9),true,(81119/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(81119/500000)⟩, ⟨areaIndex (3,4,8),true,(148629/1000000)⟩, ⟨areaIndex (3,7,9),true,(112357/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(15399/100000)⟩, ⟨areaIndex (0,3,7),true,(100419/1000000)⟩, ⟨areaIndex (0,5,9),true,(64271/125000)⟩,
   ⟨areaIndex (0,3,5),true,(651703/1000000)⟩, ⟨areaIndex (4,5,9),true,(69657/125000)⟩, ⟨areaIndex (2,4,7),true,(152939/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(446057/1000000)⟩, ⟨areaIndex (0,3,4),true,(288973/500000)⟩, ⟨areaIndex (3,4,7),true,(29663/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 84,[390, 22, 400, 10, 12, 4, 33],⟨areaIndex (0,3,9),true,(555189/1000000)⟩⟩, .regular ⟨.polynomial 10,[37, 404, 391, 406, 8, 405, 40],⟨areaIndex (5,7,9),true,(3033/10000)⟩⟩,
   .regular ⟨.polynomial 54,[12, 2, 20, 44, 1, 22, 43],⟨areaIndex (0,4,9),true,(395609/500000)⟩⟩, .regular ⟨.polynomial 69,[19, 5, 0, 413, 18, 6, 380],⟨areaIndex (0,3,7),true,(14919/125000)⟩⟩,
   .regular ⟨.polynomial 85,[24, 0, 57, 408, 46, 7, 38],⟨areaIndex (0,2,4),true,(629011/1000000)⟩⟩, .regular ⟨.polynomial 86,[58, 7, 12, 1, 10, 8, 388],⟨areaIndex (3,5,7),true,(110787/500000)⟩⟩,
   .regular ⟨.polynomial 87,[1, 4, 18, 41, 423, 42, 389],⟨areaIndex (2,5,7),true,(353363/1000000)⟩⟩, .regular ⟨.polynomial 88,[411, 0, 1],⟨areaIndex (2,3,5),true,(667937/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 404, 400],⟨areaIndex (3,4,5),true,(334629/1000000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (2,3,5),false,(665371/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(665371/1000000)⟩, ⟨areaIndex (3,4,5),true,(334629/1000000)⟩, ⟨areaIndex (2,3,5),true,(667937/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(353363/1000000)⟩, ⟨areaIndex (3,5,7),true,(110787/500000)⟩, ⟨areaIndex (0,2,4),true,(629011/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(14919/125000)⟩, ⟨areaIndex (0,4,9),true,(395609/500000)⟩, ⟨areaIndex (5,7,9),true,(3033/10000)⟩,
   ⟨areaIndex (0,3,9),true,(555189/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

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
  exact false_of_endpoints (l := 2) (u := 0)
    (index := areaIndex (2,3,5)) (low := (667937/1000000))
    (high := (665371/1000000)) hb32
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmmmmStage0
