module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(85193/125000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((158663/500000),(175403/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((110183/250000),(881851/1000000)), ((119863/1000000),(683183/1000000)), ((21199/200000),(16967/25000)), ((83069/250000),(907/1000)), ((71/100),(1)), ((119863/1000000),(92589/125000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(55802234439/62500000000)⟩, ⟨areaIndex (2,4,9),false,(10277946483/15625000000)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(84218529/125000000)⟩, ⟨areaIndex (1,8,9),false,(8110986761/10000000000)⟩, ⟨areaIndex (1,4,9),false,(868938273447/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(175403/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(154378670211/200000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(24133514201/31250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(158663/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(5435783329/15625000000)⟩, ⟨areaIndex (0,2,3),true,(80202401449/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131061726553/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (55802234439/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (10277946483/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (84218529/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (8110986761/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868938273447/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (175403/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (154378670211/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (24133514201/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (158663/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (5435783329/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (80202401449/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131061726553/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 8 1 2 3 5

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 5 2 3 4 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 7 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 3 5 0 2 4 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 7 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,7,8,9)

def clause10 : Clause := [(relation10.index facts false).getD []]

def terms11 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,8,9) 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .fan (1,2,3) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (1,4,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,3,4) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (3,5,7) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (4,5,7) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 5 0 3 4 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 0 2 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   clause11_holds S hbox hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 31, 26],⟨areaIndex (3,5,7),false,(775563/1000000)⟩⟩, .regular ⟨.polynomial 1,[59, 41, 56, 43, 13],⟨areaIndex (1,2,5),true,(53291/500000)⟩⟩,
   .regular ⟨.polynomial 2,[34, 31, 33, 32, 5],⟨areaIndex (2,5,7),true,(139597/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 27, 43, 36, 5],⟨areaIndex (1,3,4),true,(101417/500000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 18, 1, 23, 3],⟨areaIndex (2,5,8),true,(99959/1000000)⟩⟩, .regular ⟨.polynomial 5,[47, 50, 37, 58, 3, 54, 12],⟨areaIndex (0,2,8),true,(101397/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 4, 35, 46, 37, 43, 9],⟨areaIndex (1,5,7),true,(1711/12500)⟩⟩, .regular ⟨.polynomial 7,[20, 58, 50, 36, 51, 35, 8],⟨areaIndex (0,7,8),true,(5089/50000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 27, 54, 40, 2, 32, 19],⟨areaIndex (2,4,8),true,(24161/200000)⟩⟩, .regular ⟨.polynomial 9,[51, 26, 49, 38, 7, 32, 11],⟨areaIndex (1,4,7),true,(149877/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 54, 23],⟨areaIndex (0,8,9),true,(14389/50000)⟩⟩, .regular ⟨.polynomial 11,[38],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (0,8,9),true,(14389/50000)⟩, ⟨areaIndex (1,4,7),true,(149877/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(24161/200000)⟩, ⟨areaIndex (0,7,8),true,(5089/50000)⟩, ⟨areaIndex (1,5,7),true,(1711/12500)⟩,
   ⟨areaIndex (0,2,8),true,(101397/1000000)⟩, ⟨areaIndex (2,5,8),true,(99959/1000000)⟩, ⟨areaIndex (1,3,4),true,(101417/500000)⟩,
   ⟨areaIndex (2,5,7),true,(139597/1000000)⟩, ⟨areaIndex (1,2,5),true,(53291/500000)⟩, ⟨areaIndex (3,5,7),false,(775563/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 13,[60],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 14,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[25, 33, 59, 65, 73, 57, 56],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[25, 32, 61, 62, 70, 6, 9],⟨areaIndex (1,7,8),true,(105139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[26, 33, 62, 63, 69, 50, 49],⟨areaIndex (2,3,8),true,(334037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[27, 34, 63, 64, 68, 41, 38],⟨areaIndex (3,7,8),true,(115409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[27, 50, 58, 3, 55, 10, 41],⟨areaIndex (4,7,8),true,(48363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[26, 36, 55, 56, 4, 49, 17],⟨areaIndex (2,7,8),true,(100271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[25, 34, 55, 4, 17, 43, 42],⟨areaIndex (3,4,7),true,(105593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[25, 0, 51, 53, 80, 79, 78],⟨areaIndex (0,1,7),true,(21811/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[26, 1, 52, 54, 10, 63, 60],⟨areaIndex (1,5,7),true,(64829/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(64829/200000)⟩, ⟨areaIndex (0,1,7),true,(21811/200000)⟩, ⟨areaIndex (3,4,7),true,(105593/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(100271/1000000)⟩, ⟨areaIndex (4,7,8),true,(48363/500000)⟩, ⟨areaIndex (3,7,8),true,(115409/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(334037/1000000)⟩, ⟨areaIndex (1,7,8),true,(105139/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[27, 2, 53, 55, 9, 48],⟨areaIndex (3,5,7),false,(64377/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[10, 44, 20, 7, 77, 11],⟨areaIndex (0,2,8),true,(34527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 42, 21, 17, 27, 26],⟨areaIndex (2,8,9),false,(149017/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[28, 42, 52, 56, 1, 73, 16],⟨areaIndex (0,7,8),true,(31729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 41, 53, 7, 61, 50, 49],⟨areaIndex (3,4,7),true,(14527/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 43, 10, 48, 86, 84, 6],⟨areaIndex (0,1,8),true,(106623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 44, 11, 49, 70, 6],⟨areaIndex (1,5,8),true,(67189/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 45, 12, 50, 63, 28],⟨areaIndex (2,5,8),true,(60211/500000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 46],⟨areaIndex (2,3,5),true,(700121/1000000)⟩⟩, .regular ⟨.polynomial 16,[5, 77, 46],⟨areaIndex (0,8,9),true,(78229/250000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 73, 65],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 18,[71, 4, 51],⟨areaIndex (1,4,5),true,(160189/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(160189/500000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(78229/250000)⟩,
   ⟨areaIndex (2,3,5),true,(700121/1000000)⟩, ⟨areaIndex (2,5,8),true,(60211/500000)⟩, ⟨areaIndex (1,5,8),true,(67189/500000)⟩,
   ⟨areaIndex (0,1,8),true,(106623/1000000)⟩, ⟨areaIndex (3,4,7),true,(14527/125000)⟩, ⟨areaIndex (0,7,8),true,(31729/250000)⟩,
   ⟨areaIndex (2,8,9),false,(149017/200000)⟩, ⟨areaIndex (0,2,8),true,(34527/250000)⟩, ⟨areaIndex (3,5,7),false,(64377/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[67, 65, 7],⟨areaIndex (2,3,4),true,(37777/125000)⟩⟩, .regular ⟨.polynomial 20,[28, 5, 53],⟨areaIndex (2,4,5),true,(334227/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[57, 19, 52],⟨areaIndex (3,5,7),true,(301409/1000000)⟩⟩, .regular ⟨.polynomial 22,[55, 19, 53],⟨areaIndex (4,5,7),true,(141363/500000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 69, 71, 2, 43],⟨areaIndex (2,5,7),true,(71387/500000)⟩⟩, .regular ⟨.polynomial 23,[92, 65, 88, 4, 29],⟨areaIndex (0,3,4),true,(161819/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 56, 1, 61, 17],⟨areaIndex (2,5,8),true,(24353/200000)⟩⟩, .regular ⟨.polynomial 24,[1, 0, 65, 29, 89, 10, 31],⟨areaIndex (0,3,8),true,(76811/500000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 4, 84, 73, 31, 15, 29],⟨areaIndex (1,4,7),true,(19171/100000)⟩⟩, .regular ⟨.polynomial 25,[97, 61, 12, 91, 31, 67, 56],⟨areaIndex (2,4,8),true,(137357/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 91, 65],⟨areaIndex (0,3,5),true,(169811/500000)⟩⟩, .regular ⟨.polynomial 27,[1, 4, 63],⟨areaIndex (2,4,5),true,(176061/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(176061/500000)⟩, ⟨areaIndex (0,3,5),true,(169811/500000)⟩, ⟨areaIndex (2,4,8),true,(137357/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(19171/100000)⟩, ⟨areaIndex (0,3,8),true,(76811/500000)⟩, ⟨areaIndex (2,5,8),true,(24353/200000)⟩,
   ⟨areaIndex (0,3,4),true,(161819/1000000)⟩, ⟨areaIndex (2,5,7),true,(71387/500000)⟩, ⟨areaIndex (4,5,7),true,(141363/500000)⟩,
   ⟨areaIndex (3,5,7),true,(301409/1000000)⟩, ⟨areaIndex (2,4,5),true,(334227/1000000)⟩, ⟨areaIndex (2,3,4),true,(37777/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[0],⟨areaIndex (2,4,9),false,(323939/500000)⟩⟩, .regular ⟨.polynomial 12,[14],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 14,[17],⟨areaIndex (3,4,5),false,(299879/1000000)⟩⟩, .regular ⟨.polynomial 28,[14],⟨areaIndex (2,4,5),false,(87223/125000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(323939/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[63, 71, 97, 103, 111, 18, 94],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[63, 70, 99, 100, 104, 25, 15],⟨areaIndex (3,7,8),true,(60453/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[63, 86, 94, 1, 91, 9, 77],⟨areaIndex (4,7,8),true,(1546/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[62, 72, 25, 92, 2, 85, 15],⟨areaIndex (2,7,8),true,(100883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[62, 72, 91, 12, 27, 103, 23],⟨areaIndex (0,7,8),true,(142977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 29, 87, 89, 116, 115, 114],⟨areaIndex (0,1,7),true,(1714/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 30, 88, 90, 45, 12, 106],⟨areaIndex (0,5,7),true,(143851/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(143851/500000)⟩, ⟨areaIndex (0,1,7),true,(1714/15625)⟩, ⟨areaIndex (0,7,8),true,(142977/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(100883/1000000)⟩, ⟨areaIndex (4,7,8),true,(1546/15625)⟩, ⟨areaIndex (3,7,8),true,(60453/500000)⟩,
   ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,3,4),false,(323939/500000)⟩, ⟨areaIndex (2,4,5),false,(87223/125000)⟩,
   ⟨areaIndex (3,4,5),false,(299879/1000000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (2,4,9),false,(323939/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 31, 89, 91, 10, 100, 24],⟨areaIndex (1,5,7),true,(347553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 32, 90, 92, 28, 13],⟨areaIndex (2,5,7),true,(37761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 33, 91, 93, 47, 86],⟨areaIndex (3,5,7),false,(633259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 34, 92, 94, 11, 12],⟨areaIndex (4,5,7),false,(540503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[12, 80, 21, 18, 15, 64],⟨areaIndex (2,8,9),false,(365547/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 78, 90, 8, 28, 87, 86],⟨areaIndex (3,4,7),true,(119613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 80, 11, 85, 123, 121, 7],⟨areaIndex (0,1,8),true,(106943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 81, 12, 86, 107, 6],⟨areaIndex (1,5,8),true,(140047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 82, 13, 87, 35, 6],⟨areaIndex (2,5,8),true,(125001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 83, 13, 85, 116, 9],⟨areaIndex (0,5,8),true,(97507/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 84],⟨areaIndex (2,3,5),true,(700733/1000000)⟩⟩, .regular ⟨.polynomial 29,[117, 1, 87],⟨areaIndex (0,4,5),true,(283507/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(283507/1000000)⟩, ⟨areaIndex (2,3,5),true,(700733/1000000)⟩, ⟨areaIndex (0,5,8),true,(97507/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(125001/1000000)⟩, ⟨areaIndex (1,5,8),true,(140047/1000000)⟩, ⟨areaIndex (0,1,8),true,(106943/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(119613/1000000)⟩, ⟨areaIndex (2,8,9),false,(365547/500000)⟩, ⟨areaIndex (4,5,7),false,(540503/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(633259/1000000)⟩, ⟨areaIndex (2,5,7),true,(37761/250000)⟩, ⟨areaIndex (1,5,7),true,(347553/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[14, 116, 85],⟨areaIndex (0,8,9),true,(328977/1000000)⟩⟩, .regular ⟨.polynomial 17,[19, 112, 104],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 18,[110, 6, 90],⟨areaIndex (1,4,5),true,(326047/1000000)⟩⟩, .regular ⟨.polynomial 19,[106, 104, 9],⟨areaIndex (2,3,4),true,(305613/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[30, 7, 92],⟨areaIndex (2,4,5),true,(177679/500000)⟩⟩, .regular ⟨.polynomial 21,[96, 22, 91],⟨areaIndex (3,5,7),true,(153453/500000)⟩⟩,
   .regular ⟨.polynomial 22,[94, 22, 92],⟨areaIndex (4,5,7),true,(17809/62500)⟩⟩, .regular ⟨.polynomial 2,[8, 108, 110, 2, 26],⟨areaIndex (2,5,7),true,(151597/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[131, 104, 8, 4, 28],⟨areaIndex (0,3,4),true,(34107/200000)⟩⟩, .regular ⟨.polynomial 30,[9, 95, 21, 97, 17],⟨areaIndex (0,5,8),true,(98283/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 96, 2, 101, 19],⟨areaIndex (2,5,8),true,(31293/250000)⟩⟩, .regular ⟨.polynomial 24,[2, 0, 105, 69, 129, 12, 31],⟨areaIndex (0,3,8),true,(161169/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(161169/1000000)⟩, ⟨areaIndex (2,5,8),true,(31293/250000)⟩, ⟨areaIndex (0,5,8),true,(98283/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(34107/200000)⟩, ⟨areaIndex (2,5,7),true,(151597/1000000)⟩, ⟨areaIndex (4,5,7),true,(17809/62500)⟩,
   ⟨areaIndex (3,5,7),true,(153453/500000)⟩, ⟨areaIndex (2,4,5),true,(177679/500000)⟩, ⟨areaIndex (2,3,4),true,(305613/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(326047/1000000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩, ⟨areaIndex (0,8,9),true,(328977/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[10, 5, 124, 113, 34, 18, 69],⟨areaIndex (1,4,7),true,(39441/200000)⟩⟩, .regular ⟨.polynomial 25,[137, 101, 14, 131, 71, 107, 96],⟨areaIndex (2,4,8),true,(68711/500000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 4, 105],⟨areaIndex (0,3,5),true,(88113/250000)⟩⟩, .regular ⟨.polynomial 31,[133, 5, 103],⟨areaIndex (0,4,5),true,(284283/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 5, 104],⟨areaIndex (2,4,5),true,(177797/500000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (2,4,9),false,(322203/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,2,5),true,(284283/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21],⟨areaIndex (3,4,5),false,(299267/1000000)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(694387/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,3,4),false,(322203/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[105, 113, 139, 145, 153, 21, 136],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (2,3,4),false,(322203/500000)⟩, ⟨areaIndex (2,4,5),false,(694387/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(299267/1000000)⟩, ⟨areaIndex (0,2,5),true,(284283/1000000)⟩, ⟨areaIndex (1,2,5),true,(75893/250000)⟩,
   ⟨areaIndex (2,4,9),false,(322203/500000)⟩, ⟨areaIndex (2,4,5),true,(177797/500000)⟩, ⟨areaIndex (0,4,5),true,(284283/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(88113/250000)⟩, ⟨areaIndex (2,4,8),true,(68711/500000)⟩, ⟨areaIndex (1,4,7),true,(39441/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[105, 112, 14, 142, 146, 30, 18],⟨areaIndex (3,7,8),true,(1527/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[105, 128, 136, 1, 133, 11, 119],⟨areaIndex (4,7,8),true,(12369/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[104, 114, 30, 134, 2, 127, 18],⟨areaIndex (2,7,8),true,(101851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[104, 114, 133, 14, 32, 145, 26],⟨areaIndex (0,7,8),true,(148047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 34, 129, 131, 158, 157, 156],⟨areaIndex (0,1,7),true,(54893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 35, 130, 132, 9, 14, 13],⟨areaIndex (0,5,7),true,(294121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 36, 131, 133, 11, 142, 27],⟨areaIndex (1,5,7),true,(35047/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 37, 132, 134, 32, 14],⟨areaIndex (2,5,7),true,(2382/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 38, 133, 135, 89, 128],⟨areaIndex (3,5,7),false,(78973/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 39, 134, 136, 11, 12],⟨areaIndex (4,5,7),false,(537151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[12, 122, 23, 20, 16, 106],⟨areaIndex (2,8,9),false,(29139/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 120, 132, 8, 31, 129, 128],⟨areaIndex (3,4,7),true,(120143/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(120143/1000000)⟩, ⟨areaIndex (2,8,9),false,(29139/40000)⟩, ⟨areaIndex (4,5,7),false,(537151/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(78973/125000)⟩, ⟨areaIndex (2,5,7),true,(2382/15625)⟩, ⟨areaIndex (1,5,7),true,(35047/100000)⟩,
   ⟨areaIndex (0,5,7),true,(294121/1000000)⟩, ⟨areaIndex (0,1,7),true,(54893/500000)⟩, ⟨areaIndex (0,7,8),true,(148047/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(101851/1000000)⟩, ⟨areaIndex (4,7,8),true,(12369/125000)⟩, ⟨areaIndex (3,7,8),true,(1527/12500)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 122, 11, 127, 165, 163, 7],⟨areaIndex (0,1,8),true,(106989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 123, 12, 128, 149, 6],⟨areaIndex (1,5,8),true,(140803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 124, 13, 129, 39, 6],⟨areaIndex (2,5,8),true,(12559/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 125, 13, 127, 23, 9],⟨areaIndex (0,5,8),true,(50071/500000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 126],⟨areaIndex (2,3,5),true,(701701/1000000)⟩⟩, .regular ⟨.polynomial 29,[159, 1, 129],⟨areaIndex (0,4,5),true,(143071/500000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 158, 127],⟨areaIndex (0,8,9),true,(334047/1000000)⟩⟩, .regular ⟨.polynomial 17,[19, 154, 146],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[152, 6, 132],⟨areaIndex (1,4,5),true,(326803/1000000)⟩⟩, .regular ⟨.polynomial 19,[148, 146, 9],⟨areaIndex (2,3,4),true,(306143/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[32, 7, 134],⟨areaIndex (2,4,5),true,(89003/250000)⟩⟩, .regular ⟨.polynomial 21,[138, 22, 133],⟨areaIndex (3,5,7),true,(963/3125)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(963/3125)⟩, ⟨areaIndex (2,4,5),true,(89003/250000)⟩, ⟨areaIndex (2,3,4),true,(306143/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(326803/1000000)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩, ⟨areaIndex (0,8,9),true,(334047/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(143071/500000)⟩, ⟨areaIndex (2,3,5),true,(701701/1000000)⟩, ⟨areaIndex (0,5,8),true,(50071/500000)⟩,
   ⟨areaIndex (2,5,8),true,(12559/100000)⟩, ⟨areaIndex (1,5,8),true,(140803/1000000)⟩, ⟨areaIndex (0,1,8),true,(106989/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[136, 22, 134],⟨areaIndex (4,5,7),true,(35619/125000)⟩⟩, .regular ⟨.polynomial 2,[8, 150, 152, 2, 26],⟨areaIndex (2,5,7),true,(19081/125000)⟩⟩,
   .regular ⟨.polynomial 23,[173, 146, 8, 4, 28],⟨areaIndex (0,3,4),true,(43187/250000)⟩⟩, .regular ⟨.polynomial 30,[9, 137, 21, 139, 17],⟨areaIndex (0,5,8),true,(6279/62500)⟩⟩,
   .regular ⟨.polynomial 4,[11, 138, 2, 143, 19],⟨areaIndex (2,5,8),true,(62881/500000)⟩⟩, .regular ⟨.polynomial 24,[2, 0, 147, 33, 171, 12, 31],⟨areaIndex (0,3,8),true,(8167/50000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 5, 166, 155, 35, 18, 111],⟨areaIndex (1,4,7),true,(3091/15625)⟩⟩, .regular ⟨.polynomial 25,[179, 143, 14, 173, 35, 149, 138],⟨areaIndex (2,4,8),true,(69041/500000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 4, 147],⟨areaIndex (0,3,5),true,(89201/250000)⟩⟩, .regular ⟨.polynomial 31,[175, 5, 145],⟨areaIndex (0,4,5),true,(4476/15625)⟩⟩,
   .regular ⟨.polynomial 27,[2, 5, 146],⟨areaIndex (2,4,5),true,(89211/250000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (2,4,9),false,(160789/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(160789/250000)⟩, ⟨areaIndex (2,4,5),true,(89211/250000)⟩, ⟨areaIndex (0,4,5),true,(4476/15625)⟩,
   ⟨areaIndex (0,3,5),true,(89201/250000)⟩, ⟨areaIndex (2,4,8),true,(69041/500000)⟩, ⟨areaIndex (1,4,7),true,(3091/15625)⟩,
   ⟨areaIndex (0,3,8),true,(8167/50000)⟩, ⟨areaIndex (2,5,8),true,(62881/500000)⟩, ⟨areaIndex (0,5,8),true,(6279/62500)⟩,
   ⟨areaIndex (0,3,4),true,(43187/250000)⟩, ⟨areaIndex (2,5,7),true,(19081/125000)⟩, ⟨areaIndex (4,5,7),true,(35619/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 12,[16],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,2,5),true,(4476/15625)⟩⟩,
   .regular ⟨.polynomial 14,[21],⟨areaIndex (3,4,5),false,(298299/1000000)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(693857/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,3,4),false,(160789/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[147, 155, 181, 187, 195, 21, 178],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[147, 154, 14, 184, 188, 30, 18],⟨areaIndex (3,7,8),true,(24491/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[147, 170, 178, 1, 175, 11, 161],⟨areaIndex (4,7,8),true,(99041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[146, 156, 30, 176, 2, 169, 18],⟨areaIndex (2,7,8),true,(101967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[146, 156, 175, 14, 32, 187, 26],⟨areaIndex (0,7,8),true,(74687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 34, 171, 173, 200, 199, 198],⟨areaIndex (0,1,7),true,(54909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 35, 172, 174, 9, 14, 13],⟨areaIndex (0,5,7),true,(59327/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(59327/200000)⟩, ⟨areaIndex (0,1,7),true,(54909/500000)⟩, ⟨areaIndex (0,7,8),true,(74687/500000)⟩,
   ⟨areaIndex (2,7,8),true,(101967/1000000)⟩, ⟨areaIndex (4,7,8),true,(99041/1000000)⟩, ⟨areaIndex (3,7,8),true,(24491/200000)⟩,
   ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (2,3,4),false,(160789/250000)⟩, ⟨areaIndex (2,4,5),false,(693857/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(298299/1000000)⟩, ⟨areaIndex (0,2,5),true,(4476/15625)⟩, ⟨areaIndex (1,2,5),true,(303879/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 36, 173, 175, 11, 184, 27],⟨areaIndex (1,5,7),true,(350889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 37, 174, 176, 32, 14],⟨areaIndex (2,5,7),true,(30613/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 38, 175, 177, 131, 170],⟨areaIndex (3,5,7),false,(631249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 39, 176, 178, 11, 12],⟨areaIndex (4,5,7),false,(536329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[12, 164, 23, 20, 16, 148],⟨areaIndex (2,8,9),false,(90989/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 162, 174, 8, 31, 171, 170],⟨areaIndex (3,4,7),true,(120231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 164, 11, 169, 207, 205, 7],⟨areaIndex (0,1,8),true,(53503/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 165, 12, 170, 191, 6],⟨areaIndex (1,5,8),true,(17623/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 166, 13, 171, 39, 6],⟨areaIndex (2,5,8),true,(12593/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 167, 13, 169, 23, 9],⟨areaIndex (0,5,8),true,(101109/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 168],⟨areaIndex (2,3,5),true,(701817/1000000)⟩⟩, .regular ⟨.polynomial 29,[201, 1, 171],⟨areaIndex (0,4,5),true,(287109/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(287109/1000000)⟩, ⟨areaIndex (2,3,5),true,(701817/1000000)⟩, ⟨areaIndex (0,5,8),true,(101109/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(12593/100000)⟩, ⟨areaIndex (1,5,8),true,(17623/125000)⟩, ⟨areaIndex (0,1,8),true,(53503/500000)⟩,
   ⟨areaIndex (3,4,7),true,(120231/1000000)⟩, ⟨areaIndex (2,8,9),false,(90989/125000)⟩, ⟨areaIndex (4,5,7),false,(536329/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(631249/1000000)⟩, ⟨areaIndex (2,5,7),true,(30613/200000)⟩, ⟨areaIndex (1,5,7),true,(350889/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 16,[14, 200, 169],⟨areaIndex (0,8,9),true,(167687/500000)⟩⟩, .regular ⟨.polynomial 17,[19, 196, 188],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 18,[194, 6, 174],⟨areaIndex (1,4,5),true,(40873/125000)⟩⟩, .regular ⟨.polynomial 19,[190, 188, 9],⟨areaIndex (2,3,4),true,(306231/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[32, 7, 176],⟨areaIndex (2,4,5),true,(89253/250000)⟩⟩, .regular ⟨.polynomial 21,[180, 22, 175],⟨areaIndex (3,5,7),true,(61691/200000)⟩⟩,
   .regular ⟨.polynomial 22,[178, 22, 176],⟨areaIndex (4,5,7),true,(285041/1000000)⟩⟩, .regular ⟨.polynomial 2,[8, 192, 194, 2, 26],⟨areaIndex (2,5,7),true,(76553/500000)⟩⟩,
   .regular ⟨.polynomial 23,[215, 188, 8, 4, 28],⟨areaIndex (0,3,4),true,(173343/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 179, 21, 181, 17],⟨areaIndex (0,5,8),true,(101221/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 180, 2, 185, 19],⟨areaIndex (2,5,8),true,(125953/1000000)⟩⟩, .regular ⟨.polynomial 24,[2, 0, 189, 33, 213, 12, 31],⟨areaIndex (0,3,8),true,(20491/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(20491/125000)⟩, ⟨areaIndex (2,5,8),true,(125953/1000000)⟩, ⟨areaIndex (0,5,8),true,(101221/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(173343/1000000)⟩, ⟨areaIndex (2,5,7),true,(76553/500000)⟩, ⟨areaIndex (4,5,7),true,(285041/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(61691/200000)⟩, ⟨areaIndex (2,4,5),true,(89253/250000)⟩, ⟨areaIndex (2,3,4),true,(306231/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(40873/125000)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,8,9),true,(167687/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 9,[10, 5, 208, 197, 35, 18, 153],⟨areaIndex (1,4,7),true,(39587/200000)⟩⟩, .regular ⟨.polynomial 25,[221, 185, 14, 215, 35, 191, 180],⟨areaIndex (2,4,8),true,(5533/40000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 4, 189],⟨areaIndex (0,3,5),true,(358149/1000000)⟩⟩, .regular ⟨.polynomial 31,[217, 5, 187],⟨areaIndex (0,4,5),true,(287221/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 5, 188],⟨areaIndex (2,4,5),true,(178639/500000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (2,4,9),false,(321361/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,2,5),true,(287221/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21],⟨areaIndex (3,4,5),false,(298183/1000000)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(693769/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,3,4),false,(321361/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[189, 197, 223, 229, 237, 21, 220],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (2,3,4),false,(321361/500000)⟩, ⟨areaIndex (2,4,5),false,(693769/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(298183/1000000)⟩, ⟨areaIndex (0,2,5),true,(287221/1000000)⟩, ⟨areaIndex (1,2,5),true,(60783/200000)⟩,
   ⟨areaIndex (2,4,9),false,(321361/500000)⟩, ⟨areaIndex (2,4,5),true,(178639/500000)⟩, ⟨areaIndex (0,4,5),true,(287221/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(358149/1000000)⟩, ⟨areaIndex (2,4,8),true,(5533/40000)⟩, ⟨areaIndex (1,4,7),true,(39587/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[189, 196, 14, 226, 230, 30, 18],⟨areaIndex (3,7,8),true,(122529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[189, 212, 220, 1, 217, 11, 203],⟨areaIndex (4,7,8),true,(99073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[188, 198, 30, 218, 2, 211, 18],⟨areaIndex (2,7,8),true,(1594/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[188, 198, 217, 14, 32, 229, 26],⟨areaIndex (0,7,8),true,(149709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 34, 213, 215, 242, 241, 240],⟨areaIndex (0,1,7),true,(10983/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 35, 214, 216, 9, 14, 13],⟨areaIndex (0,5,7),true,(74371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 36, 215, 217, 11, 226, 27],⟨areaIndex (1,5,7),true,(87743/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 37, 216, 218, 32, 14],⟨areaIndex (2,5,7),true,(153247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 38, 217, 219, 173, 212],⟨areaIndex (3,5,7),false,(631063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 39, 218, 220, 11, 12],⟨areaIndex (4,5,7),false,(536143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[12, 206, 23, 20, 16, 190],⟨areaIndex (2,8,9),false,(727743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 204, 216, 8, 31, 213, 212],⟨areaIndex (3,4,7),true,(120249/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(120249/1000000)⟩, ⟨areaIndex (2,8,9),false,(727743/1000000)⟩, ⟨areaIndex (4,5,7),false,(536143/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(631063/1000000)⟩, ⟨areaIndex (2,5,7),true,(153247/1000000)⟩, ⟨areaIndex (1,5,7),true,(87743/250000)⟩,
   ⟨areaIndex (0,5,7),true,(74371/250000)⟩, ⟨areaIndex (0,1,7),true,(10983/100000)⟩, ⟨areaIndex (0,7,8),true,(149709/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(1594/15625)⟩, ⟨areaIndex (4,7,8),true,(99073/1000000)⟩, ⟨areaIndex (3,7,8),true,(122529/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 206, 11, 211, 249, 247, 7],⟨areaIndex (0,1,8),true,(26753/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 207, 12, 212, 233, 6],⟨areaIndex (1,5,8),true,(70519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 208, 13, 213, 39, 6],⟨areaIndex (2,5,8),true,(126011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 209, 13, 211, 23, 9],⟨areaIndex (0,5,8),true,(101423/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 210],⟨areaIndex (2,3,5),true,(350933/500000)⟩⟩, .regular ⟨.polynomial 29,[243, 1, 213],⟨areaIndex (0,4,5),true,(287423/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 242, 211],⟨areaIndex (0,8,9),true,(335709/1000000)⟩⟩, .regular ⟨.polynomial 17,[19, 238, 230],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[236, 6, 216],⟨areaIndex (1,4,5),true,(163519/500000)⟩⟩, .regular ⟨.polynomial 19,[232, 230, 9],⟨areaIndex (2,3,4),true,(306249/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[32, 7, 218],⟨areaIndex (2,4,5),true,(44667/125000)⟩⟩, .regular ⟨.polynomial 21,[222, 22, 217],⟨areaIndex (3,5,7),true,(308529/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(308529/1000000)⟩, ⟨areaIndex (2,4,5),true,(44667/125000)⟩, ⟨areaIndex (2,3,4),true,(306249/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(163519/500000)⟩, ⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,8,9),true,(335709/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(287423/1000000)⟩, ⟨areaIndex (2,3,5),true,(350933/500000)⟩, ⟨areaIndex (0,5,8),true,(101423/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(126011/1000000)⟩, ⟨areaIndex (1,5,8),true,(70519/500000)⟩, ⟨areaIndex (0,1,8),true,(26753/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[220, 22, 218],⟨areaIndex (4,5,7),true,(285073/1000000)⟩⟩, .regular ⟨.polynomial 2,[8, 234, 236, 2, 26],⟨areaIndex (2,5,7),true,(153263/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[257, 230, 8, 4, 28],⟨areaIndex (0,3,4),true,(173511/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 221, 21, 223, 17],⟨areaIndex (0,5,8),true,(50729/500000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 222, 2, 227, 19],⟨areaIndex (2,5,8),true,(6301/50000)⟩⟩, .regular ⟨.polynomial 24,[2, 0, 231, 33, 255, 12, 31],⟨areaIndex (0,3,8),true,(20513/125000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 5, 250, 239, 35, 18, 195],⟨areaIndex (1,4,7),true,(98979/500000)⟩⟩, .regular ⟨.polynomial 25,[263, 227, 14, 257, 35, 233, 222],⟨areaIndex (2,4,8),true,(13841/100000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 4, 231],⟨areaIndex (0,3,5),true,(179281/500000)⟩⟩, .regular ⟨.polynomial 31,[259, 5, 229],⟨areaIndex (0,4,5),true,(143729/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 5, 230],⟨areaIndex (2,4,5),true,(35743/100000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (2,4,9),false,(64257/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(64257/100000)⟩, ⟨areaIndex (2,4,5),true,(35743/100000)⟩, ⟨areaIndex (0,4,5),true,(143729/500000)⟩,
   ⟨areaIndex (0,3,5),true,(179281/500000)⟩, ⟨areaIndex (2,4,8),true,(13841/100000)⟩, ⟨areaIndex (1,4,7),true,(98979/500000)⟩,
   ⟨areaIndex (0,3,8),true,(20513/125000)⟩, ⟨areaIndex (2,5,8),true,(6301/50000)⟩, ⟨areaIndex (0,5,8),true,(50729/500000)⟩,
   ⟨areaIndex (0,3,4),true,(173511/1000000)⟩, ⟨areaIndex (2,5,7),true,(153263/1000000)⟩, ⟨areaIndex (4,5,7),true,(285073/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 12,[16],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,2,5),true,(143729/500000)⟩⟩,
   .regular ⟨.polynomial 14,[21],⟨areaIndex (3,4,5),false,(149067/500000)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(693751/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,3,4),false,(64257/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[231, 239, 265, 271, 279, 21, 262],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[231, 238, 14, 268, 272, 30, 18],⟨areaIndex (3,7,8),true,(122549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[231, 254, 262, 1, 259, 11, 245],⟨areaIndex (4,7,8),true,(19817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[230, 240, 30, 260, 2, 253, 18],⟨areaIndex (2,7,8),true,(6377/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[230, 240, 259, 14, 32, 271, 26],⟨areaIndex (0,7,8),true,(4681/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 34, 255, 257, 284, 283, 282],⟨areaIndex (0,1,7),true,(54917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 35, 256, 258, 9, 14, 13],⟨areaIndex (0,5,7),true,(74437/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(74437/250000)⟩, ⟨areaIndex (0,1,7),true,(54917/500000)⟩, ⟨areaIndex (0,7,8),true,(4681/31250)⟩,
   ⟨areaIndex (2,7,8),true,(6377/62500)⟩, ⟨areaIndex (4,7,8),true,(19817/200000)⟩, ⟨areaIndex (3,7,8),true,(122549/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (2,3,4),false,(64257/100000)⟩, ⟨areaIndex (2,4,5),false,(693751/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(149067/500000)⟩, ⟨areaIndex (0,2,5),true,(143729/500000)⟩, ⟨areaIndex (1,2,5),true,(303919/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 36, 257, 259, 11, 268, 27],⟨areaIndex (1,5,7),true,(175497/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 37, 258, 260, 32, 14],⟨areaIndex (2,5,7),true,(153313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 38, 259, 261, 215, 254],⟨areaIndex (3,5,7),false,(315499/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 39, 260, 262, 11, 12],⟨areaIndex (4,5,7),false,(268043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[12, 248, 23, 20, 16, 232],⟨areaIndex (2,8,9),false,(727687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 246, 258, 8, 31, 255, 254],⟨areaIndex (3,4,7),true,(120253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 248, 11, 253, 291, 289, 7],⟨areaIndex (0,1,8),true,(53507/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 249, 12, 254, 275, 6],⟨areaIndex (1,5,8),true,(2204/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 250, 13, 255, 39, 6],⟨areaIndex (2,5,8),true,(126041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 251, 13, 253, 23, 9],⟨areaIndex (0,5,8),true,(101521/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 252],⟨areaIndex (2,3,5),true,(350941/500000)⟩⟩, .regular ⟨.polynomial 29,[285, 1, 255],⟨areaIndex (0,4,5),true,(287521/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(287521/1000000)⟩, ⟨areaIndex (2,3,5),true,(350941/500000)⟩, ⟨areaIndex (0,5,8),true,(101521/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(126041/1000000)⟩, ⟨areaIndex (1,5,8),true,(2204/15625)⟩, ⟨areaIndex (0,1,8),true,(53507/500000)⟩,
   ⟨areaIndex (3,4,7),true,(120253/1000000)⟩, ⟨areaIndex (2,8,9),false,(727687/1000000)⟩, ⟨areaIndex (4,5,7),false,(268043/500000)⟩,
   ⟨areaIndex (3,5,7),false,(315499/500000)⟩, ⟨areaIndex (2,5,7),true,(153313/1000000)⟩, ⟨areaIndex (1,5,7),true,(175497/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 16,[14, 284, 253],⟨areaIndex (0,8,9),true,(20987/62500)⟩⟩, .regular ⟨.polynomial 17,[19, 280, 272],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 18,[278, 6, 258],⟨areaIndex (1,4,5),true,(20441/62500)⟩⟩, .regular ⟨.polynomial 19,[274, 272, 9],⟨areaIndex (2,3,4),true,(306253/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[32, 7, 260],⟨areaIndex (2,4,5),true,(357451/1000000)⟩⟩, .regular ⟨.polynomial 21,[264, 22, 259],⟨areaIndex (3,5,7),true,(308549/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[262, 22, 260],⟨areaIndex (4,5,7),true,(57017/200000)⟩⟩, .regular ⟨.polynomial 2,[8, 276, 278, 2, 26],⟨areaIndex (2,5,7),true,(76659/500000)⟩⟩,
   .regular ⟨.polynomial 23,[299, 272, 8, 4, 28],⟨areaIndex (0,3,4),true,(4339/25000)⟩⟩, .regular ⟨.polynomial 30,[9, 263, 21, 265, 17],⟨areaIndex (0,5,8),true,(25383/250000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 264, 2, 269, 19],⟨areaIndex (2,5,8),true,(31511/250000)⟩⟩, .regular ⟨.polynomial 24,[2, 0, 273, 33, 297, 12, 31],⟨areaIndex (0,3,8),true,(82079/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(82079/500000)⟩, ⟨areaIndex (2,5,8),true,(31511/250000)⟩, ⟨areaIndex (0,5,8),true,(25383/250000)⟩,
   ⟨areaIndex (0,3,4),true,(4339/25000)⟩, ⟨areaIndex (2,5,7),true,(76659/500000)⟩, ⟨areaIndex (4,5,7),true,(57017/200000)⟩,
   ⟨areaIndex (3,5,7),true,(308549/1000000)⟩, ⟨areaIndex (2,4,5),true,(357451/1000000)⟩, ⟨areaIndex (2,3,4),true,(306253/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(20441/62500)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩, ⟨areaIndex (0,8,9),true,(20987/62500)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 9,[10, 5, 292, 281, 35, 18, 237],⟨areaIndex (1,4,7),true,(49491/250000)⟩⟩, .regular ⟨.polynomial 25,[305, 269, 14, 299, 35, 275, 264],⟨areaIndex (2,4,8),true,(138437/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 4, 273],⟨areaIndex (0,3,5),true,(35869/100000)⟩⟩, .regular ⟨.polynomial 31,[301, 5, 271],⟨areaIndex (0,4,5),true,(71883/250000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 5, 272],⟨areaIndex (2,4,5),true,(357481/1000000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (2,4,9),false,(642519/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[16],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,2,5),true,(71883/250000)⟩⟩,
   .regular ⟨.polynomial 14,[21],⟨areaIndex (3,4,5),false,(149059/500000)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(693747/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,3,4),false,(642519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[272, 279, 13, 309, 313, 29, 17],⟨areaIndex (3,7,8),true,(61277/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(61277/500000)⟩, ⟨areaIndex (2,3,4),false,(642519/1000000)⟩, ⟨areaIndex (2,4,5),false,(693747/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(149059/500000)⟩, ⟨areaIndex (0,2,5),true,(71883/250000)⟩, ⟨areaIndex (1,2,5),true,(3799/12500)⟩,
   ⟨areaIndex (2,4,9),false,(642519/1000000)⟩, ⟨areaIndex (2,4,5),true,(357481/1000000)⟩, ⟨areaIndex (0,4,5),true,(71883/250000)⟩,
   ⟨areaIndex (0,3,5),true,(35869/100000)⟩, ⟨areaIndex (2,4,8),true,(138437/1000000)⟩, ⟨areaIndex (1,4,7),true,(49491/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[272, 295, 303, 42, 300, 10, 286],⟨areaIndex (4,7,8),true,(6193/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[271, 281, 29, 301, 43, 294, 17],⟨areaIndex (2,7,8),true,(51019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[271, 281, 300, 13, 31, 312, 25],⟨areaIndex (0,7,8),true,(149813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 33, 296, 298, 325, 324, 323],⟨areaIndex (0,1,7),true,(21967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 34, 297, 299, 8, 13, 12],⟨areaIndex (0,5,7),true,(297831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 35, 298, 300, 10, 309, 26],⟨areaIndex (1,5,7),true,(351001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 36, 299, 301, 31, 13],⟨areaIndex (2,5,7),true,(30667/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 37, 300, 302, 256, 295],⟨areaIndex (3,5,7),false,(9859/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 38, 301, 303, 10, 11],⟨areaIndex (4,5,7),false,(134017/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 289, 22, 19, 15, 273],⟨areaIndex (2,8,9),false,(181917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 287, 299, 8, 30, 296, 295],⟨areaIndex (3,4,7),true,(60127/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 289, 11, 294, 315, 5],⟨areaIndex (1,5,8),true,(70531/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(70531/500000)⟩, ⟨areaIndex (3,4,7),true,(60127/500000)⟩, ⟨areaIndex (2,8,9),false,(181917/250000)⟩,
   ⟨areaIndex (4,5,7),false,(134017/250000)⟩, ⟨areaIndex (3,5,7),false,(9859/15625)⟩, ⟨areaIndex (2,5,7),true,(30667/200000)⟩,
   ⟨areaIndex (1,5,7),true,(351001/1000000)⟩, ⟨areaIndex (0,5,7),true,(297831/1000000)⟩, ⟨areaIndex (0,1,7),true,(21967/200000)⟩,
   ⟨areaIndex (0,7,8),true,(149813/1000000)⟩, ⟨areaIndex (2,7,8),true,(51019/500000)⟩, ⟨areaIndex (4,7,8),true,(6193/62500)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 290, 12, 295, 37, 5],⟨areaIndex (2,5,8),true,(126051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 291, 12, 293, 21, 8],⟨areaIndex (0,5,8),true,(101551/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 292],⟨areaIndex (2,3,5),true,(10967/15625)⟩⟩, .regular ⟨.polynomial 29,[325, 1, 295],⟨areaIndex (0,4,5),true,(287551/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 324, 293],⟨areaIndex (0,8,9),true,(335813/1000000)⟩⟩, .regular ⟨.polynomial 18,[317, 5, 297],⟨areaIndex (1,4,5),true,(163531/500000)⟩⟩,
   .regular ⟨.polynomial 19,[313, 311, 7],⟨areaIndex (2,3,4),true,(153127/500000)⟩⟩, .regular ⟨.polynomial 20,[29, 6, 299],⟨areaIndex (2,4,5),true,(22343/62500)⟩⟩,
   .regular ⟨.polynomial 21,[303, 20, 298],⟨areaIndex (3,5,7),true,(154277/500000)⟩⟩, .regular ⟨.polynomial 22,[301, 20, 299],⟨areaIndex (4,5,7),true,(8909/31250)⟩⟩,
   .regular ⟨.polynomial 2,[7, 315, 317, 2, 23],⟨areaIndex (2,5,7),true,(153337/1000000)⟩⟩, .regular ⟨.polynomial 23,[338, 311, 7, 4, 25],⟨areaIndex (0,3,4),true,(6943/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(6943/40000)⟩, ⟨areaIndex (2,5,7),true,(153337/1000000)⟩, ⟨areaIndex (4,5,7),true,(8909/31250)⟩,
   ⟨areaIndex (3,5,7),true,(154277/500000)⟩, ⟨areaIndex (2,4,5),true,(22343/62500)⟩, ⟨areaIndex (2,3,4),true,(153127/500000)⟩,
   ⟨areaIndex (1,4,5),true,(163531/500000)⟩, ⟨areaIndex (0,8,9),true,(335813/1000000)⟩, ⟨areaIndex (0,4,5),true,(287551/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(10967/15625)⟩, ⟨areaIndex (0,5,8),true,(101551/1000000)⟩, ⟨areaIndex (2,5,8),true,(126051/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[8, 302, 19, 304, 15],⟨areaIndex (0,5,8),true,(20311/200000)⟩⟩, .regular ⟨.polynomial 4,[10, 303, 2, 308, 17],⟨areaIndex (2,5,8),true,(31513/250000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 0, 312, 30, 336, 11, 28],⟨areaIndex (0,3,8),true,(82087/500000)⟩⟩, .regular ⟨.polynomial 9,[49, 5, 331, 320, 32, 16, 276],⟨areaIndex (1,4,7),true,(98983/500000)⟩⟩,
   .regular ⟨.polynomial 25,[344, 308, 13, 338, 32, 314, 303],⟨areaIndex (2,4,8),true,(27689/200000)⟩⟩, .regular ⟨.polynomial 26,[2, 4, 312],⟨areaIndex (0,3,5),true,(358729/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[340, 5, 310],⟨areaIndex (0,4,5),true,(57511/200000)⟩⟩, .regular ⟨.polynomial 27,[2, 5, 311],⟨areaIndex (2,4,5),true,(357497/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[0],⟨areaIndex (2,4,9),false,(642503/1000000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (0,2,5),true,(57511/200000)⟩⟩,
   .regular ⟨.polynomial 14,[19],⟨areaIndex (3,4,5),false,(4658/15625)⟩⟩, .regular ⟨.polynomial 28,[16],⟨areaIndex (2,4,5),false,(346873/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(346873/500000)⟩, ⟨areaIndex (3,4,5),false,(4658/15625)⟩, ⟨areaIndex (0,2,5),true,(57511/200000)⟩,
   ⟨areaIndex (2,4,9),false,(642503/1000000)⟩, ⟨areaIndex (2,4,5),true,(357497/1000000)⟩, ⟨areaIndex (0,4,5),true,(57511/200000)⟩,
   ⟨areaIndex (0,3,5),true,(358729/1000000)⟩, ⟨areaIndex (2,4,8),true,(27689/200000)⟩, ⟨areaIndex (1,4,7),true,(98983/500000)⟩,
   ⟨areaIndex (0,3,8),true,(82087/500000)⟩, ⟨areaIndex (2,5,8),true,(31513/250000)⟩, ⟨areaIndex (0,5,8),true,(20311/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(642503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[310, 317, 12, 347, 351, 26, 16],⟨areaIndex (3,7,8),true,(30639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[310, 333, 341, 80, 338, 9, 324],⟨areaIndex (4,7,8),true,(99089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[309, 319, 27, 339, 81, 332, 16],⟨areaIndex (2,7,8),true,(2551/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[309, 319, 338, 12, 69, 350, 23],⟨areaIndex (0,7,8),true,(74909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 30, 334, 336, 7, 11, 10],⟨areaIndex (0,5,7),true,(297857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 31, 335, 337, 47, 346, 24],⟨areaIndex (1,5,7),true,(351003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 32, 336, 338, 28, 11],⟨areaIndex (2,5,7),true,(76671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 33, 337, 339, 293, 332],⟨areaIndex (3,5,7),false,(630969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 34, 338, 340, 9, 10],⟨areaIndex (4,5,7),false,(536063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[10, 326, 20, 17, 13, 310],⟨areaIndex (2,8,9),false,(363831/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 324, 336, 7, 28, 333, 332],⟨areaIndex (3,4,7),true,(24051/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(24051/200000)⟩, ⟨areaIndex (2,8,9),false,(363831/500000)⟩, ⟨areaIndex (4,5,7),false,(536063/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(630969/1000000)⟩, ⟨areaIndex (2,5,7),true,(76671/500000)⟩, ⟨areaIndex (1,5,7),true,(351003/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(297857/1000000)⟩, ⟨areaIndex (0,7,8),true,(74909/500000)⟩, ⟨areaIndex (2,7,8),true,(2551/25000)⟩,
   ⟨areaIndex (4,7,8),true,(99089/1000000)⟩, ⟨areaIndex (3,7,8),true,(30639/250000)⟩, ⟨areaIndex (2,3,4),false,(642503/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 326, 10, 331, 369, 367, 44],⟨areaIndex (0,1,8),true,(21403/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 327, 11, 332, 353, 6],⟨areaIndex (1,5,8),true,(141063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 328, 12, 333, 35, 6],⟨areaIndex (2,5,8),true,(63027/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 329, 12, 331, 20, 9],⟨areaIndex (0,5,8),true,(101561/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 330],⟨areaIndex (2,3,5),true,(70189/100000)⟩⟩, .regular ⟨.polynomial 29,[363, 1, 333],⟨areaIndex (0,4,5),true,(287561/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 362, 331],⟨areaIndex (0,8,9),true,(167909/500000)⟩⟩, .regular ⟨.polynomial 19,[350, 348, 7],⟨areaIndex (2,3,4),true,(61251/200000)⟩⟩,
   .regular ⟨.polynomial 21,[339, 18, 334],⟨areaIndex (3,5,7),true,(77139/250000)⟩⟩, .regular ⟨.polynomial 23,[372, 345, 3, 1, 21],⟨areaIndex (0,3,4),true,(8679/50000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 336, 16, 338, 12],⟨areaIndex (0,5,8),true,(50781/500000)⟩⟩, .regular ⟨.polynomial 24,[1, 8, 345, 25, 369, 6, 23],⟨areaIndex (0,3,8),true,(164179/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(164179/1000000)⟩, ⟨areaIndex (0,5,8),true,(50781/500000)⟩, ⟨areaIndex (0,3,4),true,(8679/50000)⟩,
   ⟨areaIndex (3,5,7),true,(77139/250000)⟩, ⟨areaIndex (2,3,4),true,(61251/200000)⟩, ⟨areaIndex (0,8,9),true,(167909/500000)⟩,
   ⟨areaIndex (0,4,5),true,(287561/1000000)⟩, ⟨areaIndex (2,3,5),true,(70189/100000)⟩, ⟨areaIndex (0,5,8),true,(101561/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(63027/500000)⟩, ⟨areaIndex (1,5,8),true,(141063/1000000)⟩, ⟨areaIndex (0,1,8),true,(21403/200000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 25,[376, 340, 7, 370, 26, 346, 335],⟨areaIndex (2,4,8),true,(8653/62500)⟩⟩, .regular ⟨.polynomial 26,[1, 2, 344],⟨areaIndex (0,3,5),true,(358741/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[372, 3, 342],⟨areaIndex (0,4,5),true,(143781/500000)⟩⟩, .regular ⟨.polynomial 27,[2, 12, 343],⟨areaIndex (2,4,5),true,(178751/500000)⟩⟩,
   .regular ⟨.polynomial 13,[1],⟨areaIndex (0,2,5),true,(143781/500000)⟩⟩, .regular ⟨.polynomial 14,[12],⟨areaIndex (3,4,5),false,(29811/100000)⟩⟩,
   .regular ⟨.polynomial 28,[10],⟨areaIndex (2,4,5),false,(138749/200000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(321249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[340, 363, 371, 110, 368, 7, 354],⟨areaIndex (4,7,8),true,(9909/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[339, 349, 19, 369, 111, 362, 25],⟨areaIndex (2,7,8),true,(102041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[339, 349, 368, 42, 21, 380, 15],⟨areaIndex (0,7,8),true,(7491/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[3, 23, 364, 366, 6, 9, 8],⟨areaIndex (0,5,7),true,(37233/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(37233/125000)⟩, ⟨areaIndex (0,7,8),true,(7491/50000)⟩, ⟨areaIndex (2,7,8),true,(102041/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(9909/100000)⟩, ⟨areaIndex (2,3,4),false,(321249/500000)⟩, ⟨areaIndex (2,4,5),false,(138749/200000)⟩,
   ⟨areaIndex (3,4,5),false,(29811/100000)⟩, ⟨areaIndex (0,2,5),true,(143781/500000)⟩, ⟨areaIndex (2,4,5),true,(178751/500000)⟩,
   ⟨areaIndex (0,4,5),true,(143781/500000)⟩, ⟨areaIndex (0,3,5),true,(358741/1000000)⟩, ⟨areaIndex (2,4,8),true,(8653/62500)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 24, 365, 367, 19, 8],⟨areaIndex (2,5,7),true,(2396/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 25, 366, 368, 322, 361],⟨areaIndex (3,5,7),false,(630967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 26, 367, 369, 7, 8],⟨areaIndex (4,5,7),false,(26803/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 353, 37, 358, 22, 2],⟨areaIndex (2,5,8),true,(25211/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[1, 354, 7, 356, 13, 4],⟨areaIndex (0,5,8),true,(25391/250000)⟩⟩, .regular ⟨.polynomial 15,[7, 355],⟨areaIndex (2,3,5),true,(701891/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[388, 1, 358],⟨areaIndex (0,4,5),true,(71891/250000)⟩⟩, .regular ⟨.polynomial 16,[8, 387, 356],⟨areaIndex (0,8,9),true,(16791/50000)⟩⟩,
   .regular ⟨.polynomial 23,[395, 368, 1, 24, 13],⟨areaIndex (0,3,4),true,(86791/500000)⟩⟩, .regular ⟨.polynomial 24,[0, 5, 367, 16, 391, 3, 14],⟨areaIndex (0,3,8),true,(164181/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[398, 362, 4, 392, 17, 368, 357],⟨areaIndex (2,4,8),true,(138449/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 6, 366],⟨areaIndex (0,3,5),true,(71749/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(71749/200000)⟩, ⟨areaIndex (2,4,8),true,(138449/1000000)⟩, ⟨areaIndex (0,3,8),true,(164181/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(86791/500000)⟩, ⟨areaIndex (0,8,9),true,(16791/50000)⟩, ⟨areaIndex (0,4,5),true,(71891/250000)⟩,
   ⟨areaIndex (2,3,5),true,(701891/1000000)⟩, ⟨areaIndex (0,5,8),true,(25391/250000)⟩, ⟨areaIndex (2,5,8),true,(25211/200000)⟩,
   ⟨areaIndex (4,5,7),false,(26803/50000)⟩, ⟨areaIndex (3,5,7),false,(630967/1000000)⟩, ⟨areaIndex (2,5,7),true,(2396/15625)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 27,[1, 8, 364],⟨areaIndex (2,4,5),true,(5586/15625)⟩⟩, .regular ⟨.polynomial 13,[6],⟨areaIndex (0,2,5),true,(71891/250000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(10039/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 39, 380, 382, 1, 3, 8],⟨areaIndex (0,5,7),true,(297867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[13, 366, 19, 368, 9, 0],⟨areaIndex (0,5,8),true,(20313/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(20313/200000)⟩, ⟨areaIndex (0,5,7),true,(297867/1000000)⟩, ⟨areaIndex (2,3,4),false,(10039/15625)⟩,
   ⟨areaIndex (0,2,5),true,(71891/250000)⟩, ⟨areaIndex (2,4,5),true,(5586/15625)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(71891/250000)⟩, ⟨areaIndex (0,3,5),true,(71749/200000)⟩, ⟨areaIndex (0,3,8),true,(164181/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(71891/250000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(20313/200000)⟩, ⟨areaIndex (0,8,9),true,(16791/50000)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩,
   ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(61251/200000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(77139/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmStage0
