module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmmmStage0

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,5,9),false,(55802234439/62500000000)⟩, ⟨areaIndex (2,4,9),false,(10277946483/15625000000)⟩,
   ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩, ⟨areaIndex (2,3,4),false,(84218529/125000000)⟩, ⟨areaIndex (1,8,9),false,(8110986761/10000000000)⟩,
   ⟨areaIndex (1,5,9),false,(24314863871/25000000000)⟩, ⟨areaIndex (1,4,9),false,(868938273447/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(175403/200000)⟩,
   ⟨areaIndex (1,3,4),false,(766043704509/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(154378670211/200000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(24133514201/31250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(158663/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(5435783329/15625000000)⟩,
   ⟨areaIndex (0,2,3),true,(80202401449/250000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (24314863871/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (766043704509/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (158663/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 5 2 3 4 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 7 1 3 4 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 7 1 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 0 2 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,4,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,2,3) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,3,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 7 2 3 5 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,4,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 7 1 2 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 8 0 1 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 0 7 2 3 5 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 0 8 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 9 2 3 4 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,4,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[52, 37, 50, 40, 15],⟨areaIndex (1,2,5),true,(53291/500000)⟩⟩, .regular ⟨.polynomial 1,[41, 25, 38, 32, 4],⟨areaIndex (1,3,4),true,(128401/500000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 31, 38, 32, 13],⟨areaIndex (3,5,7),true,(162431/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 27, 46, 40, 11],⟨areaIndex (0,3,5),true,(55597/250000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 21, 47, 24, 4],⟨areaIndex (0,5,8),true,(59183/500000)⟩⟩, .regular ⟨.polynomial 5,[42, 22, 39, 25, 5],⟨areaIndex (1,5,8),true,(104471/500000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 23, 33, 26, 6],⟨areaIndex (2,5,8),true,(21799/100000)⟩⟩, .regular ⟨.polynomial 7,[30, 6, 33, 44, 36, 41, 11],⟨areaIndex (1,5,7),true,(1711/12500)⟩⟩,
   .regular ⟨.polynomial 8,[32, 47, 42, 37, 45, 34, 17],⟨areaIndex (2,5,7),true,(3533/25000)⟩⟩, .regular ⟨.polynomial 9,[49, 27, 46, 35, 8, 32, 12],⟨areaIndex (1,4,7),true,(149877/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 27, 40, 52, 56, 32, 24],⟨areaIndex (2,4,8),true,(21553/200000)⟩⟩, .regular ⟨.polynomial 11,[53, 6, 28],⟨areaIndex (0,4,5),true,(152183/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(152183/500000)⟩, ⟨areaIndex (2,4,8),true,(21553/200000)⟩, ⟨areaIndex (1,4,7),true,(149877/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(3533/25000)⟩, ⟨areaIndex (1,5,7),true,(1711/12500)⟩, ⟨areaIndex (2,5,8),true,(21799/100000)⟩,
   ⟨areaIndex (1,5,8),true,(104471/500000)⟩, ⟨areaIndex (0,5,8),true,(59183/500000)⟩, ⟨areaIndex (0,3,5),true,(55597/250000)⟩,
   ⟨areaIndex (3,5,7),true,(162431/1000000)⟩, ⟨areaIndex (1,3,4),true,(128401/500000)⟩, ⟨areaIndex (1,2,5),true,(53291/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 6, 29],⟨areaIndex (1,4,5),true,(197471/500000)⟩⟩, .regular ⟨.polynomial 13,[2, 6, 30],⟨areaIndex (2,4,5),true,(83751/200000)⟩⟩,
   .regular ⟨.polynomial 14,[54],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (0,2,5),true,(152183/500000)⟩⟩,
   .regular ⟨.polynomial 16,[40],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 17,[48],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,3,4),false,(116249/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[32, 38, 60, 64, 71, 59, 57],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[32, 37, 15, 62, 69, 10, 12],⟨areaIndex (1,7,8),true,(1672/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[33, 38, 16, 63, 69, 52, 51],⟨areaIndex (2,3,8),true,(161721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[30, 39, 16, 55, 2, 48, 13],⟨areaIndex (2,7,8),true,(50227/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[28, 39, 55, 2, 21, 45, 44],⟨areaIndex (3,4,7),true,(111781/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(111781/1000000)⟩, ⟨areaIndex (2,7,8),true,(50227/500000)⟩, ⟨areaIndex (2,3,8),true,(161721/500000)⟩,
   ⟨areaIndex (1,7,8),true,(1672/15625)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (2,3,4),false,(116249/200000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(152183/500000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(83751/200000)⟩, ⟨areaIndex (1,4,5),true,(197471/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 0, 50, 53, 9, 61, 11],⟨areaIndex (1,5,7),true,(349881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 42, 18, 14, 9, 13],⟨areaIndex (0,5,8),true,(65641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[8, 43, 19, 15, 64, 33, 32],⟨areaIndex (1,8,9),false,(803807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[9, 44, 20, 16, 29, 28],⟨areaIndex (2,8,9),false,(353303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 44, 53, 5, 59, 50, 49],⟨areaIndex (3,4,7),true,(2937/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[29, 46, 49, 51, 77, 76, 13],⟨areaIndex (0,2,8),true,(318523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[30, 47, 50, 52, 67, 17],⟨areaIndex (1,5,8),true,(236313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[31, 48, 51, 53, 62, 13],⟨areaIndex (2,4,8),false,(39339/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[32, 49, 52, 54, 62, 18],⟨areaIndex (2,5,8),true,(48387/200000)⟩⟩, .regular ⟨.polynomial 18,[75, 7, 50],⟨areaIndex (0,4,5),true,(158641/500000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 70, 63],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 20,[68, 4, 52],⟨areaIndex (1,4,5),true,(422313/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(422313/1000000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,4,5),true,(158641/500000)⟩,
   ⟨areaIndex (2,5,8),true,(48387/200000)⟩, ⟨areaIndex (2,4,8),false,(39339/125000)⟩, ⟨areaIndex (1,5,8),true,(236313/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(318523/1000000)⟩, ⟨areaIndex (3,4,7),true,(2937/25000)⟩, ⟨areaIndex (2,8,9),false,(353303/500000)⟩,
   ⟨areaIndex (1,8,9),false,(803807/1000000)⟩, ⟨areaIndex (0,5,8),true,(65641/500000)⟩, ⟨areaIndex (1,5,7),true,(349881/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[65, 62, 7],⟨areaIndex (2,3,4),true,(7587/25000)⟩⟩, .regular ⟨.polynomial 22,[26, 4, 54],⟨areaIndex (2,4,5),true,(4427/10000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 62, 75, 1, 21],⟨areaIndex (1,3,4),true,(185783/500000)⟩⟩, .regular ⟨.polynomial 23,[23, 63, 5, 69, 21],⟨areaIndex (0,3,5),true,(2403/6250)⟩⟩,
   .regular ⟨.polynomial 5,[77, 57, 4, 60, 40],⟨areaIndex (1,5,8),true,(9711/40000)⟩⟩, .regular ⟨.polynomial 6,[71, 58, 3, 61, 41],⟨areaIndex (2,5,8),true,(61897/250000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 59, 84, 0, 10],⟨areaIndex (0,5,8),true,(16729/100000)⟩⟩, .regular ⟨.polynomial 25,[63, 23, 1, 79, 21, 18, 26],⟨areaIndex (1,7,8),true,(203723/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[92, 61, 74, 86, 28, 66, 58],⟨areaIndex (2,4,8),true,(130099/1000000)⟩⟩, .regular ⟨.polynomial 11,[87, 2, 62],⟨areaIndex (0,4,5),true,(35329/100000)⟩⟩,
   .regular ⟨.polynomial 12,[79, 5, 63],⟨areaIndex (1,4,5),true,(17151/40000)⟩⟩, .regular ⟨.polynomial 13,[2, 5, 64],⟨areaIndex (2,4,5),true,(470687/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(470687/1000000)⟩, ⟨areaIndex (1,4,5),true,(17151/40000)⟩, ⟨areaIndex (0,4,5),true,(35329/100000)⟩,
   ⟨areaIndex (2,4,8),true,(130099/1000000)⟩, ⟨areaIndex (1,7,8),true,(203723/1000000)⟩, ⟨areaIndex (0,5,8),true,(16729/100000)⟩,
   ⟨areaIndex (2,5,8),true,(61897/250000)⟩, ⟨areaIndex (1,5,8),true,(9711/40000)⟩, ⟨areaIndex (0,3,5),true,(2403/6250)⟩,
   ⟨areaIndex (1,3,4),true,(185783/500000)⟩, ⟨areaIndex (2,4,5),true,(4427/10000)⟩, ⟨areaIndex (2,3,4),true,(7587/25000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[13],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (0,2,5),true,(35329/100000)⟩⟩,
   .regular ⟨.polynomial 17,[13],⟨areaIndex (2,4,5),false,(17413/25000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(529313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[64, 69, 9, 94, 100, 15, 82],⟨areaIndex (2,3,8),true,(342023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[26, 69, 85, 9, 14, 75, 74],⟨areaIndex (3,4,7),true,(125229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 0, 80, 83, 5, 91, 7],⟨areaIndex (1,5,7),true,(47129/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 1, 81, 84, 85, 7],⟨areaIndex (2,5,7),true,(2956/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 2, 82, 85, 39, 80],⟨areaIndex (3,5,7),false,(209311/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[40, 54, 1, 86, 22, 8],⟨areaIndex (1,2,7),true,(23559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[7, 75, 16, 13, 96, 65, 64],⟨areaIndex (1,8,9),false,(79347/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[59, 76, 79, 81, 19, 13],⟨areaIndex (0,5,8),true,(17417/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(17417/100000)⟩, ⟨areaIndex (1,8,9),false,(79347/100000)⟩, ⟨areaIndex (1,2,7),true,(23559/200000)⟩,
   ⟨areaIndex (3,5,7),false,(209311/500000)⟩, ⟨areaIndex (2,5,7),true,(2956/15625)⟩, ⟨areaIndex (1,5,7),true,(47129/125000)⟩,
   ⟨areaIndex (3,4,7),true,(125229/1000000)⟩, ⟨areaIndex (2,3,8),true,(342023/1000000)⟩, ⟨areaIndex (2,3,4),false,(529313/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(17413/25000)⟩, ⟨areaIndex (0,2,5),true,(35329/100000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[60, 77, 80, 82, 97, 13],⟨areaIndex (1,5,8),true,(244301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[61, 78, 81, 83, 91, 13],⟨areaIndex (2,5,8),true,(50839/200000)⟩⟩,
   .regular ⟨.polynomial 18,[104, 2, 79],⟨areaIndex (0,4,5),true,(36017/100000)⟩⟩, .regular ⟨.polynomial 19,[5, 99, 92],⟨areaIndex (1,2,3),true,(60759/200000)⟩⟩,
   .regular ⟨.polynomial 20,[97, 3, 81],⟨areaIndex (1,4,5),true,(430301/1000000)⟩⟩, .regular ⟨.polynomial 21,[94, 91, 11],⟨areaIndex (2,3,4),true,(311229/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 4, 83],⟨areaIndex (2,4,5),true,(238647/500000)⟩⟩, .regular ⟨.polynomial 26,[97, 93, 96, 0, 15],⟨areaIndex (2,5,7),true,(23793/125000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 92, 105, 2, 51],⟨areaIndex (1,3,4),true,(379171/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 86, 24, 93, 18],⟨areaIndex (3,4,8),true,(23417/250000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 94, 7, 100, 19],⟨areaIndex (0,3,5),true,(113727/250000)⟩⟩, .regular ⟨.polynomial 4,[0, 88, 8, 91, 71],⟨areaIndex (0,5,8),true,(192421/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(192421/1000000)⟩, ⟨areaIndex (0,3,5),true,(113727/250000)⟩, ⟨areaIndex (3,4,8),true,(23417/250000)⟩,
   ⟨areaIndex (1,3,4),true,(379171/1000000)⟩, ⟨areaIndex (2,5,7),true,(23793/125000)⟩, ⟨areaIndex (2,4,5),true,(238647/500000)⟩,
   ⟨areaIndex (2,3,4),true,(311229/1000000)⟩, ⟨areaIndex (1,4,5),true,(430301/1000000)⟩, ⟨areaIndex (1,2,3),true,(60759/200000)⟩,
   ⟨areaIndex (0,4,5),true,(36017/100000)⟩, ⟨areaIndex (2,5,8),true,(50839/200000)⟩, ⟨areaIndex (1,5,8),true,(244301/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[109, 89, 7, 92, 72],⟨areaIndex (1,5,8),true,(244661/1000000)⟩⟩, .regular ⟨.polynomial 6,[103, 90, 6, 93, 73],⟨areaIndex (2,5,8),true,(51151/200000)⟩⟩,
   .regular ⟨.polynomial 28,[110, 6, 19, 103, 17],⟨areaIndex (1,2,7),true,(63023/500000)⟩⟩, .regular ⟨.polynomial 25,[95, 0, 1, 111, 22, 20, 58],⟨areaIndex (1,7,8),true,(228101/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[124, 93, 106, 118, 26, 6, 90],⟨areaIndex (2,4,8),true,(8471/62500)⟩⟩, .regular ⟨.polynomial 11,[119, 5, 94],⟨areaIndex (0,4,5),true,(378421/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 114, 107],⟨areaIndex (1,2,3),true,(156023/500000)⟩⟩, .regular ⟨.polynomial 12,[112, 6, 96],⟨areaIndex (1,4,5),true,(430661/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 6, 97],⟨areaIndex (2,4,5),true,(484291/1000000)⟩⟩, .regular ⟨.polynomial 30,[11, 101, 98],⟨areaIndex (3,4,5),true,(69917/250000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(156023/500000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(378421/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(378421/1000000)⟩, ⟨areaIndex (1,2,5),true,(156023/500000)⟩, ⟨areaIndex (3,4,5),true,(69917/250000)⟩,
   ⟨areaIndex (2,4,5),true,(484291/1000000)⟩, ⟨areaIndex (1,4,5),true,(430661/1000000)⟩, ⟨areaIndex (1,2,3),true,(156023/500000)⟩,
   ⟨areaIndex (0,4,5),true,(378421/1000000)⟩, ⟨areaIndex (2,4,8),true,(8471/62500)⟩, ⟨areaIndex (1,7,8),true,(228101/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(63023/500000)⟩, ⟨areaIndex (2,5,8),true,(51151/200000)⟩, ⟨areaIndex (1,5,8),true,(244661/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[2],⟨areaIndex (2,3,5),false,(180083/250000)⟩⟩, .regular ⟨.polynomial 17,[19],⟨areaIndex (2,4,5),false,(688771/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(515709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[99, 104, 15, 129, 135, 21, 117],⟨areaIndex (2,3,8),true,(69581/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[29, 104, 120, 12, 19, 18, 109],⟨areaIndex (3,4,7),true,(126619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 0, 115, 118, 6, 126, 9],⟨areaIndex (1,5,7),true,(386457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 1, 116, 119, 120, 9],⟨areaIndex (2,5,7),true,(196627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 2, 117, 120, 6, 9],⟨areaIndex (3,5,7),false,(205049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[7, 89, 1, 121, 140, 8],⟨areaIndex (0,2,7),true,(136427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[7, 110, 19, 16, 131, 100, 99],⟨areaIndex (1,8,9),false,(31609/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[8, 111, 20, 17, 28, 12],⟨areaIndex (3,4,8),true,(3033/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[95, 112, 115, 0, 24, 17],⟨areaIndex (0,5,8),true,(196729/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(196729/1000000)⟩, ⟨areaIndex (3,4,8),true,(3033/31250)⟩, ⟨areaIndex (1,8,9),false,(31609/40000)⟩,
   ⟨areaIndex (0,2,7),true,(136427/1000000)⟩, ⟨areaIndex (3,5,7),false,(205049/500000)⟩, ⟨areaIndex (2,5,7),true,(196627/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(386457/1000000)⟩, ⟨areaIndex (3,4,7),true,(126619/1000000)⟩, ⟨areaIndex (2,3,8),true,(69581/200000)⟩,
   ⟨areaIndex (2,3,4),false,(515709/1000000)⟩, ⟨areaIndex (2,4,5),false,(688771/1000000)⟩, ⟨areaIndex (2,3,5),false,(180083/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[96, 113, 116, 1, 133, 16],⟨areaIndex (1,5,8),true,(122373/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[97, 114, 117, 2, 127, 16],⟨areaIndex (2,5,8),true,(257407/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 143, 127],⟨areaIndex (0,2,3),true,(322427/1000000)⟩⟩, .regular ⟨.polynomial 18,[141, 3, 116],⟨areaIndex (0,4,5),true,(382729/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[133, 3, 117],⟨areaIndex (1,4,5),true,(215373/500000)⟩⟩, .regular ⟨.polynomial 21,[130, 127, 12],⟨areaIndex (2,3,4),true,(312619/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 4, 119],⟨areaIndex (2,4,5),true,(485943/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 123, 120],⟨areaIndex (3,4,5),true,(17691/62500)⟩⟩,
   .regular ⟨.polynomial 33,[5, 13, 20, 133, 19],⟨areaIndex (0,2,7),true,(34217/250000)⟩⟩, .regular ⟨.polynomial 26,[135, 131, 134, 2, 18],⟨areaIndex (2,5,7),true,(7877/40000)⟩⟩,
   .regular ⟨.polynomial 1,[27, 2, 143, 4, 21],⟨areaIndex (1,3,4),true,(77129/200000)⟩⟩, .regular ⟨.polynomial 27,[5, 124, 30, 3, 21],⟨areaIndex (3,4,8),true,(9791/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(9791/100000)⟩, ⟨areaIndex (1,3,4),true,(77129/200000)⟩, ⟨areaIndex (2,5,7),true,(7877/40000)⟩,
   ⟨areaIndex (0,2,7),true,(34217/250000)⟩, ⟨areaIndex (3,4,5),true,(17691/62500)⟩, ⟨areaIndex (2,4,5),true,(485943/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(312619/1000000)⟩, ⟨areaIndex (1,4,5),true,(215373/500000)⟩, ⟨areaIndex (0,4,5),true,(382729/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(322427/1000000)⟩, ⟨areaIndex (2,5,8),true,(257407/1000000)⟩, ⟨areaIndex (1,5,8),true,(122373/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[24, 4, 8, 138, 22],⟨areaIndex (0,3,5),true,(123071/250000)⟩⟩, .regular ⟨.polynomial 4,[0, 126, 9, 129, 109],⟨areaIndex (0,5,8),true,(20657/100000)⟩⟩,
   .regular ⟨.polynomial 5,[147, 127, 9, 130, 110],⟨areaIndex (1,5,8),true,(122383/500000)⟩⟩, .regular ⟨.polynomial 6,[141, 128, 8, 131, 111],⟨areaIndex (2,5,8),true,(257797/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[148, 6, 22, 141, 20],⟨areaIndex (1,2,7),true,(16537/125000)⟩⟩, .regular ⟨.polynomial 25,[133, 0, 1, 149, 25, 23, 28],⟨areaIndex (1,7,8),true,(118507/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 131, 144, 156, 30, 6, 128],⟨areaIndex (2,4,8),true,(70103/500000)⟩⟩, .regular ⟨.polynomial 34,[10, 160, 144],⟨areaIndex (0,2,3),true,(80717/250000)⟩⟩,
   .regular ⟨.polynomial 11,[158, 6, 133],⟨areaIndex (0,4,5),true,(39257/100000)⟩⟩, .regular ⟨.polynomial 29,[4, 153, 146],⟨areaIndex (1,2,3),true,(39787/125000)⟩⟩,
   .regular ⟨.polynomial 12,[151, 7, 135],⟨areaIndex (1,4,5),true,(215383/500000)⟩⟩, .regular ⟨.polynomial 13,[4, 7, 136],⟨areaIndex (2,4,5),true,(491003/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(491003/1000000)⟩, ⟨areaIndex (1,4,5),true,(215383/500000)⟩, ⟨areaIndex (1,2,3),true,(39787/125000)⟩,
   ⟨areaIndex (0,4,5),true,(39257/100000)⟩, ⟨areaIndex (0,2,3),true,(80717/250000)⟩, ⟨areaIndex (2,4,8),true,(70103/500000)⟩,
   ⟨areaIndex (1,7,8),true,(118507/500000)⟩, ⟨areaIndex (1,2,7),true,(16537/125000)⟩, ⟨areaIndex (2,5,8),true,(257797/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(122383/500000)⟩, ⟨areaIndex (0,5,8),true,(20657/100000)⟩, ⟨areaIndex (0,3,5),true,(123071/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[12, 140, 137],⟨areaIndex (3,4,5),true,(28391/100000)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(39787/125000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(39257/100000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (2,3,5),false,(71609/100000)⟩⟩,
   .regular ⟨.polynomial 17,[22],⟨areaIndex (2,4,5),false,(687381/1000000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(508997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[138, 143, 16, 168, 10, 24, 156],⟨areaIndex (2,3,8),true,(43651/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[33, 143, 159, 13, 20, 19, 148],⟨areaIndex (3,4,7),true,(64009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 0, 154, 157, 6, 165, 9],⟨areaIndex (1,5,7),true,(391423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 1, 155, 158, 159, 9],⟨areaIndex (2,5,7),true,(200447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 2, 156, 159, 6, 9],⟨areaIndex (3,5,7),false,(20127/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[7, 128, 1, 160, 15, 8],⟨areaIndex (0,2,7),true,(1767/12500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(1767/12500)⟩, ⟨areaIndex (3,5,7),false,(20127/50000)⟩, ⟨areaIndex (2,5,7),true,(200447/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(391423/1000000)⟩, ⟨areaIndex (3,4,7),true,(64009/500000)⟩, ⟨areaIndex (2,3,8),true,(43651/125000)⟩,
   ⟨areaIndex (2,3,4),false,(508997/1000000)⟩, ⟨areaIndex (2,4,5),false,(687381/1000000)⟩, ⟨areaIndex (2,3,5),false,(71609/100000)⟩,
   ⟨areaIndex (0,2,5),true,(39257/100000)⟩, ⟨areaIndex (1,2,5),true,(39787/125000)⟩, ⟨areaIndex (3,4,5),true,(28391/100000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[7, 149, 20, 17, 170, 139, 138],⟨areaIndex (1,8,9),false,(789549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[8, 150, 21, 18, 31, 12],⟨areaIndex (3,4,8),true,(20041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[134, 151, 154, 0, 25, 17],⟨areaIndex (0,5,8),true,(208893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[135, 152, 155, 1, 172, 16],⟨areaIndex (1,5,8),true,(244771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[136, 153, 156, 2, 166, 16],⟨areaIndex (2,5,8),true,(258991/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 182, 166],⟨areaIndex (0,2,3),true,(1023/3125)⟩⟩,
   .regular ⟨.polynomial 18,[180, 3, 155],⟨areaIndex (0,4,5),true,(394893/1000000)⟩⟩, .regular ⟨.polynomial 20,[172, 3, 156],⟨areaIndex (1,4,5),true,(430771/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[169, 166, 12],⟨areaIndex (2,3,4),true,(157009/500000)⟩⟩, .regular ⟨.polynomial 22,[26, 4, 158],⟨areaIndex (2,4,5),true,(492197/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 162, 159],⟨areaIndex (3,4,5),true,(57241/200000)⟩⟩, .regular ⟨.polynomial 33,[5, 13, 20, 172, 19],⟨areaIndex (0,2,7),true,(71309/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(71309/500000)⟩, ⟨areaIndex (3,4,5),true,(57241/200000)⟩, ⟨areaIndex (2,4,5),true,(492197/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(157009/500000)⟩, ⟨areaIndex (1,4,5),true,(430771/1000000)⟩, ⟨areaIndex (0,4,5),true,(394893/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(1023/3125)⟩, ⟨areaIndex (2,5,8),true,(258991/1000000)⟩, ⟨areaIndex (1,5,8),true,(244771/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(208893/1000000)⟩, ⟨areaIndex (3,4,8),true,(20041/200000)⟩, ⟨areaIndex (1,8,9),false,(789549/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[174, 170, 173, 2, 18],⟨areaIndex (2,5,7),true,(40133/200000)⟩⟩, .regular ⟨.polynomial 1,[27, 2, 182, 4, 21],⟨areaIndex (1,3,4),true,(49123/125000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 163, 31, 3, 21],⟨areaIndex (3,4,8),true,(100863/1000000)⟩⟩, .regular ⟨.polynomial 23,[24, 4, 8, 177, 22],⟨areaIndex (0,3,5),true,(51163/100000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 165, 9, 168, 148],⟨areaIndex (0,5,8),true,(214009/1000000)⟩⟩, .regular ⟨.polynomial 5,[186, 166, 9, 169, 149],⟨areaIndex (1,5,8),true,(61193/250000)⟩⟩,
   .regular ⟨.polynomial 6,[180, 167, 8, 170, 150],⟨areaIndex (2,5,8),true,(259273/1000000)⟩⟩, .regular ⟨.polynomial 28,[187, 6, 22, 180, 20],⟨areaIndex (1,2,7),true,(136791/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[172, 0, 1, 188, 25, 23, 28],⟨areaIndex (1,7,8),true,(121159/500000)⟩⟩, .regular ⟨.polynomial 35,[11, 189, 13, 182, 31, 25, 163],⟨areaIndex (3,5,7),true,(40787/250000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 171, 184, 196, 31, 7, 168],⟨areaIndex (2,4,8),true,(71809/500000)⟩⟩, .regular ⟨.polynomial 34,[11, 200, 184],⟨areaIndex (0,2,3),true,(164309/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(164309/500000)⟩, ⟨areaIndex (2,4,8),true,(71809/500000)⟩, ⟨areaIndex (3,5,7),true,(40787/250000)⟩,
   ⟨areaIndex (1,7,8),true,(121159/500000)⟩, ⟨areaIndex (1,2,7),true,(136791/1000000)⟩, ⟨areaIndex (2,5,8),true,(259273/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(61193/250000)⟩, ⟨areaIndex (0,5,8),true,(214009/1000000)⟩, ⟨areaIndex (0,3,5),true,(51163/100000)⟩,
   ⟨areaIndex (3,4,8),true,(100863/1000000)⟩, ⟨areaIndex (1,3,4),true,(49123/125000)⟩, ⟨areaIndex (2,5,7),true,(40133/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 11,[198, 7, 173],⟨areaIndex (0,4,5),true,(400009/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 193, 186],⟨areaIndex (1,2,3),true,(322791/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[191, 8, 175],⟨areaIndex (1,4,5),true,(107693/250000)⟩⟩, .regular ⟨.polynomial 13,[4, 8, 176],⟨areaIndex (2,4,5),true,(495891/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 180, 177],⟨areaIndex (3,4,5),true,(286863/1000000)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(322791/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(400009/1000000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (2,3,5),false,(713137/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[23],⟨areaIndex (2,4,5),false,(342991/500000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(504109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[178, 183, 17, 208, 10, 25, 196],⟨areaIndex (2,3,8),true,(350963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[34, 183, 199, 14, 21, 20, 188],⟨areaIndex (3,4,7),true,(6463/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(6463/50000)⟩, ⟨areaIndex (2,3,8),true,(350963/1000000)⟩, ⟨areaIndex (2,3,4),false,(504109/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(342991/500000)⟩, ⟨areaIndex (2,3,5),false,(713137/1000000)⟩, ⟨areaIndex (0,2,5),true,(400009/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(322791/1000000)⟩, ⟨areaIndex (3,4,5),true,(286863/1000000)⟩, ⟨areaIndex (2,4,5),true,(495891/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(107693/250000)⟩, ⟨areaIndex (1,2,3),true,(322791/1000000)⟩, ⟨areaIndex (0,4,5),true,(400009/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 0, 194, 197, 6, 205, 9],⟨areaIndex (1,5,7),true,(39497/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 1, 195, 198, 199, 9],⟨areaIndex (2,5,7),true,(50823/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 2, 196, 199, 6, 9],⟨areaIndex (3,5,7),false,(397091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[7, 17, 1, 200, 15, 8],⟨areaIndex (0,2,7),true,(145843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[7, 189, 21, 17, 210, 179, 178],⟨areaIndex (1,8,9),false,(98619/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[8, 190, 22, 18, 32, 12],⟨areaIndex (3,4,8),true,(10263/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[174, 191, 194, 0, 26, 17],⟨areaIndex (0,5,8),true,(215217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[175, 192, 195, 1, 205, 15],⟨areaIndex (2,5,8),true,(52029/200000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 221, 205],⟨areaIndex (0,2,3),true,(331843/1000000)⟩⟩, .regular ⟨.polynomial 18,[219, 2, 194],⟨areaIndex (0,4,5),true,(401217/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[207, 204, 10],⟨areaIndex (2,3,4),true,(15763/50000)⟩⟩, .regular ⟨.polynomial 22,[24, 3, 196],⟨areaIndex (2,4,5),true,(496763/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(496763/1000000)⟩, ⟨areaIndex (2,3,4),true,(15763/50000)⟩, ⟨areaIndex (0,4,5),true,(401217/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(331843/1000000)⟩, ⟨areaIndex (2,5,8),true,(52029/200000)⟩, ⟨areaIndex (0,5,8),true,(215217/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(10263/100000)⟩, ⟨areaIndex (1,8,9),false,(98619/125000)⟩, ⟨areaIndex (0,2,7),true,(145843/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(397091/1000000)⟩, ⟨areaIndex (2,5,7),true,(50823/250000)⟩, ⟨areaIndex (1,5,7),true,(39497/100000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[6, 200, 197],⟨areaIndex (3,4,5),true,(28863/100000)⟩⟩, .regular ⟨.polynomial 33,[4, 11, 18, 210, 17],⟨areaIndex (0,2,7),true,(73381/500000)⟩⟩,
   .regular ⟨.polynomial 26,[212, 208, 211, 2, 16],⟨areaIndex (2,5,7),true,(203453/1000000)⟩⟩, .regular ⟨.polynomial 1,[25, 2, 220, 4, 19],⟨areaIndex (1,3,4),true,(49821/125000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 201, 29, 3, 19],⟨areaIndex (3,4,8),true,(1612/15625)⟩⟩, .regular ⟨.polynomial 23,[22, 4, 7, 215, 20],⟨areaIndex (0,3,5),true,(261389/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 203, 8, 206, 186],⟨areaIndex (0,5,8),true,(109067/500000)⟩⟩, .regular ⟨.polynomial 6,[217, 204, 7, 207, 187],⟨areaIndex (2,5,8),true,(260351/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[224, 5, 19, 217, 17],⟨areaIndex (1,2,7),true,(17519/125000)⟩⟩, .regular ⟨.polynomial 25,[209, 0, 1, 225, 22, 20, 25],⟨areaIndex (1,7,8),true,(246609/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 226, 31, 219, 28, 22, 200],⟨areaIndex (3,5,7),true,(164953/1000000)⟩⟩, .regular ⟨.polynomial 36,[242, 208, 228, 233, 241, 6, 205],⟨areaIndex (1,4,8),true,(23259/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(23259/250000)⟩, ⟨areaIndex (3,5,7),true,(164953/1000000)⟩, ⟨areaIndex (1,7,8),true,(246609/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(17519/125000)⟩, ⟨areaIndex (2,5,8),true,(260351/1000000)⟩, ⟨areaIndex (0,5,8),true,(109067/500000)⟩,
   ⟨areaIndex (0,3,5),true,(261389/500000)⟩, ⟨areaIndex (3,4,8),true,(1612/15625)⟩, ⟨areaIndex (1,3,4),true,(49821/125000)⟩,
   ⟨areaIndex (2,5,7),true,(203453/1000000)⟩, ⟨areaIndex (0,2,7),true,(73381/500000)⟩, ⟨areaIndex (3,4,5),true,(28863/100000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 10,[15, 209, 222, 234, 29, 7, 206],⟨areaIndex (2,4,8),true,(18249/125000)⟩⟩, .regular ⟨.polynomial 34,[11, 238, 222],⟨areaIndex (0,2,3),true,(166381/500000)⟩⟩,
   .regular ⟨.polynomial 11,[236, 7, 211],⟨areaIndex (0,4,5),true,(202067/500000)⟩⟩, .regular ⟨.polynomial 29,[6, 231, 224],⟨areaIndex (1,2,3),true,(40769/125000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 46, 213],⟨areaIndex (1,4,5),true,(53851/125000)⟩⟩, .regular ⟨.polynomial 13,[4, 9, 214],⟨areaIndex (2,4,5),true,(499343/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 218, 215],⟨areaIndex (3,4,5),true,(18073/62500)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(40769/125000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(202067/500000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (2,3,5),false,(44427/62500)⟩⟩,
   .regular ⟨.polynomial 17,[23],⟨areaIndex (2,4,5),false,(34237/50000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(500657/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(500657/1000000)⟩, ⟨areaIndex (2,4,5),false,(34237/50000)⟩, ⟨areaIndex (2,3,5),false,(44427/62500)⟩,
   ⟨areaIndex (0,2,5),true,(202067/500000)⟩, ⟨areaIndex (1,2,5),true,(40769/125000)⟩, ⟨areaIndex (3,4,5),true,(18073/62500)⟩,
   ⟨areaIndex (2,4,5),true,(499343/1000000)⟩, ⟨areaIndex (1,4,5),true,(53851/125000)⟩, ⟨areaIndex (1,2,3),true,(40769/125000)⟩,
   ⟨areaIndex (0,4,5),true,(202067/500000)⟩, ⟨areaIndex (0,2,3),true,(166381/500000)⟩, ⟨areaIndex (2,4,8),true,(18249/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[216, 221, 17, 246, 10, 25, 234],⟨areaIndex (2,3,8),true,(70481/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[32, 221, 237, 15, 21, 20, 226],⟨areaIndex (3,4,7),true,(65109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 0, 232, 235, 6, 243, 9],⟨areaIndex (1,5,7),true,(397587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 1, 233, 236, 237, 9],⟨areaIndex (2,5,7),true,(41067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 2, 234, 237, 6, 9],⟨areaIndex (3,5,7),false,(78607/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[7, 18, 1, 238, 15, 8],⟨areaIndex (0,2,7),true,(148997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[7, 227, 22, 17, 248, 217, 216],⟨areaIndex (1,8,9),false,(98557/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[8, 228, 23, 18, 32, 12],⟨areaIndex (3,4,8),true,(10447/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[212, 229, 232, 0, 26, 17],⟨areaIndex (0,5,8),true,(109411/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[213, 230, 233, 1, 250, 16],⟨areaIndex (1,5,8),true,(244781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[214, 231, 234, 2, 244, 16],⟨areaIndex (2,5,8),true,(1631/6250)⟩⟩, .regular ⟨.polynomial 31,[5, 260, 244],⟨areaIndex (0,2,3),true,(334997/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(334997/1000000)⟩, ⟨areaIndex (2,5,8),true,(1631/6250)⟩, ⟨areaIndex (1,5,8),true,(244781/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(109411/500000)⟩, ⟨areaIndex (3,4,8),true,(10447/100000)⟩, ⟨areaIndex (1,8,9),false,(98557/125000)⟩,
   ⟨areaIndex (0,2,7),true,(148997/1000000)⟩, ⟨areaIndex (3,5,7),false,(78607/200000)⟩, ⟨areaIndex (2,5,7),true,(41067/200000)⟩,
   ⟨areaIndex (1,5,7),true,(397587/1000000)⟩, ⟨areaIndex (3,4,7),true,(65109/500000)⟩, ⟨areaIndex (2,3,8),true,(70481/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 18,[258, 3, 233],⟨areaIndex (0,4,5),true,(202411/500000)⟩⟩, .regular ⟨.polynomial 20,[25, 3, 234],⟨areaIndex (1,4,5),true,(430817/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[247, 244, 12],⟨areaIndex (2,3,4),true,(158109/500000)⟩⟩, .regular ⟨.polynomial 22,[26, 4, 236],⟨areaIndex (2,4,5),true,(31247/62500)⟩⟩,
   .regular ⟨.polynomial 32,[8, 240, 237],⟨areaIndex (3,4,5),true,(29047/100000)⟩⟩, .regular ⟨.polynomial 33,[5, 13, 20, 250, 19],⟨areaIndex (0,2,7),true,(149643/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[252, 248, 251, 2, 18],⟨areaIndex (2,5,7),true,(25681/125000)⟩⟩, .regular ⟨.polynomial 1,[27, 2, 260, 4, 21],⟨areaIndex (1,3,4),true,(201443/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 241, 31, 3, 21],⟨areaIndex (3,4,8),true,(52439/500000)⟩⟩, .regular ⟨.polynomial 23,[24, 4, 8, 255, 22],⟨areaIndex (0,3,5),true,(264871/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 243, 9, 246, 226],⟨areaIndex (0,5,8),true,(220629/1000000)⟩⟩, .regular ⟨.polynomial 5,[264, 244, 9, 247, 227],⟨areaIndex (1,5,8),true,(244783/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(244783/1000000)⟩, ⟨areaIndex (0,5,8),true,(220629/1000000)⟩, ⟨areaIndex (0,3,5),true,(264871/500000)⟩,
   ⟨areaIndex (3,4,8),true,(52439/500000)⟩, ⟨areaIndex (1,3,4),true,(201443/500000)⟩, ⟨areaIndex (2,5,7),true,(25681/125000)⟩,
   ⟨areaIndex (0,2,7),true,(149643/1000000)⟩, ⟨areaIndex (3,4,5),true,(29047/100000)⟩, ⟨areaIndex (2,4,5),true,(31247/62500)⟩,
   ⟨areaIndex (2,3,4),true,(158109/500000)⟩, ⟨areaIndex (1,4,5),true,(430817/1000000)⟩, ⟨areaIndex (0,4,5),true,(202411/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 6,[258, 245, 8, 248, 228],⟨areaIndex (2,5,8),true,(16319/62500)⟩⟩, .regular ⟨.polynomial 28,[265, 6, 22, 258, 20],⟨areaIndex (1,2,7),true,(14269/100000)⟩⟩,
   .regular ⟨.polynomial 25,[250, 0, 1, 266, 25, 23, 28],⟨areaIndex (1,7,8),true,(124969/500000)⟩⟩, .regular ⟨.polynomial 35,[11, 267, 13, 260, 31, 25, 241],⟨areaIndex (3,5,7),true,(5197/31250)⟩⟩,
   .regular ⟨.polynomial 36,[283, 249, 269, 274, 282, 7, 246],⟨areaIndex (1,4,8),true,(93217/1000000)⟩⟩, .regular ⟨.polynomial 10,[17, 250, 263, 275, 32, 8, 247],⟨areaIndex (2,4,8),true,(73797/500000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 279, 263],⟨areaIndex (0,2,3),true,(335643/1000000)⟩⟩, .regular ⟨.polynomial 11,[277, 8, 252],⟨areaIndex (0,4,5),true,(406629/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 272, 265],⟨areaIndex (1,2,3),true,(32869/100000)⟩⟩, .regular ⟨.polynomial 12,[4, 9, 254],⟨areaIndex (1,4,5),true,(431/1000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 9, 255],⟨areaIndex (2,4,5),true,(250849/500000)⟩⟩, .regular ⟨.polynomial 30,[14, 259, 256],⟨areaIndex (3,4,5),true,(145439/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(145439/500000)⟩, ⟨areaIndex (2,4,5),true,(250849/500000)⟩, ⟨areaIndex (1,4,5),true,(431/1000)⟩,
   ⟨areaIndex (1,2,3),true,(32869/100000)⟩, ⟨areaIndex (0,4,5),true,(406629/1000000)⟩, ⟨areaIndex (0,2,3),true,(335643/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(73797/500000)⟩, ⟨areaIndex (1,4,8),true,(93217/1000000)⟩, ⟨areaIndex (3,5,7),true,(5197/31250)⟩,
   ⟨areaIndex (1,7,8),true,(124969/500000)⟩, ⟨areaIndex (1,2,7),true,(14269/100000)⟩, ⟨areaIndex (2,5,8),true,(16319/62500)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(32869/100000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(406629/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (2,3,5),false,(354561/500000)⟩⟩, .regular ⟨.polynomial 17,[24],⟨areaIndex (2,4,5),false,(341891/500000)⟩⟩,
   .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(249151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[257, 262, 18, 287, 10, 26, 275],⟨areaIndex (2,3,8),true,(353479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[35, 262, 278, 15, 22, 21, 267],⟨areaIndex (3,4,7),true,(16369/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 0, 273, 276, 5, 21, 11],⟨areaIndex (0,5,7),true,(214803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 1, 274, 277, 7, 285, 10],⟨areaIndex (1,5,7),true,(399551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 2, 275, 278, 279, 10],⟨areaIndex (2,5,7),true,(41349/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 3, 276, 279, 7, 10],⟨areaIndex (3,5,7),false,(390143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[8, 19, 1, 280, 16, 9],⟨areaIndex (0,2,7),true,(30237/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(30237/200000)⟩, ⟨areaIndex (3,5,7),false,(390143/1000000)⟩, ⟨areaIndex (2,5,7),true,(41349/200000)⟩,
   ⟨areaIndex (1,5,7),true,(399551/1000000)⟩, ⟨areaIndex (0,5,7),true,(214803/500000)⟩, ⟨areaIndex (3,4,7),true,(16369/125000)⟩,
   ⟨areaIndex (2,3,8),true,(353479/1000000)⟩, ⟨areaIndex (2,3,4),false,(249151/500000)⟩, ⟨areaIndex (2,4,5),false,(341891/500000)⟩,
   ⟨areaIndex (2,3,5),false,(354561/500000)⟩, ⟨areaIndex (0,2,5),true,(406629/1000000)⟩, ⟨areaIndex (1,2,5),true,(32869/100000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[8, 269, 23, 18, 290, 259, 258],⟨areaIndex (1,8,9),false,(197021/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[9, 270, 24, 19, 34, 13],⟨areaIndex (3,4,8),true,(52897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[254, 271, 274, 0, 28, 18],⟨areaIndex (0,5,8),true,(44211/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[255, 272, 275, 1, 292, 17],⟨areaIndex (1,5,8),true,(122413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[256, 273, 276, 2, 286, 17],⟨areaIndex (2,5,8),true,(65379/250000)⟩⟩, .regular ⟨.polynomial 31,[5, 302, 286],⟨areaIndex (0,2,3),true,(67437/200000)⟩⟩,
   .regular ⟨.polynomial 18,[300, 3, 275],⟨areaIndex (0,4,5),true,(81411/200000)⟩⟩, .regular ⟨.polynomial 20,[26, 3, 276],⟨areaIndex (1,4,5),true,(431043/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[289, 286, 13],⟨areaIndex (2,3,4),true,(39619/125000)⟩⟩, .regular ⟨.polynomial 22,[27, 4, 278],⟨areaIndex (2,4,5),true,(50211/100000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 282, 279],⟨areaIndex (3,4,5),true,(145897/500000)⟩⟩, .regular ⟨.polynomial 26,[293, 289, 292, 1, 18],⟨areaIndex (2,5,7),true,(103411/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(103411/500000)⟩, ⟨areaIndex (3,4,5),true,(145897/500000)⟩, ⟨areaIndex (2,4,5),true,(50211/100000)⟩,
   ⟨areaIndex (2,3,4),true,(39619/125000)⟩, ⟨areaIndex (1,4,5),true,(431043/1000000)⟩, ⟨areaIndex (0,4,5),true,(81411/200000)⟩,
   ⟨areaIndex (0,2,3),true,(67437/200000)⟩, ⟨areaIndex (2,5,8),true,(65379/250000)⟩, ⟨areaIndex (1,5,8),true,(122413/500000)⟩,
   ⟨areaIndex (0,5,8),true,(44211/200000)⟩, ⟨areaIndex (3,4,8),true,(52897/500000)⟩, ⟨areaIndex (1,8,9),false,(197021/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 1,[27, 1, 301, 3, 21],⟨areaIndex (1,3,4),true,(203069/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 282, 31, 2, 21],⟨areaIndex (3,4,8),true,(106091/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[24, 3, 7, 296, 22],⟨areaIndex (0,3,5),true,(53431/100000)⟩⟩, .regular ⟨.polynomial 4,[0, 284, 8, 287, 267],⟨areaIndex (0,5,8),true,(111117/500000)⟩⟩,
   .regular ⟨.polynomial 5,[305, 285, 8, 288, 268],⟨areaIndex (1,5,8),true,(61209/250000)⟩⟩, .regular ⟨.polynomial 6,[299, 286, 7, 289, 269],⟨areaIndex (2,5,8),true,(261613/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[315, 6, 22, 299, 19],⟨areaIndex (0,2,7),true,(151707/1000000)⟩⟩, .regular ⟨.polynomial 28,[307, 7, 22, 300, 20],⟨areaIndex (1,2,7),true,(144543/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[292, 0, 2, 308, 26, 23, 29],⟨areaIndex (1,7,8),true,(15777/62500)⟩⟩, .regular ⟨.polynomial 35,[11, 309, 13, 302, 32, 26, 283],⟨areaIndex (3,5,7),true,(83663/500000)⟩⟩,
   .regular ⟨.polynomial 36,[325, 291, 311, 316, 324, 8, 288],⟨areaIndex (1,4,8),true,(18669/200000)⟩⟩, .regular ⟨.polynomial 10,[17, 292, 305, 317, 33, 9, 289],⟨areaIndex (2,4,8),true,(148683/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(148683/1000000)⟩, ⟨areaIndex (1,4,8),true,(18669/200000)⟩, ⟨areaIndex (3,5,7),true,(83663/500000)⟩,
   ⟨areaIndex (1,7,8),true,(15777/62500)⟩, ⟨areaIndex (1,2,7),true,(144543/1000000)⟩, ⟨areaIndex (0,2,7),true,(151707/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(261613/1000000)⟩, ⟨areaIndex (1,5,8),true,(61209/250000)⟩, ⟨areaIndex (0,5,8),true,(111117/500000)⟩,
   ⟨areaIndex (0,3,5),true,(53431/100000)⟩, ⟨areaIndex (3,4,8),true,(106091/1000000)⟩, ⟨areaIndex (1,3,4),true,(203069/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[5, 321, 305],⟨areaIndex (0,2,3),true,(337707/1000000)⟩⟩, .regular ⟨.polynomial 11,[319, 9, 294],⟨areaIndex (0,4,5),true,(204117/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 314, 307],⟨areaIndex (1,2,3),true,(330543/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 10, 296],⟨areaIndex (1,4,5),true,(431181/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 10, 297],⟨areaIndex (2,4,5),true,(7864/15625)⟩⟩, .regular ⟨.polynomial 30,[15, 301, 298],⟨areaIndex (3,4,5),true,(292091/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(330543/1000000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(204117/500000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (2,3,5),false,(707909/1000000)⟩⟩, .regular ⟨.polynomial 17,[24],⟨areaIndex (2,4,5),false,(85381/125000)⟩⟩,
   .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(7761/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[299, 304, 19, 329, 10, 26, 317],⟨areaIndex (2,3,8),true,(70857/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(70857/200000)⟩, ⟨areaIndex (2,3,4),false,(7761/15625)⟩, ⟨areaIndex (2,4,5),false,(85381/125000)⟩,
   ⟨areaIndex (2,3,5),false,(707909/1000000)⟩, ⟨areaIndex (0,2,5),true,(204117/500000)⟩, ⟨areaIndex (1,2,5),true,(330543/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(292091/1000000)⟩, ⟨areaIndex (2,4,5),true,(7864/15625)⟩, ⟨areaIndex (1,4,5),true,(431181/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(330543/1000000)⟩, ⟨areaIndex (0,4,5),true,(204117/500000)⟩, ⟨areaIndex (0,2,3),true,(337707/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[35, 304, 320, 15, 23, 22, 309],⟨areaIndex (3,4,7),true,(131497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 0, 315, 318, 5, 22, 11],⟨areaIndex (0,5,7),true,(431839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 1, 316, 319, 7, 327, 10],⟨areaIndex (1,5,7),true,(100243/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 2, 317, 320, 321, 10],⟨areaIndex (2,5,7),true,(207709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 3, 318, 321, 7, 10],⟨areaIndex (3,5,7),false,(38813/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[8, 19, 1, 322, 16, 9],⟨areaIndex (0,2,7),true,(76359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[8, 311, 24, 18, 332, 301, 300],⟨areaIndex (1,8,9),false,(24619/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[9, 312, 25, 19, 34, 13],⟨areaIndex (3,4,8),true,(21347/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[296, 313, 316, 0, 29, 18],⟨areaIndex (0,5,8),true,(222513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[297, 314, 317, 1, 334, 17],⟨areaIndex (1,5,8),true,(244869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[298, 315, 318, 2, 328, 17],⟨areaIndex (2,5,8),true,(261893/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 344, 328],⟨areaIndex (0,2,3),true,(169359/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(169359/500000)⟩, ⟨areaIndex (2,5,8),true,(261893/1000000)⟩, ⟨areaIndex (1,5,8),true,(244869/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(222513/1000000)⟩, ⟨areaIndex (3,4,8),true,(21347/200000)⟩, ⟨areaIndex (1,8,9),false,(24619/31250)⟩,
   ⟨areaIndex (0,2,7),true,(76359/500000)⟩, ⟨areaIndex (3,5,7),false,(38813/100000)⟩, ⟨areaIndex (2,5,7),true,(207709/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(100243/250000)⟩, ⟨areaIndex (0,5,7),true,(431839/1000000)⟩, ⟨areaIndex (3,4,7),true,(131497/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 18,[342, 3, 317],⟨areaIndex (0,4,5),true,(408513/1000000)⟩⟩, .regular ⟨.polynomial 20,[26, 3, 318],⟨areaIndex (1,4,5),true,(215607/500000)⟩⟩,
   .regular ⟨.polynomial 21,[331, 328, 13],⟨areaIndex (2,3,4),true,(317497/1000000)⟩⟩, .regular ⟨.polynomial 22,[27, 4, 320],⟨areaIndex (2,4,5),true,(62947/125000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 324, 321],⟨areaIndex (3,4,5),true,(58547/200000)⟩⟩, .regular ⟨.polynomial 38,[5, 1, 21, 2, 20],⟨areaIndex (0,2,4),true,(212021/500000)⟩⟩,
   .regular ⟨.polynomial 26,[336, 332, 335, 2, 19],⟨areaIndex (2,5,7),true,(103881/500000)⟩⟩, .regular ⟨.polynomial 1,[28, 2, 344, 4, 22],⟨areaIndex (1,3,4),true,(51063/125000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 325, 32, 3, 22],⟨areaIndex (3,4,8),true,(106949/1000000)⟩⟩, .regular ⟨.polynomial 23,[25, 4, 8, 339, 23],⟨areaIndex (0,3,5),true,(268713/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 327, 9, 330, 310],⟨areaIndex (0,5,8),true,(111657/500000)⟩⟩, .regular ⟨.polynomial 5,[348, 328, 9, 331, 311],⟨areaIndex (1,5,8),true,(61219/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(61219/250000)⟩, ⟨areaIndex (0,5,8),true,(111657/500000)⟩, ⟨areaIndex (0,3,5),true,(268713/500000)⟩,
   ⟨areaIndex (3,4,8),true,(106949/1000000)⟩, ⟨areaIndex (1,3,4),true,(51063/125000)⟩, ⟨areaIndex (2,5,7),true,(103881/500000)⟩,
   ⟨areaIndex (0,2,4),true,(212021/500000)⟩, ⟨areaIndex (3,4,5),true,(58547/200000)⟩, ⟨areaIndex (2,4,5),true,(62947/125000)⟩,
   ⟨areaIndex (2,3,4),true,(317497/1000000)⟩, ⟨areaIndex (1,4,5),true,(215607/500000)⟩, ⟨areaIndex (0,4,5),true,(408513/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 6,[342, 329, 8, 332, 312],⟨areaIndex (2,5,8),true,(261959/1000000)⟩⟩, .regular ⟨.polynomial 37,[358, 6, 23, 342, 20],⟨areaIndex (0,2,7),true,(30651/200000)⟩⟩,
   .regular ⟨.polynomial 28,[350, 7, 23, 343, 21],⟨areaIndex (1,2,7),true,(145859/1000000)⟩⟩, .regular ⟨.polynomial 25,[335, 0, 2, 351, 27, 24, 30],⟨areaIndex (1,7,8),true,(254249/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 352, 14, 345, 33, 27, 326],⟨areaIndex (3,5,7),true,(168067/1000000)⟩⟩, .regular ⟨.polynomial 36,[368, 334, 354, 359, 367, 8, 331],⟨areaIndex (1,4,8),true,(18687/200000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 335, 348, 360, 34, 9, 332],⟨areaIndex (2,4,8),true,(37359/250000)⟩⟩, .regular ⟨.polynomial 34,[5, 364, 348],⟨areaIndex (0,2,3),true,(67851/200000)⟩⟩,
   .regular ⟨.polynomial 11,[362, 9, 337],⟨areaIndex (0,4,5),true,(204657/500000)⟩⟩, .regular ⟨.polynomial 29,[6, 357, 350],⟨areaIndex (1,2,3),true,(331859/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 10, 339],⟨areaIndex (1,4,5),true,(431311/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 10, 340],⟨areaIndex (2,4,5),true,(100879/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(100879/200000)⟩, ⟨areaIndex (1,4,5),true,(431311/1000000)⟩, ⟨areaIndex (1,2,3),true,(331859/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(204657/500000)⟩, ⟨areaIndex (0,2,3),true,(67851/200000)⟩, ⟨areaIndex (2,4,8),true,(37359/250000)⟩,
   ⟨areaIndex (1,4,8),true,(18687/200000)⟩, ⟨areaIndex (3,5,7),true,(168067/1000000)⟩, ⟨areaIndex (1,7,8),true,(254249/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(145859/1000000)⟩, ⟨areaIndex (0,2,7),true,(30651/200000)⟩, ⟨areaIndex (2,5,8),true,(261959/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 30,[15, 344, 341],⟨areaIndex (3,4,5),true,(292949/1000000)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(331859/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(204657/500000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (2,3,5),false,(707051/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[25],⟨areaIndex (2,4,5),false,(682503/1000000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,3,4),false,(99121/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[342, 347, 19, 372, 10, 27, 360],⟨areaIndex (2,3,8),true,(70977/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[36, 347, 363, 15, 23, 22, 352],⟨areaIndex (3,4,7),true,(131891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 0, 358, 361, 5, 22, 11],⟨areaIndex (0,5,7),true,(216677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 1, 359, 362, 7, 370, 10],⟨areaIndex (1,5,7),true,(200987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 2, 360, 363, 364, 10],⟨areaIndex (2,5,7),true,(26047/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 3, 361, 364, 7, 10],⟨areaIndex (3,5,7),false,(96681/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(96681/250000)⟩, ⟨areaIndex (2,5,7),true,(26047/125000)⟩, ⟨areaIndex (1,5,7),true,(200987/500000)⟩,
   ⟨areaIndex (0,5,7),true,(216677/500000)⟩, ⟨areaIndex (3,4,7),true,(131891/1000000)⟩, ⟨areaIndex (2,3,8),true,(70977/200000)⟩,
   ⟨areaIndex (2,3,4),false,(99121/200000)⟩, ⟨areaIndex (2,4,5),false,(682503/1000000)⟩, ⟨areaIndex (2,3,5),false,(707051/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(204657/500000)⟩, ⟨areaIndex (1,2,5),true,(331859/1000000)⟩, ⟨areaIndex (3,4,5),true,(292949/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[8, 19, 1, 365, 16, 9],⟨areaIndex (0,2,7),true,(7691/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[8, 354, 24, 18, 375, 344, 343],⟨areaIndex (1,8,9),false,(98451/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[9, 355, 25, 19, 35, 13],⟨areaIndex (3,4,8),true,(21481/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[339, 356, 359, 0, 19, 33, 12],⟨areaIndex (0,2,8),true,(94593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[340, 357, 360, 1, 30, 19],⟨areaIndex (0,5,8),true,(223503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[341, 358, 361, 2, 378, 18],⟨areaIndex (1,5,8),true,(244899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[342, 359, 362, 3, 12, 14],⟨areaIndex (2,3,8),false,(98043/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[343, 360, 363, 4, 373, 19],⟨areaIndex (2,5,8),true,(262153/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 389, 373],⟨areaIndex (0,2,3),true,(16991/50000)⟩⟩, .regular ⟨.polynomial 18,[387, 4, 362],⟨areaIndex (0,4,5),true,(409503/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[28, 4, 363],⟨areaIndex (1,4,5),true,(215667/500000)⟩⟩, .regular ⟨.polynomial 21,[376, 373, 15],⟨areaIndex (2,3,4),true,(317891/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(317891/1000000)⟩, ⟨areaIndex (1,4,5),true,(215667/500000)⟩, ⟨areaIndex (0,4,5),true,(409503/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(16991/50000)⟩, ⟨areaIndex (2,5,8),true,(262153/1000000)⟩, ⟨areaIndex (2,3,8),false,(98043/200000)⟩,
   ⟨areaIndex (1,5,8),true,(244899/1000000)⟩, ⟨areaIndex (0,5,8),true,(223503/1000000)⟩, ⟨areaIndex (0,2,8),true,(94593/250000)⟩,
   ⟨areaIndex (3,4,8),true,(21481/200000)⟩, ⟨areaIndex (1,8,9),false,(98451/125000)⟩, ⟨areaIndex (0,2,7),true,(7691/50000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 22,[29, 4, 365],⟨areaIndex (2,4,5),true,(504589/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 369, 366],⟨areaIndex (3,4,5),true,(58681/200000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 1, 24, 2, 22],⟨areaIndex (1,2,4),true,(96509/250000)⟩⟩, .regular ⟨.polynomial 26,[381, 377, 380, 2, 21],⟨areaIndex (2,5,7),true,(52103/250000)⟩⟩,
   .regular ⟨.polynomial 1,[30, 2, 389, 4, 24],⟨areaIndex (1,3,4),true,(410197/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 370, 34, 3, 24],⟨areaIndex (3,4,8),true,(53779/500000)⟩⟩,
   .regular ⟨.polynomial 23,[27, 4, 8, 384, 25],⟨areaIndex (0,3,5),true,(539599/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 372, 9, 375, 355],⟨areaIndex (0,5,8),true,(224061/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[393, 373, 9, 376, 356],⟨areaIndex (1,5,8),true,(48981/200000)⟩⟩, .regular ⟨.polynomial 6,[387, 374, 8, 377, 357],⟨areaIndex (2,5,8),true,(262199/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[403, 6, 25, 387, 22],⟨areaIndex (0,2,7),true,(38583/250000)⟩⟩, .regular ⟨.polynomial 28,[395, 7, 25, 388, 23],⟨areaIndex (1,2,7),true,(73393/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(73393/500000)⟩, ⟨areaIndex (0,2,7),true,(38583/250000)⟩, ⟨areaIndex (2,5,8),true,(262199/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(48981/200000)⟩, ⟨areaIndex (0,5,8),true,(224061/1000000)⟩, ⟨areaIndex (0,3,5),true,(539599/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(53779/500000)⟩, ⟨areaIndex (1,3,4),true,(410197/1000000)⟩, ⟨areaIndex (2,5,7),true,(52103/250000)⟩,
   ⟨areaIndex (1,2,4),true,(96509/250000)⟩, ⟨areaIndex (3,4,5),true,(58681/200000)⟩, ⟨areaIndex (2,4,5),true,(504589/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 40,[380, 1, 2, 405, 29, 27, 32],⟨areaIndex (0,7,8),true,(272297/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 5, 11, 21, 391, 403, 32],⟨areaIndex (0,3,8),true,(69921/200000)⟩⟩,
   .regular ⟨.polynomial 25,[382, 2, 4, 398, 31, 28, 34],⟨areaIndex (1,7,8),true,(127777/500000)⟩⟩, .regular ⟨.polynomial 36,[414, 380, 400, 405, 413, 9, 377],⟨areaIndex (1,4,8),true,(187/2000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 381, 394, 406, 37, 10, 378],⟨areaIndex (2,4,8),true,(149967/1000000)⟩⟩, .regular ⟨.polynomial 42,[17, 381, 11, 390, 0, 384, 22],⟨areaIndex (4,7,9),true,(109163/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 411, 395],⟨areaIndex (0,2,3),true,(85083/250000)⟩⟩, .regular ⟨.polynomial 11,[409, 11, 384],⟨areaIndex (0,4,5),true,(410061/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 404, 397],⟨areaIndex (1,2,3),true,(166393/500000)⟩⟩, .regular ⟨.polynomial 12,[5, 12, 386],⟨areaIndex (1,4,5),true,(86281/200000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 12, 387],⟨areaIndex (2,4,5),true,(252583/500000)⟩⟩, .regular ⟨.polynomial 43,[397, 396, 5],⟨areaIndex (2,4,9),true,(295163/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(295163/1000000)⟩, ⟨areaIndex (2,4,5),true,(252583/500000)⟩, ⟨areaIndex (1,4,5),true,(86281/200000)⟩,
   ⟨areaIndex (1,2,3),true,(166393/500000)⟩, ⟨areaIndex (0,4,5),true,(410061/1000000)⟩, ⟨areaIndex (0,2,3),true,(85083/250000)⟩,
   ⟨areaIndex (4,7,9),true,(109163/1000000)⟩, ⟨areaIndex (2,4,8),true,(149967/1000000)⟩, ⟨areaIndex (1,4,8),true,(187/2000)⟩,
   ⟨areaIndex (1,7,8),true,(127777/500000)⟩, ⟨areaIndex (0,3,8),true,(69921/200000)⟩, ⟨areaIndex (0,7,8),true,(272297/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 30,[18, 392, 389],⟨areaIndex (3,4,5),true,(146779/500000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (1,2,5),true,(166393/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (0,2,5),true,(410061/1000000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (2,3,5),false,(353221/500000)⟩⟩,
   .regular ⟨.polynomial 17,[28],⟨areaIndex (2,4,5),false,(682109/1000000)⟩⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (2,3,4),false,(247417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[390, 395, 22, 420, 11, 30, 408],⟨areaIndex (2,3,8),true,(177657/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[390, 408, 415, 19, 9, 8, 6],⟨areaIndex (4,5,7),true,(170193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[42, 396, 412, 17, 27, 26, 401],⟨areaIndex (3,4,7),true,(132173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[3, 0, 407, 410, 6, 26, 13],⟨areaIndex (0,5,7),true,(217203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 1, 408, 411, 6, 9],⟨areaIndex (3,5,7),false,(385731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[6, 400, 25, 18, 35, 10],⟨areaIndex (3,4,8),true,(53941/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(53941/500000)⟩, ⟨areaIndex (3,5,7),false,(385731/1000000)⟩, ⟨areaIndex (0,5,7),true,(217203/500000)⟩,
   ⟨areaIndex (3,4,7),true,(132173/1000000)⟩, ⟨areaIndex (4,5,7),true,(170193/500000)⟩, ⟨areaIndex (2,3,8),true,(177657/500000)⟩,
   ⟨areaIndex (2,3,4),false,(247417/500000)⟩, ⟨areaIndex (2,4,5),false,(682109/1000000)⟩, ⟨areaIndex (2,3,5),false,(353221/500000)⟩,
   ⟨areaIndex (0,2,5),true,(410061/1000000)⟩, ⟨areaIndex (1,2,5),true,(166393/500000)⟩, ⟨areaIndex (3,4,5),true,(146779/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[384, 401, 404, 0, 29, 16],⟨areaIndex (0,5,8),true,(224193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[385, 402, 405, 1, 16, 34, 11],⟨areaIndex (1,2,8),true,(345357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[386, 403, 406, 2, 423, 16],⟨areaIndex (1,5,8),true,(122461/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(122461/500000)⟩, ⟨areaIndex (1,2,8),true,(345357/1000000)⟩, ⟨areaIndex (0,5,8),true,(224193/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(410061/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(539599/1000000)⟩, ⟨areaIndex (0,3,8),true,(69921/200000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(410061/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(217203/500000)⟩,
   ⟨areaIndex (0,5,8),true,(224193/1000000)⟩, ⟨areaIndex (0,7,8),true,(272297/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(166393/500000)⟩, ⟨areaIndex (1,2,4),true,(96509/250000)⟩, ⟨areaIndex (1,2,7),true,(73393/500000)⟩,
   ⟨areaIndex (1,2,8),true,(345357/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(122461/500000)⟩, ⟨areaIndex (2,3,4),true,(317891/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(353221/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(177657/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(682109/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(295163/1000000)⟩, ⟨areaIndex (3,5,7),false,(385731/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(170193/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmmmStage0
