module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(621449/1000000)), ((21139/200000),(201211/500000)), ((123173/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(458097/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((208749/500000),(881851/1000000)), ((11539/62500),(340977/500000)), ((39739/200000),(758073/1000000)), ((53647/125000),(444261/500000)), ((159939/200000),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (6,7,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(308332422603/500000000000)⟩, ⟨areaIndex (3,5,9),false,(161153073/200000000)⟩, ⟨areaIndex (2,4,5),false,(15623057193/25000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(9376942807/25000000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(289007179839/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(21883231/40000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (308332422603/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (161153073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (15623057193/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (9376942807/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (289007179839/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (21883231/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 3 5 7 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 3 5 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 5 9 0 4 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 5 9 1 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 5 9 1 4 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,4,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,7,8,9)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,2,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,3,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def relation24 : Relation := .fan (0,4,7) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (0,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (1,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 8 1 2 3 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 49, 13],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[58, 36, 56, 42, 6],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 29, 38, 34, 7],⟨areaIndex (3,4,8),true,(110533/1000000)⟩⟩, .regular ⟨.polynomial 3,[39, 29, 38, 30, 8],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 14, 28, 22, 5],⟨areaIndex (2,5,8),true,(112301/1000000)⟩⟩, .regular ⟨.polynomial 5,[3, 31, 53, 46, 8],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 15, 51, 2, 5],⟨areaIndex (4,7,9),true,(108607/1000000)⟩⟩, .regular ⟨.polynomial 7,[26, 34, 19, 39, 25, 35, 9],⟨areaIndex (3,7,8),true,(55589/500000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 34, 18, 40, 25, 35, 10],⟨areaIndex (3,8,9),true,(138859/1000000)⟩⟩, .regular ⟨.polynomial 9,[59, 19, 23, 55, 58, 20, 9],⟨areaIndex (0,7,8),true,(49089/500000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 20, 37, 44, 46, 34, 10],⟨areaIndex (1,2,8),true,(63869/500000)⟩⟩, .regular ⟨.polynomial 11,[48, 21, 25, 45, 47, 22, 11],⟨areaIndex (1,7,8),true,(99687/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(99687/1000000)⟩, ⟨areaIndex (1,2,8),true,(63869/500000)⟩, ⟨areaIndex (0,7,8),true,(49089/500000)⟩,
   ⟨areaIndex (3,8,9),true,(138859/1000000)⟩, ⟨areaIndex (3,7,8),true,(55589/500000)⟩, ⟨areaIndex (4,7,9),true,(108607/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(102073/1000000)⟩, ⟨areaIndex (2,5,8),true,(112301/1000000)⟩, ⟨areaIndex (4,8,9),true,(116627/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(110533/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 2, 26],⟨areaIndex (0,4,7),true,(142089/500000)⟩⟩, .regular ⟨.polynomial 13,[3, 58, 22],⟨areaIndex (0,8,9),true,(142089/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 50, 41],⟨areaIndex (1,2,4),true,(156869/500000)⟩⟩, .regular ⟨.polynomial 15,[51, 3, 29],⟨areaIndex (1,4,7),true,(285687/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 39, 8],⟨areaIndex (2,3,8),true,(148589/500000)⟩⟩, .regular ⟨.polynomial 17,[44, 12, 32],⟨areaIndex (2,4,5),true,(298301/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 40, 11],⟨areaIndex (2,4,9),true,(294607/1000000)⟩⟩, .regular ⟨.polynomial 19,[37, 11, 31],⟨areaIndex (3,5,7),true,(148589/500000)⟩⟩,
   .regular ⟨.polynomial 20,[38, 11, 30],⟨areaIndex (3,5,9),true,(324859/1000000)⟩⟩, .regular ⟨.polynomial 21,[65],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 22,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[54],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(324859/1000000)⟩, ⟨areaIndex (3,5,7),true,(148589/500000)⟩, ⟨areaIndex (2,4,9),true,(294607/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(298301/1000000)⟩, ⟨areaIndex (2,3,8),true,(148589/500000)⟩, ⟨areaIndex (1,4,7),true,(285687/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(156869/500000)⟩, ⟨areaIndex (0,8,9),true,(142089/500000)⟩, ⟨areaIndex (0,4,7),true,(142089/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(701699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[33, 22, 74, 76, 78, 63, 9],⟨areaIndex (1,7,8),true,(57311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[33, 19, 71, 13, 83, 11, 67],⟨areaIndex (1,2,7),true,(29081/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[34, 23, 13, 76, 84, 12, 68],⟨areaIndex (1,2,8),true,(164271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[33, 55, 64, 0, 26, 22, 35],⟨areaIndex (0,8,9),false,(645421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[34, 56, 65, 1, 70, 32],⟨areaIndex (1,8,9),false,(668769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[35, 57, 66, 2, 36, 5],⟨areaIndex (2,3,8),false,(616669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[36, 58, 67, 3, 66, 12],⟨areaIndex (4,8,9),true,(118497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[36, 48, 65, 70, 84, 83, 18],⟨areaIndex (0,7,8),true,(118257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[3, 42, 66, 7, 73, 30, 53],⟨areaIndex (3,4,7),true,(158583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[4, 43, 67, 8, 69, 2],⟨areaIndex (4,7,9),true,(112987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 1, 63, 64, 66, 17],⟨areaIndex (2,5,7),true,(26303/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(26303/200000)⟩, ⟨areaIndex (4,7,9),true,(112987/1000000)⟩, ⟨areaIndex (3,4,7),true,(158583/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(118257/1000000)⟩, ⟨areaIndex (4,8,9),true,(118497/1000000)⟩, ⟨areaIndex (2,3,8),false,(616669/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(668769/1000000)⟩, ⟨areaIndex (0,8,9),false,(645421/1000000)⟩, ⟨areaIndex (1,2,8),true,(164271/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(29081/250000)⟩, ⟨areaIndex (1,7,8),true,(57311/500000)⟩, ⟨areaIndex (2,3,4),false,(701699/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 2, 64, 65, 13, 57],⟨areaIndex (3,5,7),false,(130851/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 3, 65, 66, 39, 13],⟨areaIndex (4,5,7),false,(49983/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 56, 33, 21, 95, 94, 92],⟨areaIndex (0,1,8),true,(3209/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 31, 62, 68, 96, 95, 0],⟨areaIndex (0,1,7),true,(53131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 52, 32, 58, 96, 94, 0],⟨areaIndex (0,1,8),true,(13251/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 53, 33, 59, 72, 5],⟨areaIndex (2,5,8),true,(117343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 54, 56, 57, 27, 20, 15],⟨areaIndex (1,2,8),true,(183323/1000000)⟩⟩, .regular ⟨.polynomial 24,[92, 10, 57],⟨areaIndex (0,4,7),true,(304257/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 89, 53],⟨areaIndex (0,8,9),true,(304257/1000000)⟩⟩, .regular ⟨.polynomial 26,[18, 83, 74],⟨areaIndex (1,2,3),true,(75581/250000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 82, 73],⟨areaIndex (1,2,4),true,(369323/1000000)⟩⟩, .regular ⟨.polynomial 28,[74, 5, 62],⟨areaIndex (2,4,5),true,(303343/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(303343/1000000)⟩, ⟨areaIndex (1,2,4),true,(369323/1000000)⟩, ⟨areaIndex (1,2,3),true,(75581/250000)⟩,
   ⟨areaIndex (0,8,9),true,(304257/1000000)⟩, ⟨areaIndex (0,4,7),true,(304257/1000000)⟩, ⟨areaIndex (1,2,8),true,(183323/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(117343/1000000)⟩, ⟨areaIndex (0,1,8),true,(13251/125000)⟩, ⟨areaIndex (0,1,7),true,(53131/500000)⟩,
   ⟨areaIndex (0,1,8),true,(3209/31250)⟩, ⟨areaIndex (4,5,7),false,(49983/100000)⟩, ⟨areaIndex (3,5,7),false,(130851/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[76, 70, 13],⟨areaIndex (2,4,9),true,(298987/1000000)⟩⟩, .regular ⟨.polynomial 30,[80, 77, 78, 1, 24],⟨areaIndex (2,5,7),true,(132183/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[86, 1, 85, 77, 55],⟨areaIndex (4,8,9),true,(59511/500000)⟩⟩, .regular ⟨.polynomial 31,[82, 63, 1, 69, 14],⟨areaIndex (2,5,8),true,(58719/500000)⟩⟩,
   .regular ⟨.polynomial 5,[50, 3, 100, 93, 55],⟨areaIndex (0,2,9),true,(13027/125000)⟩⟩, .regular ⟨.polynomial 6,[101, 62, 98, 2, 24],⟨areaIndex (4,7,9),true,(117149/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[34, 81, 66, 86, 72, 82, 56],⟨areaIndex (3,7,8),true,(28471/250000)⟩⟩, .regular ⟨.polynomial 8,[73, 6, 65, 87, 34, 82, 57],⟨areaIndex (3,8,9),true,(74329/500000)⟩⟩,
   .regular ⟨.polynomial 17,[83, 4, 71],⟨areaIndex (2,4,5),true,(151719/500000)⟩⟩, .regular ⟨.polynomial 18,[85, 79, 3],⟨areaIndex (2,4,9),true,(303149/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[76, 3, 70],⟨areaIndex (3,5,7),true,(74971/250000)⟩⟩, .regular ⟨.polynomial 20,[77, 3, 69],⟨areaIndex (3,5,9),true,(167329/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(167329/500000)⟩, ⟨areaIndex (3,5,7),true,(74971/250000)⟩, ⟨areaIndex (2,4,9),true,(303149/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(151719/500000)⟩, ⟨areaIndex (3,8,9),true,(74329/500000)⟩, ⟨areaIndex (3,7,8),true,(28471/250000)⟩,
   ⟨areaIndex (4,7,9),true,(117149/1000000)⟩, ⟨areaIndex (0,2,9),true,(13027/125000)⟩, ⟨areaIndex (2,5,8),true,(58719/500000)⟩,
   ⟨areaIndex (4,8,9),true,(59511/500000)⟩, ⟨areaIndex (2,5,7),true,(132183/1000000)⟩, ⟨areaIndex (2,4,9),true,(298987/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[14],⟨areaIndex (1,2,5),true,(75581/250000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(348281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[69, 8, 107, 18, 119, 15, 103],⟨areaIndex (1,2,7),true,(122197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[70, 12, 18, 112, 120, 16, 104],⟨areaIndex (1,2,8),true,(94261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[69, 91, 100, 0, 62, 11, 71],⟨areaIndex (0,8,9),false,(161291/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[70, 92, 101, 1, 71, 3],⟨areaIndex (2,3,8),false,(612763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[71, 93, 102, 2, 101, 8],⟨areaIndex (4,8,9),true,(119521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[71, 83, 100, 105, 26, 118, 22],⟨areaIndex (0,7,8),true,(30657/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 34, 96, 97, 99, 11],⟨areaIndex (2,5,7),true,(13317/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 35, 97, 98, 46, 90],⟨areaIndex (3,5,7),false,(652391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 36, 98, 99, 72, 46],⟨areaIndex (4,5,7),false,(498907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 16, 94, 100, 128, 127, 30],⟨areaIndex (0,1,7),true,(2137/20000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(2137/20000)⟩, ⟨areaIndex (4,5,7),false,(498907/1000000)⟩, ⟨areaIndex (3,5,7),false,(652391/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(13317/100000)⟩, ⟨areaIndex (0,7,8),true,(30657/250000)⟩, ⟨areaIndex (4,8,9),true,(119521/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(612763/1000000)⟩, ⟨areaIndex (0,8,9),false,(161291/250000)⟩, ⟨areaIndex (1,2,8),true,(94261/500000)⟩,
   ⟨areaIndex (1,2,7),true,(122197/1000000)⟩, ⟨areaIndex (2,3,4),false,(348281/500000)⟩, ⟨areaIndex (1,2,5),true,(75581/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 84, 17, 90, 128, 126, 0],⟨areaIndex (0,1,8),true,(106129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 85, 18, 91, 104, 4],⟨areaIndex (2,5,8),true,(23583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 86, 88, 89, 27, 13, 11],⟨areaIndex (1,2,8),true,(2523/12500)⟩⟩, .regular ⟨.polynomial 24,[124, 7, 89],⟨areaIndex (0,4,7),true,(77157/250000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 121, 85],⟨areaIndex (0,8,9),true,(77157/250000)⟩⟩, .regular ⟨.polynomial 26,[14, 115, 106],⟨areaIndex (1,2,3),true,(308197/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 114, 105],⟨areaIndex (1,2,4),true,(1212/3125)⟩⟩, .regular ⟨.polynomial 28,[106, 5, 94],⟨areaIndex (2,4,5),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 30,[111, 108, 109, 0, 18],⟨areaIndex (2,5,7),true,(66617/500000)⟩⟩, .regular ⟨.polynomial 31,[112, 93, 0, 99, 11],⟨areaIndex (2,5,8),true,(29481/250000)⟩⟩,
   .regular ⟨.polynomial 5,[80, 24, 130, 123, 85],⟨areaIndex (0,2,9),true,(52331/500000)⟩⟩, .regular ⟨.polynomial 6,[131, 92, 128, 16, 18],⟨areaIndex (4,7,9),true,(29317/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(29317/250000)⟩, ⟨areaIndex (0,2,9),true,(52331/500000)⟩, ⟨areaIndex (2,5,8),true,(29481/250000)⟩,
   ⟨areaIndex (2,5,7),true,(66617/500000)⟩, ⟨areaIndex (2,4,5),true,(60783/200000)⟩, ⟨areaIndex (1,2,4),true,(1212/3125)⟩,
   ⟨areaIndex (1,2,3),true,(308197/1000000)⟩, ⟨areaIndex (0,8,9),true,(77157/250000)⟩, ⟨areaIndex (0,4,7),true,(77157/250000)⟩,
   ⟨areaIndex (1,2,8),true,(2523/12500)⟩, ⟨areaIndex (2,5,8),true,(23583/200000)⟩, ⟨areaIndex (0,1,8),true,(106129/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[25, 111, 96, 116, 102, 112, 86],⟨areaIndex (3,7,8),true,(57143/500000)⟩⟩, .regular ⟨.polynomial 8,[103, 27, 95, 117, 25, 112, 87],⟨areaIndex (3,8,9),true,(30147/200000)⟩⟩,
   .regular ⟨.polynomial 17,[113, 4, 101],⟨areaIndex (2,4,5),true,(75981/250000)⟩⟩, .regular ⟨.polynomial 18,[115, 109, 3],⟨areaIndex (2,4,9),true,(75817/250000)⟩⟩,
   .regular ⟨.polynomial 19,[106, 3, 100],⟨areaIndex (3,5,7),true,(150143/500000)⟩⟩, .regular ⟨.polynomial 20,[107, 3, 99],⟨areaIndex (3,5,9),true,(67347/200000)⟩⟩,
   .regular ⟨.polynomial 21,[12],⟨areaIndex (1,2,5),true,(308197/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(174019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[99, 8, 137, 16, 149, 13, 133],⟨areaIndex (1,2,7),true,(62077/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[98, 120, 129, 18, 91, 10, 100],⟨areaIndex (0,8,9),false,(64511/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[99, 121, 130, 19, 100, 2],⟨areaIndex (2,3,8),false,(612393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[100, 122, 131, 20, 130, 7],⟨areaIndex (4,8,9),true,(7471/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(7471/62500)⟩, ⟨areaIndex (2,3,8),false,(612393/1000000)⟩, ⟨areaIndex (0,8,9),false,(64511/100000)⟩,
   ⟨areaIndex (1,2,7),true,(62077/500000)⟩, ⟨areaIndex (2,3,4),false,(174019/250000)⟩, ⟨areaIndex (1,2,5),true,(308197/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(67347/200000)⟩, ⟨areaIndex (3,5,7),true,(150143/500000)⟩, ⟨areaIndex (2,4,9),true,(75817/250000)⟩,
   ⟨areaIndex (2,4,5),true,(75981/250000)⟩, ⟨areaIndex (3,8,9),true,(30147/200000)⟩, ⟨areaIndex (3,7,8),true,(57143/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[100, 112, 129, 134, 23, 147, 19],⟨areaIndex (0,7,8),true,(123221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 63, 125, 126, 128, 10],⟨areaIndex (2,5,7),true,(8333/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 64, 126, 127, 75, 119],⟨areaIndex (3,5,7),false,(326107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 65, 127, 128, 101, 75],⟨areaIndex (4,5,7),false,(498819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 15, 123, 129, 157, 156, 27],⟨areaIndex (0,1,7),true,(106877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 113, 16, 119, 157, 155, 0],⟨areaIndex (0,1,8),true,(13267/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 114, 17, 120, 133, 4],⟨areaIndex (2,5,8),true,(117969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 115, 117, 118, 24, 12, 10],⟨areaIndex (1,2,8),true,(51907/250000)⟩⟩,
   .regular ⟨.polynomial 24,[153, 7, 118],⟨areaIndex (0,4,7),true,(309221/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 150, 114],⟨areaIndex (0,8,9),true,(309221/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 144, 135],⟨areaIndex (1,2,3),true,(155077/500000)⟩⟩, .regular ⟨.polynomial 27,[3, 143, 134],⟨areaIndex (1,2,4),true,(98407/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(98407/250000)⟩, ⟨areaIndex (1,2,3),true,(155077/500000)⟩, ⟨areaIndex (0,8,9),true,(309221/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(309221/1000000)⟩, ⟨areaIndex (1,2,8),true,(51907/250000)⟩, ⟨areaIndex (2,5,8),true,(117969/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(13267/125000)⟩, ⟨areaIndex (0,1,7),true,(106877/1000000)⟩, ⟨areaIndex (4,5,7),false,(498819/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(326107/500000)⟩, ⟨areaIndex (2,5,7),true,(8333/62500)⟩, ⟨areaIndex (0,7,8),true,(123221/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[135, 5, 123],⟨areaIndex (2,4,5),true,(303969/1000000)⟩⟩, .regular ⟨.polynomial 30,[140, 137, 138, 0, 17],⟨areaIndex (2,5,7),true,(66667/500000)⟩⟩,
   .regular ⟨.polynomial 31,[141, 122, 0, 128, 11],⟨areaIndex (2,5,8),true,(11797/100000)⟩⟩, .regular ⟨.polynomial 6,[159, 120, 156, 15, 17],⟨areaIndex (4,7,9),true,(733/6250)⟩⟩,
   .regular ⟨.polynomial 7,[23, 139, 124, 144, 130, 140, 114],⟨areaIndex (3,7,8),true,(57173/500000)⟩⟩, .regular ⟨.polynomial 8,[131, 25, 123, 145, 23, 140, 115],⟨areaIndex (3,8,9),true,(75531/500000)⟩⟩,
   .regular ⟨.polynomial 17,[141, 3, 129],⟨areaIndex (2,4,5),true,(30397/100000)⟩⟩, .regular ⟨.polynomial 18,[143, 137, 3],⟨areaIndex (2,4,9),true,(3791/12500)⟩⟩,
   .regular ⟨.polynomial 19,[134, 3, 128],⟨areaIndex (3,5,7),true,(150173/500000)⟩⟩, .regular ⟨.polynomial 20,[135, 3, 127],⟨areaIndex (3,5,9),true,(168531/500000)⟩⟩,
   .regular ⟨.polynomial 21,[11],⟨areaIndex (1,2,5),true,(155077/500000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(69603/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(69603/100000)⟩, ⟨areaIndex (1,2,5),true,(155077/500000)⟩, ⟨areaIndex (3,5,9),true,(168531/500000)⟩,
   ⟨areaIndex (3,5,7),true,(150173/500000)⟩, ⟨areaIndex (2,4,9),true,(3791/12500)⟩, ⟨areaIndex (2,4,5),true,(30397/100000)⟩,
   ⟨areaIndex (3,8,9),true,(75531/500000)⟩, ⟨areaIndex (3,7,8),true,(57173/500000)⟩, ⟨areaIndex (4,7,9),true,(733/6250)⟩,
   ⟨areaIndex (2,5,8),true,(11797/100000)⟩, ⟨areaIndex (2,5,7),true,(66667/500000)⟩, ⟨areaIndex (2,4,5),true,(303969/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[127, 8, 165, 15, 177, 12, 161],⟨areaIndex (1,2,7),true,(24953/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[126, 148, 157, 17, 127, 1],⟨areaIndex (2,3,8),false,(612359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[127, 149, 158, 18, 157, 6],⟨areaIndex (4,8,9),true,(119537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[127, 139, 156, 161, 21, 174, 17],⟨areaIndex (0,7,8),true,(123301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 90, 152, 153, 155, 9],⟨areaIndex (2,5,7),true,(133343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 91, 153, 154, 102, 146],⟨areaIndex (3,5,7),false,(652197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 92, 154, 155, 128, 102],⟨areaIndex (4,5,7),false,(498811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 14, 150, 156, 184, 183, 25],⟨areaIndex (0,1,7),true,(106879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 140, 15, 146, 184, 182, 0],⟨areaIndex (0,1,8),true,(106137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 141, 16, 147, 160, 4],⟨areaIndex (2,5,8),true,(58987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 142, 144, 145, 22, 11, 9],⟨areaIndex (1,2,8),true,(209457/1000000)⟩⟩, .regular ⟨.polynomial 24,[180, 7, 145],⟨areaIndex (0,4,7),true,(309301/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(309301/1000000)⟩, ⟨areaIndex (1,2,8),true,(209457/1000000)⟩, ⟨areaIndex (2,5,8),true,(58987/500000)⟩,
   ⟨areaIndex (0,1,8),true,(106137/1000000)⟩, ⟨areaIndex (0,1,7),true,(106879/1000000)⟩, ⟨areaIndex (4,5,7),false,(498811/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(652197/1000000)⟩, ⟨areaIndex (2,5,7),true,(133343/1000000)⟩, ⟨areaIndex (0,7,8),true,(123301/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(119537/1000000)⟩, ⟨areaIndex (2,3,8),false,(612359/1000000)⟩, ⟨areaIndex (1,2,7),true,(24953/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[8, 177, 141],⟨areaIndex (0,8,9),true,(309301/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 171, 162],⟨areaIndex (1,2,3),true,(62153/200000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 170, 161],⟨areaIndex (1,2,4),true,(395457/1000000)⟩⟩, .regular ⟨.polynomial 28,[162, 5, 150],⟨areaIndex (2,4,5),true,(151987/500000)⟩⟩,
   .regular ⟨.polynomial 30,[167, 164, 165, 0, 16],⟨areaIndex (2,5,7),true,(4167/31250)⟩⟩, .regular ⟨.polynomial 31,[168, 149, 0, 155, 11],⟨areaIndex (2,5,8),true,(4719/40000)⟩⟩,
   .regular ⟨.polynomial 5,[136, 22, 186, 179, 141],⟨areaIndex (0,2,9),true,(26169/250000)⟩⟩, .regular ⟨.polynomial 7,[22, 166, 151, 171, 157, 167, 141],⟨areaIndex (3,7,8),true,(22871/200000)⟩⟩,
   .regular ⟨.polynomial 8,[158, 24, 150, 172, 22, 167, 142],⟨areaIndex (3,8,9),true,(151113/1000000)⟩⟩, .regular ⟨.polynomial 17,[168, 3, 156],⟨areaIndex (2,4,5),true,(12159/40000)⟩⟩,
   .regular ⟨.polynomial 19,[160, 2, 154],⟨areaIndex (3,5,7),true,(60071/200000)⟩⟩, .regular ⟨.polynomial 20,[161, 2, 153],⟨areaIndex (3,5,9),true,(337113/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(337113/1000000)⟩, ⟨areaIndex (3,5,7),true,(60071/200000)⟩, ⟨areaIndex (2,4,5),true,(12159/40000)⟩,
   ⟨areaIndex (3,8,9),true,(151113/1000000)⟩, ⟨areaIndex (3,7,8),true,(22871/200000)⟩, ⟨areaIndex (0,2,9),true,(26169/250000)⟩,
   ⟨areaIndex (2,5,8),true,(4719/40000)⟩, ⟨areaIndex (2,5,7),true,(4167/31250)⟩, ⟨areaIndex (2,4,5),true,(151987/500000)⟩,
   ⟨areaIndex (1,2,4),true,(395457/1000000)⟩, ⟨areaIndex (1,2,3),true,(62153/200000)⟩, ⟨areaIndex (0,8,9),true,(309301/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[10],⟨areaIndex (1,2,5),true,(62153/200000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,3,4),false,(27841/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[153, 34, 191, 14, 203, 11, 187],⟨areaIndex (1,2,7),true,(124959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[152, 174, 183, 16, 145, 8, 154],⟨areaIndex (0,8,9),false,(161277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[152, 164, 181, 186, 19, 199, 15],⟨areaIndex (0,7,8),true,(123311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 115, 177, 178, 151, 125],⟨areaIndex (4,5,7),false,(49881/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 162, 164, 165, 15, 5, 3],⟨areaIndex (1,2,8),true,(105017/500000)⟩⟩, .regular ⟨.polynomial 24,[200, 2, 165],⟨areaIndex (0,4,7),true,(309311/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 197, 161],⟨areaIndex (0,8,9),true,(309311/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 191, 182],⟨areaIndex (1,2,3),true,(310959/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 190, 181],⟨areaIndex (1,2,4),true,(198017/500000)⟩⟩, .regular ⟨.polynomial 6,[203, 164, 200, 32, 7],⟨areaIndex (4,7,9),true,(117281/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(117281/1000000)⟩, ⟨areaIndex (1,2,4),true,(198017/500000)⟩, ⟨areaIndex (1,2,3),true,(310959/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(309311/1000000)⟩, ⟨areaIndex (0,4,7),true,(309311/1000000)⟩, ⟨areaIndex (1,2,8),true,(105017/500000)⟩,
   ⟨areaIndex (4,5,7),false,(49881/100000)⟩, ⟨areaIndex (0,7,8),true,(123311/1000000)⟩, ⟨areaIndex (0,8,9),false,(161277/250000)⟩,
   ⟨areaIndex (1,2,7),true,(124959/1000000)⟩, ⟨areaIndex (2,3,4),false,(27841/40000)⟩, ⟨areaIndex (1,2,5),true,(62153/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 7,[13, 183, 168, 188, 174, 184, 158],⟨areaIndex (3,7,8),true,(114357/1000000)⟩⟩, .regular ⟨.polynomial 8,[175, 41, 167, 189, 13, 184, 159],⟨areaIndex (3,8,9),true,(1889/12500)⟩⟩,
   .regular ⟨.polynomial 16,[187, 181, 1],⟨areaIndex (2,3,8),true,(300357/1000000)⟩⟩, .regular ⟨.polynomial 18,[187, 181, 3],⟨areaIndex (2,4,9),true,(303281/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[178, 3, 172],⟨areaIndex (3,5,7),true,(300357/1000000)⟩⟩, .regular ⟨.polynomial 20,[179, 3, 171],⟨areaIndex (3,5,9),true,(2107/6250)⟩⟩,
   .regular ⟨.polynomial 21,[8],⟨areaIndex (1,2,5),true,(310959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[170, 7, 208, 11, 220, 8, 204],⟨areaIndex (1,2,7),true,(6251/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[168, 180, 197, 202, 35, 215, 11],⟨areaIndex (0,7,8),true,(123313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[15, 177, 179, 180, 10, 2, 1],⟨areaIndex (1,2,8),true,(26277/125000)⟩⟩,
   .regular ⟨.polynomial 24,[215, 1, 180],⟨areaIndex (0,4,7),true,(309313/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 205, 196],⟨areaIndex (1,2,3),true,(15551/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(15551/50000)⟩, ⟨areaIndex (0,4,7),true,(309313/1000000)⟩, ⟨areaIndex (1,2,8),true,(26277/125000)⟩,
   ⟨areaIndex (0,7,8),true,(123313/1000000)⟩, ⟨areaIndex (1,2,7),true,(6251/50000)⟩, ⟨areaIndex (1,2,5),true,(310959/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(2107/6250)⟩, ⟨areaIndex (3,5,7),true,(300357/1000000)⟩, ⟨areaIndex (2,4,9),true,(303281/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(300357/1000000)⟩, ⟨areaIndex (3,8,9),true,(1889/12500)⟩, ⟨areaIndex (3,7,8),true,(114357/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 27,[2, 204, 195],⟨areaIndex (1,2,4),true,(49527/125000)⟩⟩, .regular ⟨.polynomial 8,[187, 9, 179, 201, 7, 196, 171],⟨areaIndex (3,8,9),true,(75561/500000)⟩⟩,
   .regular ⟨.polynomial 20,[188, 0, 180],⟨areaIndex (3,5,9),true,(168561/500000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (1,2,5),true,(15551/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[179, 16, 217, 5, 229, 3, 213],⟨areaIndex (1,2,7),true,(125039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[23, 185, 187, 188, 4, 1, 0],⟨areaIndex (1,2,8),true,(210273/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 212, 203],⟨areaIndex (1,2,3),true,(311039/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 211, 202],⟨areaIndex (1,2,4),true,(396273/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (1,2,5),true,(311039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[184, 21, 222, 10, 234, 1, 218],⟨areaIndex (1,2,7),true,(25009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[28, 190, 192, 193, 2, 1, 0],⟨areaIndex (1,2,8),true,(210291/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 217, 208],⟨areaIndex (1,2,3),true,(62209/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(62209/200000)⟩, ⟨areaIndex (1,2,8),true,(210291/1000000)⟩, ⟨areaIndex (1,2,7),true,(25009/200000)⟩,
   ⟨areaIndex (1,2,5),true,(311039/1000000)⟩, ⟨areaIndex (1,2,4),true,(396273/1000000)⟩, ⟨areaIndex (1,2,3),true,(311039/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(210273/1000000)⟩, ⟨areaIndex (1,2,7),true,(125039/1000000)⟩, ⟨areaIndex (1,2,5),true,(15551/50000)⟩,
   ⟨areaIndex (3,5,9),true,(168561/500000)⟩, ⟨areaIndex (3,8,9),true,(75561/500000)⟩, ⟨areaIndex (1,2,4),true,(49527/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[1, 216, 207],⟨areaIndex (1,2,4),true,(396291/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (1,2,5),true,(62209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[189, 26, 227, 15, 239, 1, 223],⟨areaIndex (1,2,7),true,(125047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[33, 195, 197, 198, 2, 1, 0],⟨areaIndex (1,2,8),true,(26287/125000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 222, 213],⟨areaIndex (1,2,3),true,(311047/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 221, 212],⟨areaIndex (1,2,4),true,(49537/125000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 198, 225, 209, 4, 29, 163],⟨areaIndex (1,7,8),true,(133253/1000000)⟩⟩, .regular ⟨.polynomial 15,[223, 0, 201],⟨areaIndex (1,4,7),true,(319253/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(319253/1000000)⟩, ⟨areaIndex (1,7,8),true,(133253/1000000)⟩, ⟨areaIndex (1,2,4),true,(49537/125000)⟩,
   ⟨areaIndex (1,2,3),true,(311047/1000000)⟩, ⟨areaIndex (1,2,8),true,(26287/125000)⟩, ⟨areaIndex (1,2,7),true,(125047/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(62209/200000)⟩, ⟨areaIndex (1,2,4),true,(396291/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(49537/125000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(319253/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(300357/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(300357/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(168561/500000)⟩]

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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlStage0
