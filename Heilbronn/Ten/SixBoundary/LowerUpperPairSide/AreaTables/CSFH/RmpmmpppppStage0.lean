module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmpppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((21133/200000),(568803/1000000)), ((156123/500000),(417923/500000)), ((365581/500000),(1)), ((119863/1000000),(663527/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(32300488341/40000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(17117/40000)⟩,
   ⟨areaIndex (1,2,9),false,(257409327907/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(12039905583/20000000000)⟩, ⟨areaIndex (0,2,9),false,(27524845341/40000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,1,4),false,(149578551/200000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(7699511659/40000000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(19417486459/50000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(7960094417/20000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (32300488341/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (17117/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (257409327907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (12039905583/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (27524845341/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (442486661/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (149578551/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (7699511659/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (19417486459/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7960094417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 2 1 3 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 1 2 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 4 2 5 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 7 0 2 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 7 2 3 5 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 9 0 2 3 4

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 9 2 4 7 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 3 8 0 1 2 4

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 0 2 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 9 0 1 2 4

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 9 0 2 3 4

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 9 1 2 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,4,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,2,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,5,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[(0,2,4),(0,2,9)]), ((-20164/15625),[(0,2,4)]), ((-20164/15625),[(0,4,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,1,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,2,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,3,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,3,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,5,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,8,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 0 7 2 3 4 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 8 2 3 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 5 1 3 4 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 5 1 3 7 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 7 0 3 4 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 8 2 3 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,2,3,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,2,4,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,2,4,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,2,7,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def terms64 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation65 : Relation := .fan (0,4,9) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 5 1 4 7 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,2,3,4)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,2,4,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (2,3,7,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (1,2,3) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (1,2,4) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (1,2,9) 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 0 8 1 2 3 4

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 0 8 3 4 7 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 4 8 0 2 3 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,4,7,9)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 0 3 2 4 7 8

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (0,3,4,7)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (4,5,7,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def terms84 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause84 : Clause := [(terms84.index facts).getD []]

theorem clause84_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause84).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms84 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms84,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation85 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 2 4 0 1 7 9

def clause86 : Clause := [(relation86.index facts true).getD []]

def terms87 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause87 : Clause := [(terms87.index facts).getD []]

theorem clause87_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause87).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms87 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms87,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms88 : SignedPoly := [((-1),[(1,3,4),(1,4,7)]), ((-1023/1000),[(1,3,4)]), ((1023/1000),[(3,4,7)])]

def clause88 : Clause := [(terms88.index facts).getD []]

theorem clause88_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause88).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms88 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms88,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation89 : Relation := .fan (0,4,7) 8

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .fan (2,4,5) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (3,5,7) 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (4,5,7) 8

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 0 8 2 3 4 5

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 2 7 0 3 4 9

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 3 8 0 1 2 5

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 7 9 1 2 3 8

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (2,7,8,9)

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .fan (2,3,5) 7

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨0,1,3,4,7⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 2 5 1 3 4 8

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 2 7 3 4 8 9

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .six 5 7 0 1 4 8

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .affine (0,1,4,8)

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .plucker ⟨3,0,1,7,9⟩

def clause117 : Clause := [(relation117.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hbox hs,
   clause36_holds S hbox hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   clause84_holds S hs,
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   clause87_holds S hbox hs,
   clause88_holds S hs,
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 53, 26],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 47, 26],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 54, 48],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[64, 50, 61, 57, 14],⟨areaIndex (0,2,5),true,(48931/500000)⟩⟩,
   .regular ⟨.polynomial 3,[65, 49, 63, 55, 13],⟨areaIndex (0,1,9),true,(117729/1000000)⟩⟩, .regular ⟨.polynomial 4,[60, 51, 59, 53, 12],⟨areaIndex (0,2,8),true,(168699/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[67, 33, 2, 47, 15],⟨areaIndex (1,2,5),true,(104183/1000000)⟩⟩, .regular ⟨.polynomial 6,[68, 31, 61, 46, 15],⟨areaIndex (1,2,4),true,(4593/15625)⟩⟩,
   .regular ⟨.polynomial 7,[69, 28, 2, 47, 16],⟨areaIndex (1,2,8),true,(53053/500000)⟩⟩, .regular ⟨.polynomial 8,[63, 37, 60, 41, 19],⟨areaIndex (2,4,9),true,(22053/200000)⟩⟩,
   .regular ⟨.polynomial 9,[64, 32, 4, 36, 7],⟨areaIndex (0,2,7),true,(7209/62500)⟩⟩, .regular ⟨.polynomial 10,[38, 33, 37, 34, 8],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (0,2,7),true,(7209/62500)⟩, ⟨areaIndex (2,4,9),true,(22053/200000)⟩,
   ⟨areaIndex (1,2,8),true,(53053/500000)⟩, ⟨areaIndex (1,2,4),true,(4593/15625)⟩, ⟨areaIndex (1,2,5),true,(104183/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(168699/1000000)⟩, ⟨areaIndex (0,1,9),true,(117729/1000000)⟩, ⟨areaIndex (0,2,5),true,(48931/500000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[67, 30, 62, 40, 14],⟨areaIndex (0,3,9),true,(147131/1000000)⟩⟩, .regular ⟨.polynomial 12,[55, 31, 51, 41, 15],⟨areaIndex (1,3,9),true,(19211/200000)⟩⟩,
   .regular ⟨.polynomial 13,[45, 32, 42, 33, 16],⟨areaIndex (3,5,9),true,(42759/250000)⟩⟩, .regular ⟨.polynomial 14,[63, 40, 61, 44, 13],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[62, 36, 59, 41, 14],⟨areaIndex (4,8,9),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 16,[54, 6, 34, 78, 53, 13, 27],⟨areaIndex (1,5,7),true,(23719/200000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 5, 38, 78, 57, 66, 28],⟨areaIndex (1,8,9),true,(100949/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 65, 31, 73, 41, 66, 18],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[74, 53, 10, 77, 65, 60, 28],⟨areaIndex (1,4,7),true,(146403/1000000)⟩⟩, .regular ⟨.polynomial 20,[52, 54, 6, 61, 49, 3, 21],⟨areaIndex (1,3,7),true,(113283/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[54, 17, 72, 61, 76, 8, 32],⟨areaIndex (1,4,9),true,(179039/1000000)⟩⟩, .regular ⟨.polynomial 22,[49, 4, 45, 0, 48, 56, 26],⟨areaIndex (4,7,8),true,(100979/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(100979/1000000)⟩, ⟨areaIndex (1,4,9),true,(179039/1000000)⟩, ⟨areaIndex (1,3,7),true,(113283/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(146403/1000000)⟩, ⟨areaIndex (2,5,8),true,(119291/1000000)⟩, ⟨areaIndex (1,8,9),true,(100949/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(23719/200000)⟩, ⟨areaIndex (4,8,9),true,(101837/1000000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(42759/250000)⟩, ⟨areaIndex (1,3,9),true,(19211/200000)⟩, ⟨areaIndex (0,3,9),true,(147131/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[85, 8, 16, 72, 83, 53, 33],⟨areaIndex (1,3,8),true,(2601/20000)⟩⟩, .regular ⟨.polynomial 24,[79, 37, 72, 47, 21, 1, 26],⟨areaIndex (0,7,8),true,(11779/125000)⟩⟩,
   .regular ⟨.polynomial 25,[87, 39, 80, 59, 85, 47, 30],⟨areaIndex (0,7,9),true,(63887/500000)⟩⟩, .regular ⟨.polynomial 26,[59, 0, 77, 48, 81, 42, 37],⟨areaIndex (4,7,9),true,(29837/250000)⟩⟩,
   .regular ⟨.polynomial 27,[59, 61, 65, 49, 21, 43, 33],⟨areaIndex (5,7,9),true,(11761/62500)⟩⟩, .regular ⟨.polynomial 28,[77, 75, 13],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[76, 4, 6],⟨areaIndex (0,4,7),true,(288211/1000000)⟩⟩, .regular ⟨.polynomial 30,[77, 74, 14],⟨areaIndex (0,4,9),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[72, 10, 62],⟨areaIndex (1,2,3),true,(299283/1000000)⟩⟩, .regular ⟨.polynomial 32,[73, 12, 59],⟨areaIndex (1,2,4),true,(332403/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[60, 56, 10],⟨areaIndex (2,4,8),true,(286979/1000000)⟩⟩, .regular ⟨.polynomial 34,[23, 56, 6],⟨areaIndex (2,5,9),true,(386399/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(386399/1000000)⟩, ⟨areaIndex (2,4,8),true,(286979/1000000)⟩, ⟨areaIndex (1,2,4),true,(332403/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(299283/1000000)⟩, ⟨areaIndex (0,4,9),true,(287837/1000000)⟩, ⟨areaIndex (0,4,7),true,(288211/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (5,7,9),true,(11761/62500)⟩, ⟨areaIndex (4,7,9),true,(29837/250000)⟩,
   ⟨areaIndex (0,7,9),true,(63887/500000)⟩, ⟨areaIndex (0,7,8),true,(11779/125000)⟩, ⟨areaIndex (1,3,8),true,(2601/20000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[63],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 36,[1],⟨areaIndex (4,5,9),false,(613601/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5],⟨areaIndex (1,2,5),true,(299283/1000000)⟩⟩, .regular ⟨.polynomial 38,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 38,[71],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 39,[68],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[51, 68, 11, 31, 29, 70, 60],⟨areaIndex (3,7,9),true,(9871/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[52, 8, 89, 37, 52],⟨areaIndex (0,2,8),false,(250799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[53, 9, 90, 38, 14, 76],⟨areaIndex (3,4,8),true,(6637/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[54, 10, 91, 39, 32, 73, 63],⟨areaIndex (3,8,9),true,(110621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[55, 11, 92, 40, 93, 73],⟨areaIndex (4,5,8),true,(51743/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[56, 12, 93, 41, 15, 37],⟨areaIndex (4,8,9),true,(105331/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(105331/1000000)⟩, ⟨areaIndex (4,5,8),true,(51743/500000)⟩, ⟨areaIndex (3,8,9),true,(110621/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(6637/62500)⟩, ⟨areaIndex (0,2,8),false,(250799/500000)⟩, ⟨areaIndex (3,7,9),true,(9871/100000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(299283/1000000)⟩, ⟨areaIndex (4,5,9),false,(613601/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[56, 69, 21, 37, 18, 80, 66],⟨areaIndex (3,4,7),true,(124053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[56, 4, 95, 97, 59, 7],⟨areaIndex (2,3,8),false,(329407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[57, 5, 96, 98, 59, 82],⟨areaIndex (2,4,8),false,(5909/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[57, 67, 95, 99, 24, 8, 22],⟨areaIndex (7,8,9),true,(55617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[55, 73, 85, 92, 112, 107, 39],⟨areaIndex (0,3,7),true,(196807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[56, 74, 86, 93, 112, 107, 21],⟨areaIndex (0,4,7),true,(88891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[57, 75, 87, 94, 110, 48, 97],⟨areaIndex (0,7,8),true,(53337/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[58, 76, 88, 95, 30, 84, 9],⟨areaIndex (3,7,8),true,(144547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[59, 77, 89, 96, 91, 83, 70],⟨areaIndex (4,5,7),true,(63693/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[60, 78, 90, 97, 91, 22, 9],⟨areaIndex (4,7,8),true,(130269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[18, 74, 38, 87, 19, 95],⟨areaIndex (1,5,8),true,(110397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[9, 3, 81, 89, 20, 96, 0],⟨areaIndex (1,5,7),true,(13863/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(13863/62500)⟩, ⟨areaIndex (1,5,8),true,(110397/1000000)⟩, ⟨areaIndex (4,7,8),true,(130269/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(63693/200000)⟩, ⟨areaIndex (3,7,8),true,(144547/1000000)⟩, ⟨areaIndex (0,7,8),true,(53337/500000)⟩,
   ⟨areaIndex (0,4,7),true,(88891/250000)⟩, ⟨areaIndex (0,3,7),true,(196807/1000000)⟩, ⟨areaIndex (7,8,9),true,(55617/500000)⟩,
   ⟨areaIndex (2,4,8),false,(5909/10000)⟩, ⟨areaIndex (2,3,8),false,(329407/500000)⟩, ⟨areaIndex (3,4,7),true,(124053/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[10, 4, 82, 90, 91, 40],⟨areaIndex (2,5,7),true,(57403/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[62, 4, 0, 87, 89, 79, 46],⟨areaIndex (3,7,9),true,(6327/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[63, 5, 1, 88, 63],⟨areaIndex (4,5,7),false,(673771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[64, 16, 43, 28, 124, 122, 121],⟨areaIndex (0,1,8),true,(14771/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[65, 17, 44, 29, 22, 23],⟨areaIndex (3,4,8),false,(132297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[14, 7, 87, 91, 126, 124, 1],⟨areaIndex (0,1,7),true,(25247/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[15, 8, 88, 92, 120, 60],⟨areaIndex (0,2,7),true,(135777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[16, 9, 89, 93, 94, 47],⟨areaIndex (2,5,7),true,(128001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[17, 10, 90, 94, 26, 3],⟨areaIndex (3,4,7),false,(251323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 81, 11, 22, 128, 127, 3],⟨areaIndex (0,1,8),true,(61889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 82, 12, 23, 124, 66, 3],⟨areaIndex (0,2,8),true,(185969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[8, 83, 13, 24, 30, 2],⟨areaIndex (3,4,8),false,(127683/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(127683/500000)⟩, ⟨areaIndex (0,2,8),true,(185969/1000000)⟩, ⟨areaIndex (0,1,8),true,(61889/500000)⟩,
   ⟨areaIndex (3,4,7),false,(251323/1000000)⟩, ⟨areaIndex (2,5,7),true,(128001/1000000)⟩, ⟨areaIndex (0,2,7),true,(135777/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(25247/200000)⟩, ⟨areaIndex (3,4,8),false,(132297/500000)⟩, ⟨areaIndex (0,1,8),true,(14771/125000)⟩,
   ⟨areaIndex (4,5,7),false,(673771/1000000)⟩, ⟨areaIndex (3,7,9),true,(6327/62500)⟩, ⟨areaIndex (2,5,7),true,(57403/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 40 ⟨areaIndex (0,2,4), areaIndex (0,2,9), areaIndex (0,4,9), (20164/15625)⟩ [126, 80] ⟨areaIndex (0,4,9),true,(323943/1000000)⟩, .regular ⟨.polynomial 41,[18, 95],⟨areaIndex (0,2,4),true,(176631/250000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 120, 108],⟨areaIndex (0,1,4),true,(154889/500000)⟩⟩, .regular ⟨.polynomial 43,[8, 22, 105],⟨areaIndex (0,2,3),true,(26599/62500)⟩⟩,
   .regular ⟨.polynomial 0,[85, 9, 102],⟨areaIndex (0,4,7),false,(408/625)⟩⟩, .regular ⟨.polynomial 44,[10, 50, 98],⟨areaIndex (0,2,9),true,(356551/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[126, 124, 33],⟨areaIndex (0,3,4),true,(9131/31250)⟩⟩, .regular ⟨.polynomial 46,[109, 101, 23],⟨areaIndex (2,3,8),true,(330547/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[106, 102, 22],⟨areaIndex (2,4,8),true,(316269/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 102, 52],⟨areaIndex (2,5,9),true,(409177/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[104, 103, 30],⟨areaIndex (2,8,9),true,(148617/500000)⟩⟩, .regular ⟨.polynomial 50,[144, 4, 8, 7, 92],⟨areaIndex (0,1,3),true,(18037/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(18037/100000)⟩, ⟨areaIndex (2,8,9),true,(148617/500000)⟩, ⟨areaIndex (2,5,9),true,(409177/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(316269/1000000)⟩, ⟨areaIndex (2,3,8),true,(330547/1000000)⟩, ⟨areaIndex (0,3,4),true,(9131/31250)⟩,
   ⟨areaIndex (0,2,9),true,(356551/1000000)⟩, ⟨areaIndex (0,4,7),false,(408/625)⟩, ⟨areaIndex (0,2,3),true,(26599/62500)⟩,
   ⟨areaIndex (0,1,4),true,(154889/500000)⟩, ⟨areaIndex (0,2,4),true,(176631/250000)⟩, ⟨areaIndex (0,4,9),true,(323943/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[145, 11, 9, 6, 93],⟨areaIndex (0,1,9),true,(79731/500000)⟩⟩, .regular ⟨.polynomial 9,[11, 107, 14, 111, 34],⟨areaIndex (0,2,7),true,(70233/500000)⟩⟩,
   .regular ⟨.polynomial 51,[118, 4, 114, 113, 46],⟨areaIndex (2,4,9),true,(15573/125000)⟩⟩, .regular ⟨.polynomial 11,[11, 105, 8, 115, 45],⟨areaIndex (0,3,9),true,(218147/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[55, 106, 126, 116, 46],⟨areaIndex (1,3,9),true,(140493/1000000)⟩⟩, .regular ⟨.polynomial 13,[120, 107, 117, 108, 47],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 52,[137, 9, 136, 117, 99],⟨areaIndex (4,5,8),true,(6661/62500)⟩⟩, .regular ⟨.polynomial 53,[118, 109, 4, 110, 53],⟨areaIndex (2,3,4),true,(31017/250000)⟩⟩,
   .regular ⟨.polynomial 53,[119, 110, 5, 111, 50],⟨areaIndex (4,5,9),true,(49757/200000)⟩⟩, .regular ⟨.polynomial 14,[141, 12, 139, 13, 21],⟨areaIndex (0,2,8),true,(235559/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[142, 13, 140, 14, 50],⟨areaIndex (3,4,8),true,(29981/250000)⟩⟩, .regular ⟨.polynomial 18,[27, 141, 107, 21, 117, 142, 18],⟨areaIndex (2,5,8),true,(66069/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(66069/500000)⟩, ⟨areaIndex (3,4,8),true,(29981/250000)⟩, ⟨areaIndex (0,2,8),true,(235559/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(49757/200000)⟩, ⟨areaIndex (2,3,4),true,(31017/250000)⟩, ⟨areaIndex (4,5,8),true,(6661/62500)⟩,
   ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (1,3,9),true,(140493/1000000)⟩, ⟨areaIndex (0,3,9),true,(218147/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(15573/125000)⟩, ⟨areaIndex (0,2,7),true,(70233/500000)⟩, ⟨areaIndex (0,1,9),true,(79731/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 54,[4, 69, 114, 10, 124, 42, 59],⟨areaIndex (0,3,7),true,(633/3125)⟩⟩, .regular ⟨.polynomial 55,[115, 3, 10, 145, 125, 143, 55],⟨areaIndex (0,8,9),true,(137719/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[129, 131, 8, 138, 126, 38, 98],⟨areaIndex (1,3,7),true,(66509/500000)⟩⟩, .regular ⟨.polynomial 21,[7, 14, 20, 138, 25, 10, 109],⟨areaIndex (1,4,9),true,(56659/250000)⟩⟩,
   .regular ⟨.polynomial 56,[138, 32, 51, 61, 1, 127, 60],⟨areaIndex (1,4,7),true,(33143/200000)⟩⟩, .regular ⟨.polynomial 57,[39, 62, 134, 132, 12, 33, 101],⟨areaIndex (1,3,7),true,(27943/200000)⟩⟩,
   .regular ⟨.polynomial 58,[23, 124, 148, 132, 150, 128, 30],⟨areaIndex (0,2,7),true,(174149/1000000)⟩⟩, .regular ⟨.polynomial 23,[164, 8, 69, 151, 28, 23, 112],⟨areaIndex (1,3,8),true,(40967/250000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 23, 22, 9, 132, 13, 64],⟨areaIndex (4,8,9),true,(148433/1000000)⟩⟩, .regular ⟨.polynomial 25,[166, 77, 31, 138, 30, 126, 109],⟨areaIndex (0,7,9),true,(136123/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 0, 27, 127, 32, 44, 116],⟨areaIndex (4,7,9),true,(8163/62500)⟩⟩, .regular ⟨.polynomial 27,[138, 140, 144, 128, 68, 45, 112],⟨areaIndex (5,7,9),true,(217871/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(217871/1000000)⟩, ⟨areaIndex (4,7,9),true,(8163/62500)⟩, ⟨areaIndex (0,7,9),true,(136123/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(148433/1000000)⟩, ⟨areaIndex (1,3,8),true,(40967/250000)⟩, ⟨areaIndex (0,2,7),true,(174149/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(27943/200000)⟩, ⟨areaIndex (1,4,7),true,(33143/200000)⟩, ⟨areaIndex (1,4,9),true,(56659/250000)⟩,
   ⟨areaIndex (1,3,7),true,(66509/500000)⟩, ⟨areaIndex (0,8,9),true,(137719/1000000)⟩, ⟨areaIndex (0,3,7),true,(633/3125)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 60,[5, 11, 138],⟨areaIndex (0,2,3),true,(469709/1000000)⟩⟩, .regular ⟨.polynomial 61,[118, 6, 135],⟨areaIndex (0,4,7),false,(153607/250000)⟩⟩,
   .regular ⟨.polynomial 62,[119, 156, 29],⟨areaIndex (0,2,8),false,(118077/250000)⟩⟩, .regular ⟨.polynomial 62,[120, 17, 157],⟨areaIndex (2,4,8),false,(276509/500000)⟩⟩,
   .regular ⟨.polynomial 63,[9, 6, 133],⟨areaIndex (0,2,9),true,(50409/125000)⟩⟩, .regular ⟨.polynomial 28,[161, 159, 18],⟨areaIndex (0,3,4),true,(76481/250000)⟩⟩,
   .regular ⟨.polynomial 30,[160, 16, 9],⟨areaIndex (0,4,9),true,(23697/62500)⟩⟩, .regular ⟨.polynomial 31,[155, 13, 145],⟨areaIndex (1,2,3),true,(65143/200000)⟩⟩,
   .regular ⟨.polynomial 32,[156, 15, 142],⟨areaIndex (1,2,4),true,(70343/200000)⟩⟩, .regular ⟨.polynomial 34,[49, 138, 9],⟨areaIndex (2,5,9),true,(54859/125000)⟩⟩,
   .regular ⟨.polynomial 35,[31],⟨areaIndex (2,4,5),false,(109427/125000)⟩⟩, .regular ⟨.polynomial 36,[26],⟨areaIndex (2,5,9),false,(150243/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(150243/200000)⟩, ⟨areaIndex (2,4,5),false,(109427/125000)⟩, ⟨areaIndex (2,5,9),true,(54859/125000)⟩,
   ⟨areaIndex (1,2,4),true,(70343/200000)⟩, ⟨areaIndex (1,2,3),true,(65143/200000)⟩, ⟨areaIndex (0,4,9),true,(23697/62500)⟩,
   ⟨areaIndex (0,3,4),true,(76481/250000)⟩, ⟨areaIndex (0,2,9),true,(50409/125000)⟩, ⟨areaIndex (2,4,8),false,(276509/500000)⟩,
   ⟨areaIndex (0,2,8),false,(118077/250000)⟩, ⟨areaIndex (0,4,7),false,(153607/250000)⟩, ⟨areaIndex (0,2,3),true,(469709/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[2],⟨areaIndex (4,5,9),false,(70141/125000)⟩⟩, .support 64 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [38, 9] ⟨areaIndex (2,4,9),true,(136553/1000000)⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (1,2,5),true,(65143/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[132, 149, 69, 20, 35, 151, 141],⟨areaIndex (3,7,9),true,(53101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[133, 43, 170, 30, 10, 32],⟨areaIndex (3,4,8),true,(122839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[134, 44, 171, 31, 37, 153, 143],⟨areaIndex (3,8,9),true,(17237/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[135, 45, 172, 32, 11, 4],⟨areaIndex (4,8,9),true,(150427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[133, 143, 171, 175, 21, 3, 19],⟨areaIndex (7,8,9),true,(121163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[131, 149, 161, 168, 44, 19, 40],⟨areaIndex (0,3,7),true,(119731/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[132, 150, 162, 169, 54, 55, 14],⟨areaIndex (0,4,7),true,(19699/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[133, 151, 163, 170, 60, 36, 32],⟨areaIndex (0,7,8),true,(146489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[134, 152, 164, 171, 27, 51, 5],⟨areaIndex (3,7,8),true,(177389/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(177389/1000000)⟩, ⟨areaIndex (0,7,8),true,(146489/1000000)⟩, ⟨areaIndex (0,4,7),true,(19699/50000)⟩,
   ⟨areaIndex (0,3,7),true,(119731/500000)⟩, ⟨areaIndex (7,8,9),true,(121163/1000000)⟩, ⟨areaIndex (4,8,9),true,(150427/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(17237/125000)⟩, ⟨areaIndex (3,4,8),true,(122839/1000000)⟩, ⟨areaIndex (3,7,9),true,(53101/500000)⟩,
   ⟨areaIndex (1,2,5),true,(65143/200000)⟩, ⟨areaIndex (2,4,9),true,(136553/1000000)⟩, ⟨areaIndex (4,5,9),false,(70141/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[135, 153, 165, 172, 167, 159, 39],⟨areaIndex (4,5,7),true,(354423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[136, 154, 166, 173, 167, 52, 6],⟨areaIndex (4,7,8),true,(71853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 1, 66, 160, 162, 152, 44],⟨areaIndex (3,7,9),true,(10853/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 44, 39, 54, 196, 60, 193],⟨areaIndex (0,1,8),true,(125721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[17, 45, 40, 55, 96, 155],⟨areaIndex (3,5,8),false,(214189/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[18, 46, 41, 56, 18],⟨areaIndex (4,5,8),false,(427009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[26, 4, 160, 164, 199, 63, 2],⟨areaIndex (0,1,7),true,(134957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[27, 5, 161, 165, 149, 25, 187],⟨areaIndex (0,3,7),false,(520239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[28, 6, 162, 166, 167, 44],⟨areaIndex (2,5,7),true,(13893/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[29, 7, 163, 167, 99, 69],⟨areaIndex (3,4,7),false,(123013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[30, 8, 164, 168, 102, 161, 5],⟨areaIndex (3,5,7),false,(658343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[31, 9, 165, 169, 24, 5],⟨areaIndex (4,5,7),false,(81599/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(81599/125000)⟩, ⟨areaIndex (3,5,7),false,(658343/1000000)⟩, ⟨areaIndex (3,4,7),false,(123013/500000)⟩,
   ⟨areaIndex (2,5,7),true,(13893/100000)⟩, ⟨areaIndex (0,3,7),false,(520239/1000000)⟩, ⟨areaIndex (0,1,7),true,(134957/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(427009/1000000)⟩, ⟨areaIndex (3,5,8),false,(214189/500000)⟩, ⟨areaIndex (0,1,8),true,(125721/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(10853/100000)⟩, ⟨areaIndex (4,7,8),true,(71853/500000)⟩, ⟨areaIndex (4,5,7),true,(354423/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[1, 156, 12, 160, 1],⟨areaIndex (3,5,8),false,(193977/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 157, 11, 54, 70, 203, 6],⟨areaIndex (0,1,8),true,(130733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 158, 12, 55, 105, 4],⟨areaIndex (3,4,8),false,(50523/200000)⟩⟩, .regular ⟨.polynomial 41,[16, 169],⟨areaIndex (0,2,4),true,(746339/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 194, 182],⟨areaIndex (0,1,4),true,(316733/1000000)⟩⟩, .regular ⟨.polynomial 43,[46, 20, 179],⟨areaIndex (0,2,3),true,(506611/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[198, 196, 25],⟨areaIndex (0,3,4),true,(308839/1000000)⟩⟩, .regular ⟨.polynomial 65,[197, 53, 24],⟨areaIndex (0,4,9),true,(190573/500000)⟩⟩,
   .regular ⟨.polynomial 46,[182, 174, 20],⟨areaIndex (2,3,8),true,(363389/1000000)⟩⟩, .regular ⟨.polynomial 47,[179, 175, 19],⟨areaIndex (2,4,8),true,(164853/500000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 175, 46],⟨areaIndex (2,5,9),true,(449801/1000000)⟩⟩, .regular ⟨.polynomial 49,[177, 176, 27],⟨areaIndex (2,8,9),true,(307163/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(307163/1000000)⟩, ⟨areaIndex (2,5,9),true,(449801/1000000)⟩, ⟨areaIndex (2,4,8),true,(164853/500000)⟩,
   ⟨areaIndex (2,3,8),true,(363389/1000000)⟩, ⟨areaIndex (0,4,9),true,(190573/500000)⟩, ⟨areaIndex (0,3,4),true,(308839/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(506611/1000000)⟩, ⟨areaIndex (0,1,4),true,(316733/1000000)⟩, ⟨areaIndex (0,2,4),true,(746339/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(50523/200000)⟩, ⟨areaIndex (0,1,8),true,(130733/1000000)⟩, ⟨areaIndex (3,5,8),false,(193977/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 50,[217, 5, 7, 6, 165],⟨areaIndex (0,1,3),true,(42919/200000)⟩⟩, .regular ⟨.polynomial 3,[218, 5, 8, 44, 166],⟨areaIndex (0,1,9),true,(37019/200000)⟩⟩,
   .regular ⟨.polynomial 66,[66, 17, 189, 184, 39],⟨areaIndex (2,3,7),true,(93417/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 177, 8, 187, 117],⟨areaIndex (0,3,9),true,(30979/125000)⟩⟩,
   .regular ⟨.polynomial 52,[207, 6, 206, 187, 169],⟨areaIndex (4,5,8),true,(107993/1000000)⟩⟩, .regular ⟨.polynomial 53,[188, 179, 39, 180, 40],⟨areaIndex (2,3,4),true,(137653/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[189, 180, 40, 181, 120],⟨areaIndex (4,5,9),true,(126211/500000)⟩⟩, .regular ⟨.polynomial 14,[211, 9, 209, 10, 16],⟨areaIndex (0,2,8),true,(127581/500000)⟩⟩,
   .regular ⟨.polynomial 14,[212, 10, 210, 11, 53],⟨areaIndex (3,4,8),true,(68237/500000)⟩⟩, .regular ⟨.polynomial 67,[204, 183, 65, 193, 128],⟨areaIndex (1,3,9),true,(153673/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[25, 212, 178, 18, 188, 213, 56],⟨areaIndex (2,5,8),true,(148071/1000000)⟩⟩, .regular ⟨.polynomial 54,[5, 61, 185, 64, 195, 37, 27],⟨areaIndex (2,4,9),true,(68789/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(68789/500000)⟩, ⟨areaIndex (2,5,8),true,(148071/1000000)⟩, ⟨areaIndex (1,3,9),true,(153673/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(68237/500000)⟩, ⟨areaIndex (0,2,8),true,(127581/500000)⟩, ⟨areaIndex (4,5,9),true,(126211/500000)⟩,
   ⟨areaIndex (2,3,4),true,(137653/1000000)⟩, ⟨areaIndex (4,5,8),true,(107993/1000000)⟩, ⟨areaIndex (0,3,9),true,(30979/125000)⟩,
   ⟨areaIndex (2,3,7),true,(93417/1000000)⟩, ⟨areaIndex (0,1,9),true,(37019/200000)⟩, ⟨areaIndex (0,1,3),true,(42919/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 55,[186, 4, 0, 216, 196, 214, 126],⟨areaIndex (0,8,9),true,(73813/500000)⟩⟩, .regular ⟨.polynomial 21,[7, 11, 18, 208, 21, 3, 179],⟨areaIndex (1,4,9),true,(51151/200000)⟩⟩,
   .regular ⟨.polynomial 57,[35, 47, 203, 201, 4, 29, 50],⟨areaIndex (1,3,7),true,(80697/500000)⟩⟩, .regular ⟨.polynomial 68,[64, 48, 204, 198, 1, 30, 51],⟨areaIndex (1,4,7),true,(37969/200000)⟩⟩,
   .regular ⟨.polynomial 58,[21, 194, 218, 13, 220, 198, 25],⟨areaIndex (0,2,7),true,(22791/125000)⟩⟩, .regular ⟨.polynomial 23,[234, 8, 56, 221, 24, 20, 182],⟨areaIndex (1,3,8),true,(91029/500000)⟩⟩,
   .regular ⟨.polynomial 59,[84, 20, 19, 9, 202, 13, 134],⟨areaIndex (4,8,9),true,(1657/10000)⟩⟩, .regular ⟨.polynomial 25,[236, 68, 27, 208, 26, 196, 179],⟨areaIndex (0,7,9),true,(71539/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 0, 25, 197, 28, 41, 186],⟨areaIndex (4,7,9),true,(73119/500000)⟩⟩, .regular ⟨.polynomial 27,[208, 210, 214, 198, 54, 42, 182],⟨areaIndex (5,7,9),true,(3518/15625)⟩⟩,
   .regular ⟨.polynomial 69,[187, 27, 136],⟨areaIndex (0,2,3),false,(439369/500000)⟩⟩, .regular ⟨.polynomial 60,[6, 50, 20],⟨areaIndex (0,2,3),true,(515207/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(515207/1000000)⟩, ⟨areaIndex (0,2,3),false,(439369/500000)⟩, ⟨areaIndex (5,7,9),true,(3518/15625)⟩,
   ⟨areaIndex (4,7,9),true,(73119/500000)⟩, ⟨areaIndex (0,7,9),true,(71539/500000)⟩, ⟨areaIndex (4,8,9),true,(1657/10000)⟩,
   ⟨areaIndex (1,3,8),true,(91029/500000)⟩, ⟨areaIndex (0,2,7),true,(22791/125000)⟩, ⟨areaIndex (1,4,7),true,(37969/200000)⟩,
   ⟨areaIndex (1,3,7),true,(80697/500000)⟩, ⟨areaIndex (1,4,9),true,(51151/200000)⟩, ⟨areaIndex (0,8,9),true,(73813/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 61,[189, 7, 206],⟨areaIndex (0,4,7),false,(606249/1000000)⟩⟩, .regular ⟨.polynomial 62,[190, 227, 27],⟨areaIndex (0,2,8),false,(458871/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[191, 18, 228],⟨areaIndex (2,4,8),false,(106683/200000)⟩⟩, .regular ⟨.polynomial 70,[192, 70, 146],⟨areaIndex (0,4,9),false,(156861/200000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 8, 205],⟨areaIndex (0,2,9),true,(209203/500000)⟩⟩, .regular ⟨.polynomial 28,[233, 231, 20],⟨areaIndex (0,3,4),true,(161237/500000)⟩⟩,
   .regular ⟨.polynomial 30,[232, 17, 11],⟨areaIndex (0,4,9),true,(203163/500000)⟩⟩, .regular ⟨.polynomial 31,[227, 16, 28],⟨areaIndex (1,2,3),true,(347811/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[228, 16, 214],⟨areaIndex (1,2,4),true,(75169/200000)⟩⟩, .regular ⟨.polynomial 71,[30, 211, 57],⟨areaIndex (2,3,8),true,(181903/500000)⟩⟩,
   .regular ⟨.polynomial 34,[49, 211, 12],⟨areaIndex (2,5,9),true,(228541/500000)⟩⟩, .regular ⟨.polynomial 36,[28],⟨areaIndex (2,5,9),false,(373789/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(373789/500000)⟩, ⟨areaIndex (2,5,9),true,(228541/500000)⟩, ⟨areaIndex (2,3,8),true,(181903/500000)⟩,
   ⟨areaIndex (1,2,4),true,(75169/200000)⟩, ⟨areaIndex (1,2,3),true,(347811/1000000)⟩, ⟨areaIndex (0,4,9),true,(203163/500000)⟩,
   ⟨areaIndex (0,3,4),true,(161237/500000)⟩, ⟨areaIndex (0,2,9),true,(209203/500000)⟩, ⟨areaIndex (0,4,9),false,(156861/200000)⟩,
   ⟨areaIndex (2,4,8),false,(106683/200000)⟩, ⟨areaIndex (0,2,8),false,(458871/1000000)⟩, ⟨areaIndex (0,4,7),false,(606249/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[1],⟨areaIndex (4,5,9),false,(271459/500000)⟩⟩, .support 64 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [37, 10] ⟨areaIndex (2,4,9),true,(147001/1000000)⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (1,2,5),true,(347811/1000000)⟩⟩, .regular ⟨.polynomial 39,[33],⟨areaIndex (2,4,5),false,(862347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[205, 222, 66, 23, 36, 224, 214],⟨areaIndex (3,7,9),true,(109333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[206, 43, 243, 33, 18, 155],⟨areaIndex (2,3,8),false,(310133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[207, 44, 244, 34, 38, 226, 216],⟨areaIndex (3,8,9),true,(75453/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[208, 45, 245, 35, 12, 5],⟨areaIndex (4,8,9),true,(167471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[205, 41, 29, 240, 51, 52, 14],⟨areaIndex (0,4,7),true,(417409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[206, 42, 30, 241, 235, 47, 36],⟨areaIndex (4,7,8),true,(153873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[205, 223, 235, 242, 45, 22, 42],⟨areaIndex (0,3,7),true,(274903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[206, 224, 236, 243, 57, 39, 34],⟨areaIndex (0,7,8),true,(78131/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(78131/500000)⟩, ⟨areaIndex (0,3,7),true,(274903/1000000)⟩, ⟨areaIndex (4,7,8),true,(153873/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(417409/1000000)⟩, ⟨areaIndex (4,8,9),true,(167471/1000000)⟩, ⟨areaIndex (3,8,9),true,(75453/500000)⟩,
   ⟨areaIndex (2,3,8),false,(310133/500000)⟩, ⟨areaIndex (3,7,9),true,(109333/1000000)⟩, ⟨areaIndex (2,4,5),false,(862347/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(347811/1000000)⟩, ⟨areaIndex (2,4,9),true,(147001/1000000)⟩, ⟨areaIndex (4,5,9),false,(271459/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[207, 225, 237, 244, 30, 14, 5],⟨areaIndex (3,7,8),true,(194993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[208, 226, 238, 245, 240, 232, 42],⟨areaIndex (4,5,7),true,(178373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[166, 222, 39, 16, 169, 224, 13],⟨areaIndex (4,8,9),false,(41481/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[9, 2, 229, 48, 170, 225, 0],⟨areaIndex (4,7,9),false,(60893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 2, 67, 234, 46, 239],⟨areaIndex (2,3,7),true,(97021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 48, 42, 55, 270, 60, 267],⟨areaIndex (0,1,8),true,(16427/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[14, 49, 43, 56, 21, 15],⟨areaIndex (1,2,8),true,(39503/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[15, 50, 44, 57, 15],⟨areaIndex (4,5,8),false,(38457/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[29, 10, 234, 238, 273, 63, 2],⟨areaIndex (0,1,7),true,(27741/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[30, 11, 235, 239, 34, 27, 261],⟨areaIndex (0,3,7),false,(31243/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[31, 12, 236, 240, 25, 3],⟨areaIndex (1,2,7),true,(24991/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[32, 13, 237, 241, 242, 48],⟨areaIndex (2,5,7),true,(146813/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(146813/1000000)⟩, ⟨areaIndex (1,2,7),true,(24991/250000)⟩, ⟨areaIndex (0,3,7),false,(31243/62500)⟩,
   ⟨areaIndex (0,1,7),true,(27741/200000)⟩, ⟨areaIndex (4,5,8),false,(38457/100000)⟩, ⟨areaIndex (1,2,8),true,(39503/200000)⟩,
   ⟨areaIndex (0,1,8),true,(16427/125000)⟩, ⟨areaIndex (2,3,7),true,(97021/1000000)⟩, ⟨areaIndex (4,7,9),false,(60893/200000)⟩,
   ⟨areaIndex (4,8,9),false,(41481/100000)⟩, ⟨areaIndex (4,5,7),true,(178373/500000)⟩, ⟨areaIndex (3,7,8),true,(194993/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[33, 14, 238, 242, 174, 69],⟨areaIndex (3,4,7),false,(121671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[34, 15, 239, 243, 177, 236, 72],⟨areaIndex (3,5,7),false,(642157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[35, 16, 240, 244, 22, 6],⟨areaIndex (4,5,7),false,(628699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 231, 14, 235, 31, 24, 4],⟨areaIndex (1,2,8),true,(211117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[2, 232, 15, 236, 2],⟨areaIndex (3,5,8),false,(88541/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 233, 19, 60, 72, 279, 8],⟨areaIndex (0,1,8),true,(66973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 234, 20, 61, 181, 5],⟨areaIndex (3,4,8),false,(249973/1000000)⟩⟩, .regular ⟨.polynomial 41,[19, 245],⟨areaIndex (0,2,4),true,(47257/62500)⟩⟩,
   .regular ⟨.polynomial 42,[2, 270, 258],⟨areaIndex (0,1,4),true,(159973/500000)⟩⟩, .regular ⟨.polynomial 43,[52, 22, 16],⟨areaIndex (0,2,3),true,(138563/250000)⟩⟩,
   .regular ⟨.polynomial 65,[272, 57, 26],⟨areaIndex (0,4,9),true,(408097/1000000)⟩⟩, .regular ⟨.polynomial 72,[12, 56, 18],⟨areaIndex (1,2,3),true,(358379/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(358379/1000000)⟩, ⟨areaIndex (0,4,9),true,(408097/1000000)⟩, ⟨areaIndex (0,2,3),true,(138563/250000)⟩,
   ⟨areaIndex (0,1,4),true,(159973/500000)⟩, ⟨areaIndex (0,2,4),true,(47257/62500)⟩, ⟨areaIndex (3,4,8),false,(249973/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(66973/500000)⟩, ⟨areaIndex (3,5,8),false,(88541/250000)⟩, ⟨areaIndex (1,2,8),true,(211117/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(628699/1000000)⟩, ⟨areaIndex (3,5,7),false,(642157/1000000)⟩, ⟨areaIndex (3,4,7),false,(121671/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 73,[13, 56, 254],⟨areaIndex (1,2,4),true,(382809/1000000)⟩⟩, .regular ⟨.polynomial 74,[14, 262, 250],⟨areaIndex (1,2,9),true,(71491/250000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 252, 25],⟨areaIndex (2,3,8),true,(192507/500000)⟩⟩, .regular ⟨.polynomial 47,[257, 253, 29],⟨areaIndex (2,4,8),true,(339873/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[293, 46, 7, 6, 241],⟨areaIndex (0,1,3),true,(23517/100000)⟩⟩, .regular ⟨.polynomial 3,[294, 6, 8, 48, 242],⟨areaIndex (0,1,9),true,(194901/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[5, 256, 14, 260, 51],⟨areaIndex (1,2,7),true,(103549/1000000)⟩⟩, .regular ⟨.polynomial 66,[73, 19, 266, 261, 39],⟨areaIndex (2,3,7),true,(98279/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 254, 50, 264, 194],⟨areaIndex (0,3,9),true,(53291/200000)⟩⟩, .regular ⟨.polynomial 76,[13, 255, 51, 43, 53],⟨areaIndex (2,3,4),true,(150097/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[285, 6, 284, 265, 247],⟨areaIndex (4,5,8),true,(54533/500000)⟩⟩, .regular ⟨.polynomial 53,[266, 257, 45, 258, 197],⟨areaIndex (4,5,9),true,(127799/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(127799/500000)⟩, ⟨areaIndex (4,5,8),true,(54533/500000)⟩, ⟨areaIndex (2,3,4),true,(150097/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(53291/200000)⟩, ⟨areaIndex (2,3,7),true,(98279/1000000)⟩, ⟨areaIndex (1,2,7),true,(103549/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(194901/1000000)⟩, ⟨areaIndex (0,1,3),true,(23517/100000)⟩, ⟨areaIndex (2,4,8),true,(339873/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(192507/500000)⟩, ⟨areaIndex (1,2,9),true,(71491/250000)⟩, ⟨areaIndex (1,2,4),true,(382809/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 14,[288, 8, 286, 9, 17],⟨areaIndex (0,2,8),true,(269687/1000000)⟩⟩, .regular ⟨.polynomial 14,[289, 9, 287, 10, 59],⟨areaIndex (3,4,8),true,(146913/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[12, 260, 72, 270, 205],⟨areaIndex (1,3,9),true,(1029/6250)⟩⟩, .regular ⟨.polynomial 18,[27, 289, 255, 19, 265, 290, 62],⟨areaIndex (2,5,8),true,(152777/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 68, 262, 71, 272, 43, 30],⟨areaIndex (2,4,9),true,(19317/125000)⟩⟩, .regular ⟨.polynomial 77,[17, 291, 7, 23, 16, 293, 63],⟨areaIndex (1,3,4),true,(194031/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[69, 294, 49, 292, 264, 42, 29],⟨areaIndex (0,8,9),true,(157393/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 13, 61, 17, 23, 4, 68],⟨areaIndex (1,4,9),true,(279897/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[51, 53, 281, 279, 5, 32, 56],⟨areaIndex (1,3,7),true,(84767/500000)⟩⟩, .regular ⟨.polynomial 68,[72, 54, 282, 276, 1, 33, 57],⟨areaIndex (1,4,7),true,(209339/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[64, 272, 296, 14, 298, 276, 27],⟨areaIndex (0,2,7),true,(5973/31250)⟩⟩, .regular ⟨.polynomial 23,[312, 9, 22, 299, 26, 20, 260],⟨areaIndex (1,3,8),true,(48903/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(48903/250000)⟩, ⟨areaIndex (0,2,7),true,(5973/31250)⟩, ⟨areaIndex (1,4,7),true,(209339/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(84767/500000)⟩, ⟨areaIndex (1,4,9),true,(279897/1000000)⟩, ⟨areaIndex (0,8,9),true,(157393/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(194031/1000000)⟩, ⟨areaIndex (2,4,9),true,(19317/125000)⟩, ⟨areaIndex (2,5,8),true,(152777/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(1029/6250)⟩, ⟨areaIndex (3,4,8),true,(146913/1000000)⟩, ⟨areaIndex (0,2,8),true,(269687/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 79,[280, 298, 15, 20, 67, 10, 73],⟨areaIndex (4,8,9),true,(45713/250000)⟩⟩, .regular ⟨.polynomial 25,[314, 76, 29, 286, 28, 274, 257],⟨areaIndex (0,7,9),true,(36627/250000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 0, 68, 275, 30, 57, 75],⟨areaIndex (4,7,9),true,(153229/1000000)⟩⟩, .regular ⟨.polynomial 27,[286, 288, 292, 276, 60, 58, 260],⟨areaIndex (5,7,9),true,(229009/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[265, 70, 214],⟨areaIndex (0,2,3),false,(865103/1000000)⟩⟩, .regular ⟨.polynomial 60,[6, 54, 21],⟨areaIndex (0,2,3),true,(282159/500000)⟩⟩,
   .regular ⟨.polynomial 61,[267, 7, 284],⟨areaIndex (0,4,7),false,(597441/1000000)⟩⟩, .regular ⟨.polynomial 62,[268, 305, 27],⟨areaIndex (0,2,8),false,(7011/15625)⟩⟩,
   .regular ⟨.polynomial 62,[269, 19, 306],⟨areaIndex (2,4,8),false,(51889/100000)⟩⟩, .regular ⟨.polynomial 63,[10, 7, 282],⟨areaIndex (0,2,9),true,(107661/250000)⟩⟩,
   .regular ⟨.polynomial 28,[310, 308, 20],⟨areaIndex (0,3,4),true,(332913/1000000)⟩⟩, .regular ⟨.polynomial 80,[4, 9, 55],⟨areaIndex (0,4,9),false,(377699/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(377699/500000)⟩, ⟨areaIndex (0,3,4),true,(332913/1000000)⟩, ⟨areaIndex (0,2,9),true,(107661/250000)⟩,
   ⟨areaIndex (2,4,8),false,(51889/100000)⟩, ⟨areaIndex (0,2,8),false,(7011/15625)⟩, ⟨areaIndex (0,4,7),false,(597441/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(282159/500000)⟩, ⟨areaIndex (0,2,3),false,(865103/1000000)⟩, ⟨areaIndex (5,7,9),true,(229009/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(153229/1000000)⟩, ⟨areaIndex (0,7,9),true,(36627/250000)⟩, ⟨areaIndex (4,8,9),true,(45713/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[310, 17, 11],⟨areaIndex (0,4,9),true,(86649/200000)⟩⟩, .regular ⟨.polynomial 31,[30, 16, 29],⟨areaIndex (1,2,3),true,(185681/500000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 16, 292],⟨areaIndex (1,2,4),true,(6342/15625)⟩⟩, .regular ⟨.polynomial 71,[31, 289, 62],⟨areaIndex (2,3,8),true,(12071/31250)⟩⟩,
   .regular ⟨.polynomial 34,[52, 289, 12],⟨areaIndex (2,5,9),true,(234411/500000)⟩⟩, .regular ⟨.polynomial 35,[24],⟨areaIndex (2,4,5),false,(105683/125000)⟩⟩,
   .regular ⟨.polynomial 36,[30],⟨areaIndex (2,5,9),false,(372201/500000)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (4,5,9),false,(265589/500000)⟩⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (1,2,5),true,(185681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[282, 299, 72, 22, 36, 301, 291],⟨areaIndex (3,7,9),true,(55649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[283, 42, 320, 33, 17, 232],⟨areaIndex (2,3,8),false,(150701/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[284, 43, 321, 34, 38, 303, 293],⟨areaIndex (3,8,9),true,(159871/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(159871/1000000)⟩, ⟨areaIndex (2,3,8),false,(150701/250000)⟩, ⟨areaIndex (3,7,9),true,(55649/500000)⟩,
   ⟨areaIndex (1,2,5),true,(185681/500000)⟩, ⟨areaIndex (4,5,9),false,(265589/500000)⟩, ⟨areaIndex (2,5,9),false,(372201/500000)⟩,
   ⟨areaIndex (2,4,5),false,(105683/125000)⟩, ⟨areaIndex (2,5,9),true,(234411/500000)⟩, ⟨areaIndex (2,3,8),true,(12071/31250)⟩,
   ⟨areaIndex (1,2,4),true,(6342/15625)⟩, ⟨areaIndex (1,2,3),true,(185681/500000)⟩, ⟨areaIndex (0,4,9),true,(86649/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[285, 44, 322, 35, 11, 31],⟨areaIndex (4,8,9),true,(18333/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[282, 41, 28, 42, 52, 53, 14],⟨areaIndex (0,4,7),true,(428429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[283, 42, 29, 43, 312, 46, 36],⟨areaIndex (4,7,8),true,(161351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[282, 300, 312, 44, 46, 21, 42],⟨areaIndex (0,3,7),true,(300921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[283, 301, 313, 45, 58, 39, 33],⟨areaIndex (0,7,8),true,(163183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[284, 302, 314, 46, 29, 13, 5],⟨areaIndex (3,7,8),true,(8289/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[285, 303, 315, 47, 317, 309, 42],⟨areaIndex (4,5,7),true,(179387/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[243, 299, 39, 15, 246, 301, 11],⟨areaIndex (4,8,9),false,(50369/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[9, 2, 306, 48, 247, 302, 0],⟨areaIndex (4,7,9),false,(73277/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[15, 2, 69, 311, 47, 316],⟨areaIndex (2,3,7),true,(102403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 47, 42, 54, 347, 61, 344],⟨areaIndex (0,1,8),true,(134009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[17, 48, 43, 55, 20, 14],⟨areaIndex (1,2,8),true,(22263/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(22263/100000)⟩, ⟨areaIndex (0,1,8),true,(134009/1000000)⟩, ⟨areaIndex (2,3,7),true,(102403/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(73277/250000)⟩, ⟨areaIndex (4,8,9),false,(50369/125000)⟩, ⟨areaIndex (4,5,7),true,(179387/500000)⟩,
   ⟨areaIndex (3,7,8),true,(8289/40000)⟩, ⟨areaIndex (0,7,8),true,(163183/1000000)⟩, ⟨areaIndex (0,3,7),true,(300921/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(161351/1000000)⟩, ⟨areaIndex (0,4,7),true,(428429/1000000)⟩, ⟨areaIndex (4,8,9),true,(18333/100000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[18, 49, 44, 56, 18],⟨areaIndex (4,5,8),false,(176407/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[28, 10, 311, 315, 350, 64, 2],⟨areaIndex (0,1,7),true,(5641/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[29, 11, 312, 316, 33, 27, 338],⟨areaIndex (0,3,7),false,(95733/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[30, 12, 313, 317, 24, 3],⟨areaIndex (1,2,7),true,(14081/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[31, 13, 314, 318, 319, 48],⟨areaIndex (2,5,7),true,(75883/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[32, 14, 315, 319, 251, 70],⟨areaIndex (3,4,7),false,(48223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[33, 15, 316, 320, 254, 313, 73],⟨areaIndex (3,5,7),false,(39293/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[34, 16, 317, 321, 25, 6],⟨areaIndex (4,5,7),false,(151409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 308, 14, 312, 30, 23, 4],⟨areaIndex (1,2,8),true,(118097/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[2, 309, 15, 313, 2],⟨areaIndex (3,5,8),false,(328463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 310, 19, 59, 73, 356, 8],⟨areaIndex (0,1,8),true,(136497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[3, 311, 20, 60, 258, 5],⟨areaIndex (3,4,8),false,(247327/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(247327/1000000)⟩, ⟨areaIndex (0,1,8),true,(136497/1000000)⟩, ⟨areaIndex (3,5,8),false,(328463/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(118097/500000)⟩, ⟨areaIndex (4,5,7),false,(151409/250000)⟩, ⟨areaIndex (3,5,7),false,(39293/62500)⟩,
   ⟨areaIndex (3,4,7),false,(48223/200000)⟩, ⟨areaIndex (2,5,7),true,(75883/500000)⟩, ⟨areaIndex (1,2,7),true,(14081/125000)⟩,
   ⟨areaIndex (0,3,7),false,(95733/200000)⟩, ⟨areaIndex (0,1,7),true,(5641/40000)⟩, ⟨areaIndex (4,5,8),false,(176407/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[19, 322],⟨areaIndex (0,2,4),true,(763033/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 347, 335],⟨areaIndex (0,1,4),true,(322497/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[51, 22, 16],⟨areaIndex (0,2,3),true,(29723/50000)⟩⟩, .regular ⟨.polynomial 65,[349, 56, 26],⟨areaIndex (0,4,9),true,(433723/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[12, 55, 18],⟨areaIndex (1,2,3),true,(76917/200000)⟩⟩, .regular ⟨.polynomial 73,[13, 55, 331],⟨areaIndex (1,2,4),true,(414987/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[14, 339, 327],⟨areaIndex (1,2,9),true,(37331/125000)⟩⟩, .regular ⟨.polynomial 46,[21, 329, 25],⟨areaIndex (2,3,8),true,(100657/250000)⟩⟩,
   .regular ⟨.polynomial 47,[334, 330, 29],⟨areaIndex (2,4,8),true,(347351/1000000)⟩⟩, .regular ⟨.polynomial 50,[370, 46, 7, 6, 318],⟨areaIndex (0,1,3),true,(31573/125000)⟩⟩,
   .regular ⟨.polynomial 3,[371, 6, 8, 48, 319],⟨areaIndex (0,1,9),true,(50823/250000)⟩⟩, .regular ⟨.polynomial 8,[10, 339, 49, 73, 54],⟨areaIndex (2,4,9),true,(19593/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(19593/125000)⟩, ⟨areaIndex (0,1,9),true,(50823/250000)⟩, ⟨areaIndex (0,1,3),true,(31573/125000)⟩,
   ⟨areaIndex (2,4,8),true,(347351/1000000)⟩, ⟨areaIndex (2,3,8),true,(100657/250000)⟩, ⟨areaIndex (1,2,9),true,(37331/125000)⟩,
   ⟨areaIndex (1,2,4),true,(414987/1000000)⟩, ⟨areaIndex (1,2,3),true,(76917/200000)⟩, ⟨areaIndex (0,4,9),true,(433723/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(29723/50000)⟩, ⟨areaIndex (0,1,4),true,(322497/1000000)⟩, ⟨areaIndex (0,2,4),true,(763033/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 75,[6, 334, 15, 338, 51],⟨areaIndex (1,2,7),true,(11671/100000)⟩⟩, .regular ⟨.polynomial 66,[75, 20, 344, 339, 43],⟨areaIndex (2,3,7),true,(51641/500000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 332, 51, 342, 272],⟨areaIndex (0,3,9),true,(35231/125000)⟩⟩, .regular ⟨.polynomial 12,[10, 333, 69, 343, 273],⟨areaIndex (1,3,9),true,(175853/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[15, 334, 53, 4, 52],⟨areaIndex (2,3,4),true,(81509/500000)⟩⟩, .regular ⟨.polynomial 52,[364, 8, 363, 344, 326],⟨areaIndex (4,5,8),true,(21971/200000)⟩⟩,
   .regular ⟨.polynomial 53,[345, 336, 6, 337, 276],⟨areaIndex (4,5,9),true,(258559/1000000)⟩⟩, .regular ⟨.polynomial 14,[367, 10, 365, 11, 19],⟨areaIndex (0,2,8),true,(282007/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[368, 11, 366, 12, 60],⟨areaIndex (3,4,8),true,(155443/1000000)⟩⟩, .regular ⟨.polynomial 81,[347, 369, 343, 58, 12, 41, 64],⟨areaIndex (4,7,8),true,(16661/100000)⟩⟩,
   .regular ⟨.polynomial 18,[29, 368, 334, 21, 344, 369, 63],⟨areaIndex (2,5,8),true,(156877/1000000)⟩⟩, .regular ⟨.polynomial 54,[6, 69, 341, 72, 351, 45, 32],⟨areaIndex (2,4,9),true,(170271/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(170271/1000000)⟩, ⟨areaIndex (2,5,8),true,(156877/1000000)⟩, ⟨areaIndex (4,7,8),true,(16661/100000)⟩,
   ⟨areaIndex (3,4,8),true,(155443/1000000)⟩, ⟨areaIndex (0,2,8),true,(282007/1000000)⟩, ⟨areaIndex (4,5,9),true,(258559/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(21971/200000)⟩, ⟨areaIndex (2,3,4),true,(81509/500000)⟩, ⟨areaIndex (1,3,9),true,(175853/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(35231/125000)⟩, ⟨areaIndex (2,3,7),true,(51641/500000)⟩, ⟨areaIndex (1,2,7),true,(11671/100000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 55,[342, 4, 0, 372, 352, 370, 282],⟨areaIndex (0,8,9),true,(165721/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 14, 62, 18, 24, 9, 68],⟨areaIndex (1,4,9),true,(308339/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[52, 53, 359, 357, 10, 33, 55],⟨areaIndex (1,3,7),true,(89039/500000)⟩⟩, .regular ⟨.polynomial 68,[72, 54, 360, 354, 1, 34, 56],⟨areaIndex (1,4,7),true,(226007/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[65, 350, 374, 14, 376, 354, 28],⟨areaIndex (0,2,7),true,(49747/250000)⟩⟩, .regular ⟨.polynomial 23,[390, 8, 23, 377, 27, 21, 338],⟨areaIndex (1,3,8),true,(25933/125000)⟩⟩,
   .regular ⟨.polynomial 79,[358, 376, 15, 21, 68, 9, 73],⟨areaIndex (4,8,9),true,(100271/500000)⟩⟩, .regular ⟨.polynomial 25,[392, 76, 30, 364, 29, 352, 335],⟨areaIndex (0,7,9),true,(74241/500000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 0, 69, 353, 31, 58, 75],⟨areaIndex (4,7,9),true,(80967/500000)⟩⟩, .regular ⟨.polynomial 27,[364, 366, 370, 354, 60, 59, 338],⟨areaIndex (5,7,9),true,(233771/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[343, 71, 292],⟨areaIndex (0,2,3),false,(106833/125000)⟩⟩, .regular ⟨.polynomial 60,[6, 55, 21],⟨areaIndex (0,2,3),true,(603191/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(603191/1000000)⟩, ⟨areaIndex (0,2,3),false,(106833/125000)⟩, ⟨areaIndex (5,7,9),true,(233771/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(80967/500000)⟩, ⟨areaIndex (0,7,9),true,(74241/500000)⟩, ⟨areaIndex (4,8,9),true,(100271/500000)⟩,
   ⟨areaIndex (1,3,8),true,(25933/125000)⟩, ⟨areaIndex (0,2,7),true,(49747/250000)⟩, ⟨areaIndex (1,4,7),true,(226007/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(89039/500000)⟩, ⟨areaIndex (1,4,9),true,(308339/1000000)⟩, ⟨areaIndex (0,8,9),true,(165721/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 61,[345, 7, 362],⟨areaIndex (0,4,7),false,(589589/1000000)⟩⟩, .regular ⟨.polynomial 62,[346, 17, 383],⟨areaIndex (2,4,8),false,(50657/100000)⟩⟩,
   .regular ⟨.polynomial 63,[9, 6, 359],⟨areaIndex (0,2,9),true,(44047/100000)⟩⟩, .regular ⟨.polynomial 82,[59, 2, 45],⟨areaIndex (0,3,4),false,(529783/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[388, 386, 19],⟨areaIndex (0,3,4),true,(341443/1000000)⟩⟩, .regular ⟨.polynomial 80,[4, 9, 56],⟨areaIndex (0,4,9),false,(146843/200000)⟩⟩,
   .regular ⟨.polynomial 30,[388, 17, 11],⟨areaIndex (0,4,9),true,(459263/1000000)⟩⟩, .regular ⟨.polynomial 31,[30, 16, 29],⟨areaIndex (1,2,3),true,(39807/100000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 16, 370],⟨areaIndex (1,2,4),true,(435717/1000000)⟩⟩, .regular ⟨.polynomial 71,[31, 367, 63],⟨areaIndex (2,3,8),true,(403507/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[372, 368, 24],⟨areaIndex (2,4,8),true,(35261/100000)⟩⟩, .regular ⟨.polynomial 34,[54, 368, 13],⟨areaIndex (2,5,9),true,(478537/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(478537/1000000)⟩, ⟨areaIndex (2,4,8),true,(35261/100000)⟩, ⟨areaIndex (2,3,8),true,(403507/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(435717/1000000)⟩, ⟨areaIndex (1,2,3),true,(39807/100000)⟩, ⟨areaIndex (0,4,9),true,(459263/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(146843/200000)⟩, ⟨areaIndex (0,3,4),true,(341443/1000000)⟩, ⟨areaIndex (0,3,4),false,(529783/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(44047/100000)⟩, ⟨areaIndex (2,4,8),false,(50657/100000)⟩, ⟨areaIndex (0,4,7),false,(589589/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 83,[30, 26, 360],⟨areaIndex (4,5,7),true,(73893/200000)⟩⟩, .regular ⟨.polynomial 35,[25],⟨areaIndex (2,4,5),false,(829729/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[31],⟨areaIndex (2,5,9),false,(741441/1000000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (4,5,9),false,(521463/1000000)⟩⟩,
   .support 84 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [11, 15] ⟨areaIndex (3,4,7),true,(72329/500000)⟩, .regular ⟨.polynomial 37,[9],⟨areaIndex (1,2,5),true,(39807/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[363, 380, 76, 25, 39, 382, 372],⟨areaIndex (3,7,9),true,(56461/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[364, 8, 401, 35, 364],⟨areaIndex (0,2,8),false,(435967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[365, 9, 402, 36, 21, 314],⟨areaIndex (2,3,8),false,(9203/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[366, 10, 403, 37, 42, 385, 375],⟨areaIndex (3,8,9),true,(84267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[367, 11, 404, 38, 405, 385],⟨areaIndex (4,5,8),true,(110409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[368, 12, 405, 39, 16, 35],⟨areaIndex (4,8,9),true,(25207/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(25207/125000)⟩, ⟨areaIndex (4,5,8),true,(110409/1000000)⟩, ⟨areaIndex (3,8,9),true,(84267/500000)⟩,
   ⟨areaIndex (2,3,8),false,(9203/15625)⟩, ⟨areaIndex (0,2,8),false,(435967/1000000)⟩, ⟨areaIndex (3,7,9),true,(56461/500000)⟩,
   ⟨areaIndex (1,2,5),true,(39807/100000)⟩, ⟨areaIndex (3,4,7),true,(72329/500000)⟩, ⟨areaIndex (4,5,9),false,(521463/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(741441/1000000)⟩, ⟨areaIndex (2,4,5),false,(829729/1000000)⟩, ⟨areaIndex (4,5,7),true,(73893/200000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[20, 39, 406, 408, 28, 5, 27],⟨areaIndex (7,8,9),true,(131959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[366, 47, 34, 48, 59, 60, 20],⟨areaIndex (0,4,7),true,(438723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[367, 48, 35, 49, 396, 15, 41],⟨areaIndex (4,7,8),true,(42529/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[366, 384, 396, 50, 53, 27, 48],⟨areaIndex (0,3,7),true,(322553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[367, 385, 397, 51, 65, 44, 39],⟨areaIndex (0,7,8),true,(169407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[368, 386, 398, 52, 35, 19, 7],⟨areaIndex (3,7,8),true,(218013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[326, 382, 43, 20, 329, 384, 14],⟨areaIndex (4,8,9),false,(98273/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[10, 1, 389, 53, 330, 385, 0],⟨areaIndex (4,7,9),false,(284103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[18, 19, 75, 394, 51, 399],⟨areaIndex (2,3,7),true,(26901/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[19, 10, 46, 22, 24, 15],⟨areaIndex (1,2,8),true,(62887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[20, 11, 47, 23, 20],⟨areaIndex (4,5,8),false,(160121/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[33, 8, 393, 397, 432, 69, 72],⟨areaIndex (0,1,7),true,(71559/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(71559/500000)⟩, ⟨areaIndex (4,5,8),false,(160121/500000)⟩, ⟨areaIndex (1,2,8),true,(62887/250000)⟩,
   ⟨areaIndex (2,3,7),true,(26901/250000)⟩, ⟨areaIndex (4,7,9),false,(284103/1000000)⟩, ⟨areaIndex (4,8,9),false,(98273/250000)⟩,
   ⟨areaIndex (3,7,8),true,(218013/1000000)⟩, ⟨areaIndex (0,7,8),true,(169407/1000000)⟩, ⟨areaIndex (0,3,7),true,(322553/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(42529/250000)⟩, ⟨areaIndex (0,4,7),true,(438723/1000000)⟩, ⟨areaIndex (7,8,9),true,(131959/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[34, 9, 394, 398, 37, 31, 420],⟨areaIndex (0,3,7),false,(92219/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[35, 10, 395, 399, 28, 3],⟨areaIndex (1,2,7),true,(126173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,4, false⟩,[36, 11, 396, 400, 378, 408],⟨areaIndex (1,4,7),false,(118481/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[37, 12, 397, 401, 402, 52],⟨areaIndex (2,5,7),true,(15621/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[38, 13, 398, 402, 334, 76],⟨areaIndex (3,4,7),false,(239051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[39, 14, 399, 403, 337, 396, 79],⟨areaIndex (3,5,7),false,(617201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[40, 15, 400, 404, 28, 7],⟨areaIndex (4,5,7),false,(291933/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 391, 13, 395, 35, 25, 5],⟨areaIndex (1,2,8),true,(16449/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 392, 17, 21, 78, 438, 8],⟨areaIndex (0,1,8),true,(17379/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 393, 18, 22, 340, 4],⟨areaIndex (3,4,8),false,(1223/5000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 404],⟨areaIndex (0,2,4),true,(769257/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 429, 417],⟨areaIndex (0,1,4),true,(40629/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(40629/125000)⟩, ⟨areaIndex (0,2,4),true,(769257/1000000)⟩, ⟨areaIndex (3,4,8),false,(1223/5000)⟩,
   ⟨areaIndex (0,1,8),true,(17379/125000)⟩, ⟨areaIndex (1,2,8),true,(16449/62500)⟩, ⟨areaIndex (4,5,7),false,(291933/500000)⟩,
   ⟨areaIndex (3,5,7),false,(617201/1000000)⟩, ⟨areaIndex (3,4,7),false,(239051/1000000)⟩, ⟨areaIndex (2,5,7),true,(15621/100000)⟩,
   ⟨areaIndex (1,4,7),false,(118481/250000)⟩, ⟨areaIndex (1,2,7),true,(126173/1000000)⟩, ⟨areaIndex (0,3,7),false,(92219/200000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 43,[55, 20, 15],⟨areaIndex (0,2,3),true,(125829/200000)⟩⟩, .regular ⟨.polynomial 65,[431, 60, 25],⟨areaIndex (0,4,9),true,(460377/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[12, 59, 17],⟨areaIndex (1,2,3),true,(82371/200000)⟩⟩, .regular ⟨.polynomial 73,[13, 59, 413],⟨areaIndex (1,2,4),true,(22259/50000)⟩⟩,
   .regular ⟨.polynomial 74,[14, 421, 409],⟨areaIndex (1,2,9),true,(312173/1000000)⟩⟩, .regular ⟨.polynomial 46,[20, 411, 23],⟨areaIndex (2,3,8),true,(418617/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[416, 412, 27],⟨areaIndex (2,4,8),true,(89029/250000)⟩⟩, .regular ⟨.polynomial 49,[413, 412, 30],⟨areaIndex (2,8,9),true,(317959/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[453, 51, 8, 7, 401],⟨areaIndex (0,1,3),true,(267981/1000000)⟩⟩, .regular ⟨.polynomial 3,[454, 7, 9, 54, 402],⟨areaIndex (0,1,9),true,(42193/200000)⟩⟩,
   .regular ⟨.polynomial 75,[6, 416, 14, 420, 56],⟨areaIndex (1,2,7),true,(65023/500000)⟩⟩, .regular ⟨.polynomial 66,[78, 19, 426, 421, 45],⟨areaIndex (2,3,7),true,(108477/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(108477/1000000)⟩, ⟨areaIndex (1,2,7),true,(65023/500000)⟩, ⟨areaIndex (0,1,9),true,(42193/200000)⟩,
   ⟨areaIndex (0,1,3),true,(267981/1000000)⟩, ⟨areaIndex (2,8,9),true,(317959/1000000)⟩, ⟨areaIndex (2,4,8),true,(89029/250000)⟩,
   ⟨areaIndex (2,3,8),true,(418617/1000000)⟩, ⟨areaIndex (1,2,9),true,(312173/1000000)⟩, ⟨areaIndex (1,2,4),true,(22259/50000)⟩,
   ⟨areaIndex (1,2,3),true,(82371/200000)⟩, ⟨areaIndex (0,4,9),true,(460377/1000000)⟩, ⟨areaIndex (0,2,3),true,(125829/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 85,[3, 43, 55, 69, 23],⟨areaIndex (1,3,4),true,(10797/50000)⟩⟩, .regular ⟨.polynomial 11,[12, 415, 56, 425, 355],⟨areaIndex (0,3,9),true,(147491/500000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 416, 1, 426, 356],⟨areaIndex (1,3,9),true,(477/2500)⟩⟩, .regular ⟨.polynomial 76,[16, 417, 58, 75, 57],⟨areaIndex (2,3,4),true,(88311/500000)⟩⟩,
   .regular ⟨.polynomial 52,[447, 9, 446, 427, 409],⟨areaIndex (4,5,8),true,(110779/1000000)⟩⟩, .regular ⟨.polynomial 53,[428, 419, 77, 420, 359],⟨areaIndex (4,5,9),true,(26267/100000)⟩⟩,
   .regular ⟨.polynomial 14,[450, 11, 448, 12, 20],⟨areaIndex (0,2,8),true,(294563/1000000)⟩⟩, .regular ⟨.polynomial 14,[451, 12, 449, 13, 47],⟨areaIndex (3,4,8),true,(33053/200000)⟩⟩,
   .regular ⟨.polynomial 81,[430, 452, 426, 63, 13, 40, 69],⟨areaIndex (4,7,8),true,(181673/1000000)⟩⟩, .regular ⟨.polynomial 18,[29, 451, 417, 22, 427, 452, 68],⟨areaIndex (2,5,8),true,(160649/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 74, 424, 77, 434, 44, 33],⟨areaIndex (2,4,9),true,(92749/500000)⟩⟩, .regular ⟨.polynomial 55,[425, 4, 0, 455, 435, 453, 365],⟨areaIndex (0,8,9),true,(34833/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(34833/200000)⟩, ⟨areaIndex (2,4,9),true,(92749/500000)⟩, ⟨areaIndex (2,5,8),true,(160649/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(181673/1000000)⟩, ⟨areaIndex (3,4,8),true,(33053/200000)⟩, ⟨areaIndex (0,2,8),true,(294563/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(26267/100000)⟩, ⟨areaIndex (4,5,8),true,(110779/1000000)⟩, ⟨areaIndex (2,3,4),true,(88311/500000)⟩,
   ⟨areaIndex (1,3,9),true,(477/2500)⟩, ⟨areaIndex (0,3,9),true,(147491/500000)⟩, ⟨areaIndex (1,3,4),true,(10797/50000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 21,[8, 14, 67, 19, 25, 9, 73],⟨areaIndex (1,4,9),true,(68009/200000)⟩⟩, .regular ⟨.polynomial 86,[37, 2, 442, 26, 15, 435, 413],⟨areaIndex (0,7,9),true,(151709/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[55, 56, 443, 441, 11, 34, 59],⟨areaIndex (1,3,7),true,(93937/500000)⟩⟩, .regular ⟨.polynomial 68,[78, 57, 444, 438, 2, 35, 60],⟨areaIndex (1,4,7),true,(245631/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[71, 434, 458, 16, 460, 438, 30],⟨areaIndex (0,2,7),true,(8257/40000)⟩⟩, .regular ⟨.polynomial 23,[474, 9, 25, 461, 29, 23, 422],⟨areaIndex (1,3,8),true,(218739/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[442, 460, 16, 23, 75, 10, 79],⟨areaIndex (4,8,9),true,(218203/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 5, 74, 436, 32, 60, 80],⟨areaIndex (4,7,9),true,(170143/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[447, 449, 453, 437, 62, 61, 421],⟨areaIndex (5,7,9),true,(119493/500000)⟩⟩, .regular ⟨.polynomial 69,[426, 76, 375],⟨areaIndex (0,2,3),false,(423067/500000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 54, 22],⟨areaIndex (0,2,3),true,(127491/200000)⟩⟩, .regular ⟨.polynomial 61,[428, 6, 445],⟨areaIndex (0,4,7),false,(72769/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(72769/125000)⟩, ⟨areaIndex (0,2,3),true,(127491/200000)⟩, ⟨areaIndex (0,2,3),false,(423067/500000)⟩,
   ⟨areaIndex (5,7,9),true,(119493/500000)⟩, ⟨areaIndex (4,7,9),true,(170143/1000000)⟩, ⟨areaIndex (4,8,9),true,(218203/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(218739/1000000)⟩, ⟨areaIndex (0,2,7),true,(8257/40000)⟩, ⟨areaIndex (1,4,7),true,(245631/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93937/500000)⟩, ⟨areaIndex (0,7,9),true,(151709/1000000)⟩, ⟨areaIndex (1,4,9),true,(68009/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 62,[429, 17, 466],⟨areaIndex (2,4,8),false,(247007/500000)⟩⟩, .regular ⟨.polynomial 82,[57, 1, 44],⟨areaIndex (0,3,4),false,(9973/20000)⟩⟩,
   .regular ⟨.polynomial 28,[470, 468, 18],⟨areaIndex (0,3,4),true,(70253/200000)⟩⟩, .regular ⟨.polynomial 29,[469, 58, 18],⟨areaIndex (0,4,7),true,(5551/12500)⟩⟩,
   .regular ⟨.polynomial 80,[4, 14, 56],⟨areaIndex (0,4,9),false,(357273/500000)⟩⟩, .regular ⟨.polynomial 30,[471, 17, 10],⟨areaIndex (0,4,9),true,(60671/125000)⟩⟩,
   .regular ⟨.polynomial 31,[31, 15, 30],⟨areaIndex (1,2,3),true,(426397/1000000)⟩⟩, .regular ⟨.polynomial 32,[32, 15, 453],⟨areaIndex (1,2,4),true,(468677/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[32, 450, 62],⟨areaIndex (2,3,8),true,(41949/100000)⟩⟩, .regular ⟨.polynomial 33,[455, 451, 24],⟨areaIndex (2,4,8),true,(367673/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[54, 451, 13],⟨areaIndex (2,5,9),true,(122049/250000)⟩⟩, .regular ⟨.polynomial 83,[30, 26, 443],⟨areaIndex (4,5,7),true,(96363/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(96363/250000)⟩, ⟨areaIndex (2,5,9),true,(122049/250000)⟩, ⟨areaIndex (2,4,8),true,(367673/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(41949/100000)⟩, ⟨areaIndex (1,2,4),true,(468677/1000000)⟩, ⟨areaIndex (1,2,3),true,(426397/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(60671/125000)⟩, ⟨areaIndex (0,4,9),false,(357273/500000)⟩, ⟨areaIndex (0,4,7),true,(5551/12500)⟩,
   ⟨areaIndex (0,3,4),true,(70253/200000)⟩, ⟨areaIndex (0,3,4),false,(9973/20000)⟩, ⟨areaIndex (2,4,8),false,(247007/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 87,[9],⟨areaIndex (0,1,3),false,(129747/200000)⟩⟩, .regular ⟨.polynomial 35,[26],⟨areaIndex (2,4,5),false,(407251/500000)⟩⟩,
   .regular ⟨.polynomial 36,[32],⟨areaIndex (2,5,9),false,(73733/100000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (4,5,9),false,(127951/250000)⟩⟩,
   .support 84 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [13, 16] ⟨areaIndex (3,4,7),true,(37843/250000)⟩, .support 88 ⟨areaIndex (1,3,4), areaIndex (1,4,7), areaIndex (3,4,7), (1023/1000)⟩ [60, 62] ⟨areaIndex (1,3,4),false,(55673/125000)⟩,
   .regular ⟨.polynomial 37,[11],⟨areaIndex (1,2,5),true,(426397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[448, 465, 15, 26, 20, 39],⟨areaIndex (2,3,7),true,(108603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[449, 466, 16, 27, 42, 468, 458],⟨areaIndex (3,7,9),true,(114307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[450, 11, 487, 38, 450],⟨areaIndex (0,2,8),false,(52613/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[451, 12, 488, 39, 24, 400],⟨areaIndex (2,3,8),false,(576397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[452, 13, 489, 40, 45, 471, 461],⟨areaIndex (3,8,9),true,(177239/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(177239/1000000)⟩, ⟨areaIndex (2,3,8),false,(576397/1000000)⟩, ⟨areaIndex (0,2,8),false,(52613/125000)⟩,
   ⟨areaIndex (3,7,9),true,(114307/1000000)⟩, ⟨areaIndex (2,3,7),true,(108603/1000000)⟩, ⟨areaIndex (1,2,5),true,(426397/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(55673/125000)⟩, ⟨areaIndex (3,4,7),true,(37843/250000)⟩, ⟨areaIndex (4,5,9),false,(127951/250000)⟩,
   ⟨areaIndex (2,5,9),false,(73733/100000)⟩, ⟨areaIndex (2,4,5),false,(407251/500000)⟩, ⟨areaIndex (0,1,3),false,(129747/200000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[453, 14, 490, 41, 491, 471],⟨areaIndex (4,5,8),true,(55999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[454, 15, 491, 42, 19, 38],⟨areaIndex (4,8,9),true,(221997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[24, 42, 492, 494, 36, 5, 30],⟨areaIndex (7,8,9),true,(34279/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, true⟩,[27, 42, 82, 493, 14, 9, 36],⟨areaIndex (1,3,8),false,(45591/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[451, 469, 481, 53, 55, 29, 50],⟨areaIndex (0,3,7),true,(68309/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[452, 470, 482, 54, 68, 46, 41],⟨areaIndex (0,7,8),true,(88001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[453, 471, 483, 55, 36, 21, 6],⟨areaIndex (3,7,8),true,(228497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[411, 467, 45, 22, 414, 469, 15],⟨areaIndex (4,8,9),false,(383579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[9, 1, 474, 12, 415, 470, 0],⟨areaIndex (4,7,9),false,(275931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[19, 21, 77, 479, 53, 484],⟨areaIndex (2,3,7),true,(56557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[20, 9, 48, 24, 26, 15],⟨areaIndex (1,2,8),true,(284919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[21, 10, 49, 25, 415, 474],⟨areaIndex (3,5,8),false,(300337/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(300337/1000000)⟩, ⟨areaIndex (1,2,8),true,(284919/1000000)⟩, ⟨areaIndex (2,3,7),true,(56557/500000)⟩,
   ⟨areaIndex (4,7,9),false,(275931/1000000)⟩, ⟨areaIndex (4,8,9),false,(383579/1000000)⟩, ⟨areaIndex (3,7,8),true,(228497/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(88001/500000)⟩, ⟨areaIndex (0,3,7),true,(68309/200000)⟩, ⟨areaIndex (1,3,8),false,(45591/100000)⟩,
   ⟨areaIndex (7,8,9),true,(34279/250000)⟩, ⟨areaIndex (4,8,9),true,(221997/1000000)⟩, ⟨areaIndex (4,5,8),true,(55999/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[22, 11, 50, 26, 22],⟨areaIndex (4,5,8),false,(14309/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[36, 52, 479, 483, 518, 73, 76],⟨areaIndex (0,1,7),true,(72673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[37, 53, 480, 484, 40, 35, 506],⟨areaIndex (0,3,7),false,(110981/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[38, 54, 481, 485, 31, 4],⟨areaIndex (1,2,7),true,(141867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[39, 55, 482, 486, 487, 54],⟨areaIndex (2,5,7),true,(16089/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, false⟩,[40, 56, 483, 487, 54, 69],⟨areaIndex (2,7,9),true,(94777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[41, 57, 484, 488, 420, 80],⟨areaIndex (3,4,7),false,(59209/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[42, 58, 485, 489, 423, 482, 7],⟨areaIndex (3,5,7),false,(30227/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[43, 59, 486, 490, 30, 7],⟨areaIndex (4,5,7),false,(561711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 477, 14, 481, 38, 26, 5],⟨areaIndex (1,2,8),true,(293181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 478, 61, 21, 82, 524, 8],⟨areaIndex (0,1,8),true,(141853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 479, 62, 22, 426, 4],⟨areaIndex (3,4,8),false,(241547/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(241547/1000000)⟩, ⟨areaIndex (0,1,8),true,(141853/1000000)⟩, ⟨areaIndex (1,2,8),true,(293181/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(561711/1000000)⟩, ⟨areaIndex (3,5,7),false,(30227/50000)⟩, ⟨areaIndex (3,4,7),false,(59209/250000)⟩,
   ⟨areaIndex (2,7,9),true,(94777/1000000)⟩, ⟨areaIndex (2,5,7),true,(16089/100000)⟩, ⟨areaIndex (1,2,7),true,(141867/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(110981/250000)⟩, ⟨areaIndex (0,1,7),true,(72673/500000)⟩, ⟨areaIndex (4,5,8),false,(14309/50000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 41,[18, 490],⟨areaIndex (0,2,4),true,(193963/250000)⟩⟩, .regular ⟨.polynomial 42,[2, 515, 503],⟨areaIndex (0,1,4),true,(327853/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[57, 21, 16],⟨areaIndex (0,2,3),true,(165271/250000)⟩⟩, .regular ⟨.polynomial 44,[58, 61, 9],⟨areaIndex (0,2,9),true,(452911/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[518, 22, 67],⟨areaIndex (0,4,7),true,(18027/40000)⟩⟩, .regular ⟨.polynomial 65,[519, 65, 27],⟨areaIndex (0,4,9),true,(244581/500000)⟩⟩,
   .regular ⟨.polynomial 72,[14, 63, 20],⟨areaIndex (1,2,3),true,(88571/200000)⟩⟩, .regular ⟨.polynomial 73,[15, 63, 501],⟨areaIndex (1,2,4),true,(240249/500000)⟩⟩,
   .regular ⟨.polynomial 74,[16, 509, 14],⟨areaIndex (1,2,9),true,(82411/250000)⟩⟩, .regular ⟨.polynomial 46,[23, 499, 26],⟨areaIndex (2,3,8),true,(434611/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[44, 504, 17],⟨areaIndex (4,5,7),false,(140153/250000)⟩⟩, .regular ⟨.polynomial 49,[501, 17, 32],⟨areaIndex (2,8,9),true,(324893/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(324893/1000000)⟩, ⟨areaIndex (4,5,7),false,(140153/250000)⟩, ⟨areaIndex (2,3,8),true,(434611/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(82411/250000)⟩, ⟨areaIndex (1,2,4),true,(240249/500000)⟩, ⟨areaIndex (1,2,3),true,(88571/200000)⟩,
   ⟨areaIndex (0,4,9),true,(244581/500000)⟩, ⟨areaIndex (0,4,7),true,(18027/40000)⟩, ⟨areaIndex (0,2,9),true,(452911/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(165271/250000)⟩, ⟨areaIndex (0,1,4),true,(327853/1000000)⟩, ⟨areaIndex (0,2,4),true,(193963/250000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 91,[496, 29, 492],⟨areaIndex (3,5,7),true,(414497/1000000)⟩⟩, .regular ⟨.polynomial 92,[2, 76, 493],⟨areaIndex (4,5,8),false,(285939/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[543, 59, 12, 11, 491],⟨areaIndex (0,1,3),true,(70727/250000)⟩⟩, .regular ⟨.polynomial 3,[544, 9, 13, 11, 492],⟨areaIndex (0,1,9),true,(220037/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[8, 506, 18, 510, 63],⟨areaIndex (1,2,7),true,(145647/1000000)⟩⟩, .regular ⟨.polynomial 93,[85, 507, 7, 511, 64],⟨areaIndex (2,3,7),true,(57533/500000)⟩⟩,
   .regular ⟨.polynomial 94,[512, 6, 79, 508, 65],⟨areaIndex (2,7,9),true,(96083/1000000)⟩⟩, .regular ⟨.polynomial 85,[4, 50, 64, 76, 28],⟨areaIndex (1,3,4),true,(245127/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 506, 65, 516, 446],⟨areaIndex (0,3,9),true,(153837/500000)⟩⟩, .regular ⟨.polynomial 12,[14, 507, 1, 517, 447],⟨areaIndex (1,3,9),true,(52273/250000)⟩⟩,
   .regular ⟨.polynomial 76,[21, 508, 67, 83, 65],⟨areaIndex (2,3,4),true,(24021/125000)⟩⟩, .regular ⟨.polynomial 53,[518, 509, 84, 510, 449],⟨areaIndex (4,5,9),true,(133649/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(133649/500000)⟩, ⟨areaIndex (2,3,4),true,(24021/125000)⟩, ⟨areaIndex (1,3,9),true,(52273/250000)⟩,
   ⟨areaIndex (0,3,9),true,(153837/500000)⟩, ⟨areaIndex (1,3,4),true,(245127/1000000)⟩, ⟨areaIndex (2,7,9),true,(96083/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(57533/500000)⟩, ⟨areaIndex (1,2,7),true,(145647/1000000)⟩, ⟨areaIndex (0,1,9),true,(220037/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(70727/250000)⟩, ⟨areaIndex (4,5,8),false,(285939/1000000)⟩, ⟨areaIndex (3,5,7),true,(414497/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 14,[540, 62, 538, 14, 24],⟨areaIndex (0,2,8),true,(308893/1000000)⟩⟩, .regular ⟨.polynomial 14,[541, 63, 539, 15, 51],⟨areaIndex (3,4,8),true,(177267/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 26, 542, 64, 16],⟨areaIndex (0,4,8),false,(155253/1000000)⟩⟩, .regular ⟨.polynomial 95,[541, 89, 539, 65, 53],⟨areaIndex (4,5,8),true,(58367/500000)⟩⟩,
   .regular ⟨.polynomial 95,[54, 14, 542, 90, 66],⟨areaIndex (0,5,8),false,(143351/500000)⟩⟩, .regular ⟨.polynomial 81,[523, 545, 519, 74, 67, 48, 79],⟨areaIndex (4,7,8),true,(98621/500000)⟩⟩,
   .regular ⟨.polynomial 18,[37, 544, 510, 29, 520, 545, 78],⟨areaIndex (2,5,8),true,(164503/1000000)⟩⟩, .regular ⟨.polynomial 54,[8, 89, 517, 86, 527, 26, 40],⟨areaIndex (2,4,9),true,(203331/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[527, 548, 531, 546, 458, 3, 58],⟨areaIndex (3,4,5),true,(12281/125000)⟩⟩, .regular ⟨.polynomial 55,[519, 8, 1, 549, 529, 547, 459],⟨areaIndex (0,8,9),true,(9197/50000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 18, 79, 25, 33, 12, 84],⟨areaIndex (1,4,9),true,(189273/500000)⟩⟩, .regular ⟨.polynomial 86,[45, 3, 536, 34, 19, 529, 507],⟨areaIndex (0,7,9),true,(7873/50000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(7873/50000)⟩, ⟨areaIndex (1,4,9),true,(189273/500000)⟩, ⟨areaIndex (0,8,9),true,(9197/50000)⟩,
   ⟨areaIndex (3,4,5),true,(12281/125000)⟩, ⟨areaIndex (2,4,9),true,(203331/1000000)⟩, ⟨areaIndex (2,5,8),true,(164503/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(98621/500000)⟩, ⟨areaIndex (0,5,8),false,(143351/500000)⟩, ⟨areaIndex (4,5,8),true,(58367/500000)⟩,
   ⟨areaIndex (0,4,8),false,(155253/1000000)⟩, ⟨areaIndex (3,4,8),true,(177267/1000000)⟩, ⟨areaIndex (0,2,8),true,(308893/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 57,[63, 65, 537, 535, 14, 43, 69],⟨areaIndex (1,3,7),true,(199263/1000000)⟩⟩, .regular ⟨.polynomial 68,[89, 66, 538, 532, 2, 44, 70],⟨areaIndex (1,4,7),true,(268529/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[83, 528, 552, 20, 554, 532, 38],⟨areaIndex (0,2,7),true,(26919/125000)⟩⟩, .regular ⟨.polynomial 97,[84, 20, 525, 0, 18, 533, 82],⟨areaIndex (2,3,7),true,(57653/500000)⟩⟩,
   .regular ⟨.polynomial 23,[569, 14, 32, 556, 38, 30, 517],⟨areaIndex (1,3,8),true,(115509/500000)⟩⟩, .regular ⟨.polynomial 98,[570, 525, 70, 557, 567, 31, 61],⟨areaIndex (0,2,5),true,(38921/200000)⟩⟩,
   .regular ⟨.polynomial 79,[538, 556, 21, 80, 38, 16, 92],⟨areaIndex (4,8,9),true,(119401/500000)⟩⟩, .regular ⟨.polynomial 26,[20, 7, 88, 24, 42, 70, 93],⟨areaIndex (4,7,9),true,(180461/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[543, 545, 549, 25, 73, 71, 517],⟨areaIndex (5,7,9),true,(123569/500000)⟩⟩, .regular ⟨.polynomial 99,[35, 546, 4, 26, 47, 72, 518],⟨areaIndex (7,8,9),true,(138513/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[523, 91, 472],⟨areaIndex (0,2,3),false,(104539/125000)⟩⟩, .regular ⟨.polynomial 60,[8, 66, 7],⟨areaIndex (0,2,3),true,(672203/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(672203/1000000)⟩, ⟨areaIndex (0,2,3),false,(104539/125000)⟩, ⟨areaIndex (7,8,9),true,(138513/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(123569/500000)⟩, ⟨areaIndex (4,7,9),true,(180461/1000000)⟩, ⟨areaIndex (4,8,9),true,(119401/500000)⟩,
   ⟨areaIndex (0,2,5),true,(38921/200000)⟩, ⟨areaIndex (1,3,8),true,(115509/500000)⟩, ⟨areaIndex (2,3,7),true,(57653/500000)⟩,
   ⟨areaIndex (0,2,7),true,(26919/125000)⟩, ⟨areaIndex (1,4,7),true,(268529/1000000)⟩, ⟨areaIndex (1,3,7),true,(199263/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 61,[525, 9, 542],⟨areaIndex (0,4,7),false,(22929/40000)⟩⟩, .regular ⟨.polynomial 62,[526, 24, 563],⟨areaIndex (2,4,8),false,(119921/250000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 14, 31],⟨areaIndex (0,2,9),true,(93779/200000)⟩⟩, .regular ⟨.polynomial 82,[70, 2, 56],⟨areaIndex (0,3,4),false,(117129/250000)⟩⟩,
   .regular ⟨.polynomial 28,[568, 566, 26],⟨areaIndex (0,3,4),true,(363267/1000000)⟩⟩, .regular ⟨.polynomial 29,[567, 71, 23],⟨areaIndex (0,4,7),true,(116561/250000)⟩⟩,
   .regular ⟨.polynomial 80,[5, 18, 69],⟨areaIndex (0,4,9),false,(43231/62500)⟩⟩, .regular ⟨.polynomial 30,[569, 21, 12],⟨areaIndex (0,4,9),true,(257871/500000)⟩⟩,
   .regular ⟨.polynomial 31,[39, 19, 16],⟨areaIndex (1,2,3),true,(57527/125000)⟩⟩, .regular ⟨.polynomial 32,[40, 19, 551],⟨areaIndex (1,2,4),true,(63397/125000)⟩⟩,
   .regular ⟨.polynomial 71,[18, 548, 75],⟨areaIndex (2,3,8),true,(436803/1000000)⟩⟩, .regular ⟨.polynomial 33,[553, 549, 29],⟨areaIndex (2,4,8),true,(191621/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(191621/500000)⟩, ⟨areaIndex (2,3,8),true,(436803/1000000)⟩, ⟨areaIndex (1,2,4),true,(63397/125000)⟩,
   ⟨areaIndex (1,2,3),true,(57527/125000)⟩, ⟨areaIndex (0,4,9),true,(257871/500000)⟩, ⟨areaIndex (0,4,9),false,(43231/62500)⟩,
   ⟨areaIndex (0,4,7),true,(116561/250000)⟩, ⟨areaIndex (0,3,4),true,(363267/1000000)⟩, ⟨areaIndex (0,3,4),false,(117129/250000)⟩,
   ⟨areaIndex (0,2,9),true,(93779/200000)⟩, ⟨areaIndex (2,4,8),false,(119921/250000)⟩, ⟨areaIndex (0,4,7),false,(22929/40000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 34,[67, 41, 15],⟨areaIndex (2,5,9),true,(504111/1000000)⟩⟩, .regular ⟨.polynomial 100,[551, 42, 15],⟨areaIndex (2,8,9),true,(81899/250000)⟩⟩,
   .regular ⟨.polynomial 35,[30],⟨areaIndex (2,4,5),false,(796669/1000000)⟩⟩, .regular ⟨.polynomial 36,[39],⟨areaIndex (2,5,9),false,(366351/500000)⟩⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (4,5,9),false,(495889/1000000)⟩⟩, .support 84 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [12, 16] ⟨areaIndex (3,4,7),true,(79857/500000)⟩,
   .regular ⟨.polynomial 37,[9],⟨areaIndex (1,2,5),true,(57527/125000)⟩⟩, .regular ⟨.polynomial 38,[34],⟨areaIndex (2,3,5),false,(112719/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[545, 562, 14, 29, 20, 45],⟨areaIndex (2,3,7),true,(23571/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, false⟩,[546, 563, 15, 30, 18, 37],⟨areaIndex (2,7,9),true,(49567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[547, 564, 16, 31, 49, 566, 556],⟨areaIndex (3,7,9),true,(57823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[548, 11, 585, 46, 548],⟨areaIndex (0,2,8),false,(81067/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(81067/200000)⟩, ⟨areaIndex (3,7,9),true,(57823/500000)⟩, ⟨areaIndex (2,7,9),true,(49567/500000)⟩,
   ⟨areaIndex (2,3,7),true,(23571/200000)⟩, ⟨areaIndex (2,3,5),false,(112719/125000)⟩, ⟨areaIndex (1,2,5),true,(57527/125000)⟩,
   ⟨areaIndex (3,4,7),true,(79857/500000)⟩, ⟨areaIndex (4,5,9),false,(495889/1000000)⟩, ⟨areaIndex (2,5,9),false,(366351/500000)⟩,
   ⟨areaIndex (2,4,5),false,(796669/1000000)⟩, ⟨areaIndex (2,8,9),true,(81899/250000)⟩, ⟨areaIndex (2,5,9),true,(504111/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[549, 12, 586, 47, 21, 17],⟨areaIndex (0,8,9),false,(134283/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[550, 13, 587, 48, 26, 499],⟨areaIndex (2,3,8),false,(562273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[551, 14, 588, 49, 21, 51],⟨areaIndex (3,4,8),true,(11137/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[552, 15, 589, 50, 54, 571, 561],⟨areaIndex (3,8,9),true,(186323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[553, 16, 590, 51, 20, 44],⟨areaIndex (4,8,9),true,(122827/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[25, 2, 591, 593, 41, 6, 33],⟨areaIndex (7,8,9),true,(72207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,7, false⟩,[29, 48, 96, 592, 87, 83],⟨areaIndex (3,7,8),false,(154159/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[550, 9, 580, 62, 64, 31, 58],⟨areaIndex (0,3,7),true,(360239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[551, 10, 581, 63, 81, 55, 46],⟨areaIndex (0,7,8),true,(91967/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[552, 11, 582, 64, 40, 22, 5],⟨areaIndex (3,7,8),true,(240177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[14, 566, 51, 23, 15, 587],⟨areaIndex (1,5,8),true,(19753/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[15, 567, 52, 24, 514, 569, 18],⟨areaIndex (4,8,9),false,(368877/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(368877/1000000)⟩, ⟨areaIndex (1,5,8),true,(19753/125000)⟩, ⟨areaIndex (3,7,8),true,(240177/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(91967/500000)⟩, ⟨areaIndex (0,3,7),true,(360239/1000000)⟩, ⟨areaIndex (3,7,8),false,(154159/500000)⟩,
   ⟨areaIndex (7,8,9),true,(72207/500000)⟩, ⟨areaIndex (4,8,9),true,(122827/500000)⟩, ⟨areaIndex (3,8,9),true,(186323/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(11137/62500)⟩, ⟨areaIndex (2,3,8),false,(562273/1000000)⟩, ⟨areaIndex (0,8,9),false,(134283/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[10, 2, 574, 15, 42, 601, 596],⟨areaIndex (0,5,7),true,(33433/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[11, 3, 575, 16, 18, 590, 2],⟨areaIndex (1,5,7),true,(361211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[12, 4, 576, 17, 517, 572, 2],⟨areaIndex (4,7,9),false,(17/64)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[24, 59, 56, 27, 29, 20],⟨areaIndex (1,2,8),true,(65223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[25, 60, 57, 28, 20, 55],⟨areaIndex (3,5,8),false,(261471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[26, 61, 58, 29, 26],⟨areaIndex (4,5,8),false,(62231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[40, 60, 580, 584, 619, 88, 91],⟨areaIndex (0,1,7),true,(37001/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[41, 61, 581, 585, 44, 38, 607],⟨areaIndex (0,3,7),false,(26473/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,4, false⟩,[42, 62, 582, 586, 569, 65],⟨areaIndex (0,4,7),false,(569841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[43, 63, 583, 587, 35, 5],⟨areaIndex (1,2,7),true,(40389/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,4, false⟩,[44, 64, 584, 588, 566, 596],⟨areaIndex (1,4,7),false,(457/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,3, false⟩,[45, 65, 585, 589, 72, 36],⟨areaIndex (2,3,7),true,(121943/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(121943/1000000)⟩, ⟨areaIndex (1,4,7),false,(457/1000)⟩, ⟨areaIndex (1,2,7),true,(40389/250000)⟩,
   ⟨areaIndex (0,4,7),false,(569841/1000000)⟩, ⟨areaIndex (0,3,7),false,(26473/62500)⟩, ⟨areaIndex (0,1,7),true,(37001/250000)⟩,
   ⟨areaIndex (4,5,8),false,(62231/250000)⟩, ⟨areaIndex (3,5,8),false,(261471/1000000)⟩, ⟨areaIndex (1,2,8),true,(65223/200000)⟩,
   ⟨areaIndex (4,7,9),false,(17/64)⟩, ⟨areaIndex (1,5,7),true,(361211/1000000)⟩, ⟨areaIndex (0,5,7),true,(33433/200000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[46, 66, 586, 590, 591, 65],⟨areaIndex (2,5,7),true,(41611/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, false⟩,[47, 67, 587, 591, 65, 35],⟨areaIndex (2,7,9),true,(51467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[48, 68, 588, 592, 524, 98],⟨areaIndex (3,4,7),false,(117089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[49, 69, 589, 593, 31, 66, 10],⟨areaIndex (3,5,7),false,(583739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[50, 70, 590, 594, 37, 10],⟨areaIndex (4,5,7),false,(268009/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 581, 19, 585, 44, 34, 7],⟨areaIndex (1,2,8),true,(16601/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 582, 72, 74, 100, 628, 11],⟨areaIndex (0,1,8),true,(72863/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 583, 73, 75, 530, 4],⟨areaIndex (3,4,8),false,(59317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[3, 584, 74, 76, 39, 17],⟨areaIndex (4,8,9),false,(71941/200000)⟩⟩, .regular ⟨.polynomial 42,[2, 619, 607],⟨areaIndex (0,1,4),true,(165863/500000)⟩⟩,
   .regular ⟨.polynomial 1,[81, 620, 46],⟨areaIndex (0,2,4),true,(157027/200000)⟩⟩, .regular ⟨.polynomial 44,[68, 71, 9],⟨areaIndex (0,2,9),true,(237873/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(237873/500000)⟩, ⟨areaIndex (0,2,4),true,(157027/200000)⟩, ⟨areaIndex (0,1,4),true,(165863/500000)⟩,
   ⟨areaIndex (4,8,9),false,(71941/200000)⟩, ⟨areaIndex (3,4,8),false,(59317/250000)⟩, ⟨areaIndex (0,1,8),true,(72863/500000)⟩,
   ⟨areaIndex (1,2,8),true,(16601/50000)⟩, ⟨areaIndex (4,5,7),false,(268009/500000)⟩, ⟨areaIndex (3,5,7),false,(583739/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(117089/500000)⟩, ⟨areaIndex (2,7,9),true,(51467/500000)⟩, ⟨areaIndex (2,5,7),true,(41611/250000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 45,[624, 622, 33],⟨areaIndex (0,3,4),true,(11381/31250)⟩⟩, .regular ⟨.polynomial 89,[623, 28, 79],⟨areaIndex (0,4,7),true,(7409/15625)⟩⟩,
   .regular ⟨.polynomial 89,[17, 624, 29],⟨areaIndex (4,7,8),false,(292907/1000000)⟩⟩, .regular ⟨.polynomial 65,[625, 77, 34],⟨areaIndex (0,4,9),true,(261297/500000)⟩⟩,
   .regular ⟨.polynomial 72,[18, 75, 16],⟨areaIndex (1,2,3),true,(241381/500000)⟩⟩, .regular ⟨.polynomial 73,[19, 75, 607],⟨areaIndex (1,2,4),true,(104617/200000)⟩⟩,
   .regular ⟨.polynomial 101,[18, 17, 101],⟨areaIndex (2,3,5),true,(175721/250000)⟩⟩, .regular ⟨.polynomial 46,[19, 605, 33],⟨areaIndex (2,3,8),true,(5689/12500)⟩⟩,
   .regular ⟨.polynomial 91,[600, 34, 596],⟨areaIndex (3,5,7),true,(426177/1000000)⟩⟩, .regular ⟨.polynomial 3,[646, 5, 11, 9, 594],⟨areaIndex (0,1,9),true,(117073/500000)⟩⟩,
   .regular ⟨.polynomial 102,[12, 38, 27, 9, 25],⟨areaIndex (0,1,3),true,(304299/1000000)⟩⟩, .regular ⟨.polynomial 75,[5, 609, 17, 613, 69],⟨areaIndex (1,2,7),true,(33157/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(33157/200000)⟩, ⟨areaIndex (0,1,3),true,(304299/1000000)⟩, ⟨areaIndex (0,1,9),true,(117073/500000)⟩,
   ⟨areaIndex (3,5,7),true,(426177/1000000)⟩, ⟨areaIndex (2,3,8),true,(5689/12500)⟩, ⟨areaIndex (2,3,5),true,(175721/250000)⟩,
   ⟨areaIndex (1,2,4),true,(104617/200000)⟩, ⟨areaIndex (1,2,3),true,(241381/500000)⟩, ⟨areaIndex (0,4,9),true,(261297/500000)⟩,
   ⟨areaIndex (4,7,8),false,(292907/1000000)⟩, ⟨areaIndex (0,4,7),true,(7409/15625)⟩, ⟨areaIndex (0,3,4),true,(11381/31250)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 85,[1, 54, 11, 83, 28],⟨areaIndex (1,3,4),true,(286071/1000000)⟩⟩, .regular ⟨.polynomial 103,[12, 50, 41, 607, 22],⟨areaIndex (0,3,9),true,(161457/500000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 608, 1, 618, 548],⟨areaIndex (1,3,9),true,(3651/15625)⟩⟩, .regular ⟨.polynomial 104,[7, 609, 619, 48, 549],⟨areaIndex (3,8,9),true,(192477/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[17, 610, 15, 92, 69],⟨areaIndex (2,3,4),true,(10631/50000)⟩⟩, .regular ⟨.polynomial 105,[15, 54, 89, 59, 33],⟨areaIndex (4,7,9),true,(47209/250000)⟩⟩,
   .regular ⟨.polynomial 106,[620, 44, 616, 60, 15],⟨areaIndex (2,3,7),true,(15871/125000)⟩⟩, .regular ⟨.polynomial 107,[0, 607, 617, 10, 48],⟨areaIndex (2,5,7),true,(2607/15625)⟩⟩,
   .regular ⟨.polynomial 108,[622, 50, 618, 2, 17],⟨areaIndex (2,7,9),true,(105809/1000000)⟩⟩, .regular ⟨.polynomial 14,[645, 69, 643, 13, 25],⟨areaIndex (0,2,8),true,(65721/200000)⟩⟩,
   .regular ⟨.polynomial 14,[646, 70, 644, 14, 58],⟨areaIndex (3,4,8),true,(192353/1000000)⟩⟩, .regular ⟨.polynomial 95,[645, 100, 643, 71, 59],⟨areaIndex (4,5,8),true,(62837/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(62837/500000)⟩, ⟨areaIndex (3,4,8),true,(192353/1000000)⟩, ⟨areaIndex (0,2,8),true,(65721/200000)⟩,
   ⟨areaIndex (2,7,9),true,(105809/1000000)⟩, ⟨areaIndex (2,5,7),true,(2607/15625)⟩, ⟨areaIndex (2,3,7),true,(15871/125000)⟩,
   ⟨areaIndex (4,7,9),true,(47209/250000)⟩, ⟨areaIndex (2,3,4),true,(10631/50000)⟩, ⟨areaIndex (3,8,9),true,(192477/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(3651/15625)⟩, ⟨areaIndex (0,3,9),true,(161457/500000)⟩, ⟨areaIndex (1,3,4),true,(286071/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 81,[626, 648, 622, 23, 72, 52, 85],⟨areaIndex (4,7,8),true,(215921/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 647, 613, 26, 623, 648, 40],⟨areaIndex (2,5,8),true,(10659/62500)⟩⟩,
   .regular ⟨.polynomial 54,[9, 98, 620, 95, 630, 24, 42],⟨areaIndex (2,4,9),true,(46087/200000)⟩⟩, .regular ⟨.polynomial 77,[22, 649, 10, 32, 21, 651, 63],⟨areaIndex (1,3,4),true,(153611/500000)⟩⟩,
   .regular ⟨.polynomial 55,[622, 6, 1, 652, 632, 650, 63],⟨areaIndex (2,3,4),true,(22579/100000)⟩⟩, .regular ⟨.polynomial 55,[623, 7, 2, 653, 633, 651, 563],⟨areaIndex (0,8,9),true,(198169/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[47, 3, 639, 31, 20, 632, 610],⟨areaIndex (0,7,9),true,(166131/1000000)⟩⟩, .regular ⟨.polynomial 109,[3, 5, 8, 72, 641, 24, 76],⟨areaIndex (1,3,8),true,(32367/125000)⟩⟩,
   .regular ⟨.polynomial 57,[69, 73, 641, 25, 17, 12, 76],⟨areaIndex (1,3,7),true,(107531/500000)⟩⟩, .regular ⟨.polynomial 58,[32, 631, 655, 14, 657, 635, 37],⟨areaIndex (0,2,7),true,(28621/125000)⟩⟩,
   .regular ⟨.polynomial 110,[11, 13, 18, 636, 628, 632, 37],⟨areaIndex (2,3,7),true,(13039/100000)⟩⟩, .regular ⟨.polynomial 111,[37, 623, 645, 58, 657, 57, 42],⟨areaIndex (0,1,8),true,(149229/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(149229/1000000)⟩, ⟨areaIndex (2,3,7),true,(13039/100000)⟩, ⟨areaIndex (0,2,7),true,(28621/125000)⟩,
   ⟨areaIndex (1,3,7),true,(107531/500000)⟩, ⟨areaIndex (1,3,8),true,(32367/125000)⟩, ⟨areaIndex (0,7,9),true,(166131/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(198169/1000000)⟩, ⟨areaIndex (2,3,4),true,(22579/100000)⟩, ⟨areaIndex (1,3,4),true,(153611/500000)⟩,
   ⟨areaIndex (2,4,9),true,(46087/200000)⟩, ⟨areaIndex (2,5,8),true,(10659/62500)⟩, ⟨areaIndex (4,7,8),true,(215921/1000000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 112,[0, 658, 646],⟨areaIndex (0,1,4),true,(335229/1000000)⟩⟩, .regular ⟨.polynomial 69,[622, 36, 571],⟨areaIndex (0,2,3),false,(164677/200000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 66, 3],⟨areaIndex (0,2,3),true,(719597/1000000)⟩⟩, .regular ⟨.polynomial 61,[624, 5, 641],⟨areaIndex (0,4,7),false,(559609/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[6, 9, 19],⟨areaIndex (0,2,9),true,(125227/250000)⟩⟩, .regular ⟨.polynomial 82,[69, 1, 50],⟨areaIndex (0,3,4),false,(108387/250000)⟩⟩,
   .regular ⟨.polynomial 28,[666, 664, 19],⟨areaIndex (0,3,4),true,(378353/1000000)⟩⟩, .regular ⟨.polynomial 29,[665, 70, 18],⟨areaIndex (0,4,7),true,(98571/200000)⟩⟩,
   .regular ⟨.polynomial 80,[4, 13, 65],⟨areaIndex (0,4,9),false,(659103/1000000)⟩⟩, .regular ⟨.polynomial 71,[10, 643, 71],⟨areaIndex (2,3,8),true,(463567/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[648, 644, 21],⟨areaIndex (2,4,8),true,(401921/1000000)⟩⟩, .regular ⟨.polynomial 35,[20],⟨areaIndex (2,4,5),false,(153913/200000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(153913/200000)⟩, ⟨areaIndex (2,4,8),true,(401921/1000000)⟩, ⟨areaIndex (2,3,8),true,(463567/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(659103/1000000)⟩, ⟨areaIndex (0,4,7),true,(98571/200000)⟩, ⟨areaIndex (0,3,4),true,(378353/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(108387/250000)⟩, ⟨areaIndex (0,2,9),true,(125227/250000)⟩, ⟨areaIndex (0,4,7),false,(559609/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(719597/1000000)⟩, ⟨areaIndex (0,2,3),false,(164677/200000)⟩, ⟨areaIndex (0,1,4),true,(335229/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.support 88 ⟨areaIndex (1,3,4), areaIndex (1,4,7), areaIndex (3,4,7), (1023/1000)⟩ [57, 61] ⟨areaIndex (1,3,4),false,(423259/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[634, 651, 5, 15, 10, 20],⟨areaIndex (2,3,7),true,(26911/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, false⟩,[635, 652, 6, 16, 9, 23],⟨areaIndex (2,7,9),true,(28173/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[636, 653, 7, 17, 37, 655, 645],⟨areaIndex (3,7,9),true,(58627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[637, 5, 674, 30, 637],⟨areaIndex (0,2,8),false,(12083/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[638, 6, 675, 31, 10, 24],⟨areaIndex (3,4,8),true,(98157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[639, 7, 676, 32, 40, 658, 648],⟨areaIndex (3,8,9),true,(9891/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[13, 1, 677, 679, 17, 589],⟨areaIndex (2,3,8),false,(267889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[14, 2, 678, 680, 641, 27],⟨areaIndex (2,4,8),false,(454931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[636, 6, 666, 45, 46, 18, 43],⟨areaIndex (0,3,7),true,(77063/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[637, 7, 667, 46, 22, 36, 28],⟨areaIndex (0,7,8),true,(12337/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[638, 8, 668, 47, 27, 13, 4],⟨areaIndex (3,7,8),true,(64801/250000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(64801/250000)⟩, ⟨areaIndex (0,7,8),true,(12337/62500)⟩, ⟨areaIndex (0,3,7),true,(77063/200000)⟩,
   ⟨areaIndex (2,4,8),false,(454931/1000000)⟩, ⟨areaIndex (2,3,8),false,(267889/500000)⟩, ⟨areaIndex (3,8,9),true,(9891/50000)⟩,
   ⟨areaIndex (3,4,8),true,(98157/500000)⟩, ⟨areaIndex (0,2,8),false,(12083/31250)⟩, ⟨areaIndex (3,7,9),true,(58627/500000)⟩,
   ⟨areaIndex (2,7,9),true,(28173/250000)⟩, ⟨areaIndex (2,3,7),true,(26911/200000)⟩, ⟨areaIndex (1,3,4),false,(423259/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,8, false⟩,[4, 0, 658, 10, 13, 6],⟨areaIndex (4,7,8),true,(228521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[13, 37, 35, 14, 13],⟨areaIndex (4,5,8),false,(1971/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[5, 1, 660, 664, 699, 25, 26],⟨areaIndex (0,1,7),true,(38503/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[6, 2, 661, 665, 25, 20, 687],⟨areaIndex (0,3,7),false,(78077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[7, 3, 662, 666, 11, 686],⟨areaIndex (0,7,8),false,(209559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[8, 4, 663, 667, 17, 3],⟨areaIndex (4,5,7),false,(495219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[0, 654, 5, 42, 29, 700, 3],⟨areaIndex (0,1,8),true,(38493/250000)⟩⟩, .regular ⟨.polynomial 89,[689, 8, 6],⟨areaIndex (0,4,7),true,(518913/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[5, 692, 1, 10, 3],⟨areaIndex (0,1,3),true,(10983/31250)⟩⟩, .regular ⟨.polynomial 114,[11, 691, 693, 1, 4],⟨areaIndex (0,3,4),true,(200643/500000)⟩⟩,
   .regular ⟨.polynomial 115,[6, 25, 0, 39, 2],⟨areaIndex (0,3,9),false,(18369/50000)⟩⟩, .regular ⟨.polynomial 85,[7, 22, 1, 38, 2],⟨areaIndex (3,4,7),false,(56147/250000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(56147/250000)⟩, ⟨areaIndex (0,3,9),false,(18369/50000)⟩, ⟨areaIndex (0,3,4),true,(200643/500000)⟩,
   ⟨areaIndex (0,1,3),true,(10983/31250)⟩, ⟨areaIndex (0,4,7),true,(518913/1000000)⟩, ⟨areaIndex (0,1,8),true,(38493/250000)⟩,
   ⟨areaIndex (4,5,7),false,(495219/1000000)⟩, ⟨areaIndex (0,7,8),false,(209559/1000000)⟩, ⟨areaIndex (0,3,7),false,(78077/200000)⟩,
   ⟨areaIndex (0,1,7),true,(38503/250000)⟩, ⟨areaIndex (4,5,8),false,(1971/10000)⟩, ⟨areaIndex (4,7,8),true,(228521/1000000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 116,[1, 23, 3, 666, 2],⟨areaIndex (1,3,9),false,(61209/200000)⟩⟩, .regular ⟨.polynomial 117,[9, 0, 4, 21, 40],⟨areaIndex (0,3,9),false,(181961/500000)⟩⟩,
   .regular ⟨.polynomial 103,[4, 22, 16, 668, 2],⟨areaIndex (0,3,9),true,(369061/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(369061/1000000)⟩, ⟨areaIndex (0,3,9),false,(181961/500000)⟩, ⟨areaIndex (1,3,9),false,(61209/200000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,3,9)) (low := (369061/1000000))
    (high := (181961/500000)) hb55
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmpppppStage0
