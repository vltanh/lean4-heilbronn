module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLLp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(475249/1000000)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((343463/1000000),(1165687/2000000)), ((322307/500000),(1)), ((21133/200000),(323581/500000)), ((119863/1000000),(560531/1000000)), ((4117/8000),(429103/500000)), ((191411/1000000),(121263/200000)), ((33033/250000),(185757/500000)), ((627711/1000000),(420219/500000)), ((373443/500000),(1)), ((119863/1000000),(22003/40000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(1322467418937/2000000000000)⟩, ⟨areaIndex (4,5,6),false,(1071680048001/2000000000000)⟩, ⟨areaIndex (3,5,9),false,(405338301/500000000)⟩,
   ⟨areaIndex (2,4,9),false,(22688337623/40000000000)⟩, ⟨areaIndex (2,4,5),false,(689009203631/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(638072687/1000000000)⟩, ⟨areaIndex (1,8,9),false,(748439087459/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(7619561417/8000000000)⟩,
   ⟨areaIndex (1,5,8),false,(35464909441/100000000000)⟩, ⟨areaIndex (1,4,5),false,(1165687/2000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(1025964259119/2000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(855870751327/1000000000000)⟩, ⟨areaIndex (0,1,8),false,(653332061/1953125000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(343463/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(598947447487/2000000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(37338905521/250000000000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(64053450571/200000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(314549712317/500000000000)⟩, ⟨areaIndex (1,3,4),true,(867871399/2000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(169415117363/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(546215472063/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(447647588291/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(16774323223/125000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (1322467418937/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (1071680048001/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (405338301/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (22688337623/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (689009203631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (638072687/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (748439087459/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (7619561417/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (35464909441/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (1165687/2000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (1025964259119/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (855870751327/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (653332061/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (343463/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (598947447487/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (37338905521/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (64053450571/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (314549712317/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (867871399/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (169415117363/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (546215472063/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (447647588291/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (47923032599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (16774323223/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 3 5 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 3 5 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 5 2 3 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 0 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 0 2 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 7 1 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 8 0 1 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 8 0 1 3 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (4,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[(0,1,8)]), ((-1),[(1,8,9)]), ((-93/125),[])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,8)) (ps := [6, 7]) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,2,8) 6

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,5,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,5,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (4,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,5,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 1 4 3 5 7 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 3 4 5 7 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 5 9 0 1 3 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hs,
   clause51_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[61, 56, 23],⟨areaIndex (0,4,9),true,(71083/200000)⟩⟩, .regular ⟨.polynomial 1,[49, 48, 21],⟨areaIndex (1,5,9),true,(67071/200000)⟩⟩,
   .regular ⟨.polynomial 2,[75, 47, 68, 57, 18],⟨areaIndex (1,2,5),true,(4159/25000)⟩⟩, .regular ⟨.polynomial 3,[71, 43, 70, 46, 9],⟨areaIndex (0,2,7),true,(30281/250000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 44, 47, 45, 10],⟨areaIndex (2,5,7),true,(151211/1000000)⟩⟩, .regular ⟨.polynomial 5,[58, 48, 56, 51, 17],⟨areaIndex (3,4,7),true,(98281/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 33, 68, 46, 10],⟨areaIndex (0,4,7),true,(54731/250000)⟩⟩, .regular ⟨.polynomial 7,[67, 32, 6, 33, 20],⟨areaIndex (4,8,9),true,(57507/500000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 27, 6, 39, 10],⟨areaIndex (1,5,8),true,(110641/1000000)⟩⟩, .regular ⟨.polynomial 9,[54, 28, 47, 40, 11],⟨areaIndex (2,5,8),true,(111621/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 70, 31, 73, 41, 3, 23],⟨areaIndex (3,7,8),true,(69891/500000)⟩⟩, .regular ⟨.polynomial 11,[42, 10, 30, 74, 41, 71, 24],⟨areaIndex (3,8,9),true,(164527/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(164527/1000000)⟩, ⟨areaIndex (3,7,8),true,(69891/500000)⟩, ⟨areaIndex (2,5,8),true,(111621/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(110641/1000000)⟩, ⟨areaIndex (4,8,9),true,(57507/500000)⟩, ⟨areaIndex (0,4,7),true,(54731/250000)⟩,
   ⟨areaIndex (3,4,7),true,(98281/1000000)⟩, ⟨areaIndex (2,5,7),true,(151211/1000000)⟩, ⟨areaIndex (0,2,7),true,(30281/250000)⟩,
   ⟨areaIndex (1,2,5),true,(4159/25000)⟩, ⟨areaIndex (1,5,9),true,(67071/200000)⟩, ⟨areaIndex (0,4,9),true,(71083/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 9, 52, 64, 55, 61, 18],⟨areaIndex (1,5,7),true,(7899/50000)⟩⟩, .regular ⟨.polynomial 13,[33, 80, 69, 54, 71, 53, 16],⟨areaIndex (0,5,7),true,(5483/31250)⟩⟩,
   .regular ⟨.polynomial 14,[81, 45, 74, 59, 78, 49, 29],⟨areaIndex (2,4,8),true,(150113/1000000)⟩⟩, .regular ⟨.polynomial 15,[70, 42, 67, 55, 12, 9, 20],⟨areaIndex (1,4,7),true,(80401/500000)⟩⟩,
   .regular ⟨.polynomial 16,[88, 42, 68, 76, 86, 50, 31],⟨areaIndex (1,4,8),true,(23599/250000)⟩⟩, .regular ⟨.polynomial 17,[89, 38, 68, 76, 86, 48, 26],⟨areaIndex (0,3,7),true,(46841/500000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 74, 46],⟨areaIndex (0,3,9),true,(139841/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 75, 42],⟨areaIndex (0,4,9),true,(101231/250000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 76, 40],⟨areaIndex (0,5,9),true,(22591/62500)⟩⟩, .regular ⟨.polynomial 21,[4, 12, 47],⟨areaIndex (1,4,5),true,(298037/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 12, 48],⟨areaIndex (2,4,5),true,(177367/500000)⟩⟩, .regular ⟨.polynomial 23,[54, 12, 44],⟨areaIndex (3,5,7),true,(162891/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(162891/500000)⟩, ⟨areaIndex (2,4,5),true,(177367/500000)⟩, ⟨areaIndex (1,4,5),true,(298037/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(22591/62500)⟩, ⟨areaIndex (0,4,9),true,(101231/250000)⟩, ⟨areaIndex (0,3,9),true,(139841/500000)⟩,
   ⟨areaIndex (0,3,7),true,(46841/500000)⟩, ⟨areaIndex (1,4,8),true,(23599/250000)⟩, ⟨areaIndex (1,4,7),true,(80401/500000)⟩,
   ⟨areaIndex (2,4,8),true,(150113/1000000)⟩, ⟨areaIndex (0,5,7),true,(5483/31250)⟩, ⟨areaIndex (1,5,7),true,(7899/50000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[55, 12, 43],⟨areaIndex (3,5,9),true,(350527/1000000)⟩⟩, .regular ⟨.polynomial 25,[51, 17, 44],⟨areaIndex (4,5,9),true,(150507/500000)⟩⟩,
   .regular ⟨.polynomial 26,[43],⟨areaIndex (1,8,9),true,(409493/1000000)⟩⟩, .regular ⟨.polynomial 27,[82],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 28,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[74],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[44, 58, 86, 12, 103, 85, 84],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[44, 57, 90, 91, 100, 15, 18],⟨areaIndex (1,7,8),true,(7317/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[45, 58, 91, 92, 28, 72, 27],⟨areaIndex (2,7,8),true,(108651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[46, 59, 92, 93, 14, 66, 8],⟨areaIndex (3,8,9),true,(173531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[47, 60, 93, 94, 14, 8],⟨areaIndex (4,8,9),true,(127981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[47, 78, 86, 4, 18, 20, 69],⟨areaIndex (4,7,8),true,(2521/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(2521/25000)⟩, ⟨areaIndex (4,8,9),true,(127981/1000000)⟩, ⟨areaIndex (3,8,9),true,(173531/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(108651/1000000)⟩, ⟨areaIndex (1,7,8),true,(7317/62500)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(409493/1000000)⟩, ⟨areaIndex (4,5,9),true,(150507/500000)⟩, ⟨areaIndex (3,5,9),true,(350527/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[43, 54, 83, 4, 89, 70, 69],⟨areaIndex (3,4,7),true,(33841/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[43, 0, 77, 80, 110, 109, 108],⟨areaIndex (0,1,7),true,(110409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[44, 1, 78, 81, 10, 90, 16],⟨areaIndex (1,5,7),true,(166401/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[45, 2, 79, 82, 84, 16],⟨areaIndex (2,5,7),true,(76427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[46, 3, 80, 83, 11, 75],⟨areaIndex (3,5,7),false,(629053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[47, 4, 81, 84, 45, 11],⟨areaIndex (4,5,7),false,(532761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[45, 65, 78, 82, 108, 104, 21],⟨areaIndex (0,5,7),true,(292519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 64, 32, 74, 95, 4],⟨areaIndex (1,5,8),true,(2222/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 65, 33, 75, 89, 4],⟨areaIndex (2,5,8),true,(125199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[4, 66, 34, 76, 89, 84, 82],⟨areaIndex (2,6,8),true,(60249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[47, 68, 70, 72, 9, 22, 75],⟨areaIndex (3,7,8),true,(70377/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 68, 11, 73, 109, 4],⟨areaIndex (0,5,8),true,(19953/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(19953/200000)⟩, ⟨areaIndex (3,7,8),true,(70377/500000)⟩, ⟨areaIndex (2,6,8),true,(60249/500000)⟩,
   ⟨areaIndex (2,5,8),true,(125199/1000000)⟩, ⟨areaIndex (1,5,8),true,(2222/15625)⟩, ⟨areaIndex (0,5,7),true,(292519/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(532761/1000000)⟩, ⟨areaIndex (3,5,7),false,(629053/1000000)⟩, ⟨areaIndex (2,5,7),true,(76427/500000)⟩,
   ⟨areaIndex (1,5,7),true,(166401/500000)⟩, ⟨areaIndex (0,1,7),true,(110409/1000000)⟩, ⟨areaIndex (3,4,7),true,(33841/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[15, 69],⟨areaIndex (2,3,5),true,(708501/1000000)⟩⟩, .regular ⟨.polynomial 30,[114, 106, 3],⟨areaIndex (0,2,8),true,(153249/500000)⟩⟩,
   .regular ⟨.polynomial 31,[110, 2, 76],⟨areaIndex (0,4,5),true,(57153/200000)⟩⟩, .regular ⟨.polynomial 32,[8, 107, 71],⟨areaIndex (0,5,9),true,(478519/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 103, 95],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 34,[36, 9, 79],⟨areaIndex (1,4,5),true,(82401/250000)⟩⟩,
   .regular ⟨.polynomial 35,[97, 94, 17],⟨areaIndex (2,3,4),true,(80341/250000)⟩⟩, .regular ⟨.polynomial 36,[40, 10, 81],⟨areaIndex (2,4,5),true,(46039/125000)⟩⟩,
   .regular ⟨.polynomial 37,[87, 9, 77],⟨areaIndex (3,5,7),true,(163377/500000)⟩⟩, .regular ⟨.polynomial 38,[88, 23, 76],⟨areaIndex (3,5,9),true,(359531/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[84, 22, 79],⟨areaIndex (4,5,7),true,(7171/25000)⟩⟩, .regular ⟨.polynomial 40,[85, 24, 78],⟨areaIndex (4,5,9),true,(313981/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(313981/1000000)⟩, ⟨areaIndex (4,5,7),true,(7171/25000)⟩, ⟨areaIndex (3,5,9),true,(359531/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(163377/500000)⟩, ⟨areaIndex (2,4,5),true,(46039/125000)⟩, ⟨areaIndex (2,3,4),true,(80341/250000)⟩,
   ⟨areaIndex (1,4,5),true,(82401/250000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,5,9),true,(478519/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(57153/200000)⟩, ⟨areaIndex (0,2,8),true,(153249/500000)⟩, ⟨areaIndex (2,3,5),true,(708501/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[113, 21, 111, 6, 71],⟨areaIndex (1,4,7),true,(35361/200000)⟩⟩, .regular ⟨.polynomial 4,[12, 101, 104, 5, 67],⟨areaIndex (2,5,7),true,(156947/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[129, 3, 11, 102, 66],⟨areaIndex (0,4,7),true,(22493/100000)⟩⟩, .regular ⟨.polynomial 42,[12, 82, 11, 89, 63],⟨areaIndex (0,5,8),true,(107493/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 85, 2, 95, 23],⟨areaIndex (2,5,8),true,(31987/250000)⟩⟩, .regular ⟨.polynomial 44,[115, 84, 38, 96, 74],⟨areaIndex (3,8,9),true,(38273/200000)⟩⟩,
   .regular ⟨.polynomial 45,[49, 85, 39, 92, 75],⟨areaIndex (4,8,9),true,(26427/200000)⟩⟩, .regular ⟨.polynomial 46,[10, 50, 88, 120, 98, 6, 77],⟨areaIndex (3,7,8),true,(150371/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 110, 88, 13, 8, 111, 39],⟨areaIndex (4,7,9),true,(94557/1000000)⟩⟩, .regular ⟨.polynomial 14,[136, 100, 129, 20, 19, 104, 84],⟨areaIndex (2,4,8),true,(154551/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 11, 122, 110, 42, 33, 41],⟨areaIndex (1,4,7),true,(201327/1000000)⟩⟩, .regular ⟨.polynomial 48,[143, 91, 122, 19, 33, 13, 79],⟨areaIndex (0,3,7),true,(105123/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(105123/1000000)⟩, ⟨areaIndex (1,4,7),true,(201327/1000000)⟩, ⟨areaIndex (2,4,8),true,(154551/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(94557/1000000)⟩, ⟨areaIndex (3,7,8),true,(150371/1000000)⟩, ⟨areaIndex (4,8,9),true,(26427/200000)⟩,
   ⟨areaIndex (3,8,9),true,(38273/200000)⟩, ⟨areaIndex (2,5,8),true,(31987/250000)⟩, ⟨areaIndex (0,5,8),true,(107493/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(22493/100000)⟩, ⟨areaIndex (2,5,7),true,(156947/1000000)⟩, ⟨areaIndex (1,4,7),true,(35361/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[132, 8, 98],⟨areaIndex (0,4,5),true,(293493/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 129, 4],⟨areaIndex (0,4,9),true,(412487/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 9, 100],⟨areaIndex (2,4,5),true,(375499/1000000)⟩⟩, .regular ⟨.polynomial 23,[106, 7, 96],⟨areaIndex (3,5,7),true,(336371/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[107, 10, 95],⟨areaIndex (3,5,9),true,(75473/200000)⟩⟩, .regular ⟨.polynomial 25,[103, 10, 96],⟨areaIndex (4,5,9),true,(63627/200000)⟩⟩,
   .regular ⟨.polynomial 50,[5],⟨areaIndex (0,2,5),true,(293493/1000000)⟩⟩, .regular ⟨.polynomial 28,[30],⟨areaIndex (3,4,5),false,(291499/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[25],⟨areaIndex (2,4,5),false,(169659/250000)⟩⟩, .regular ⟨.polynomial 51,[6],⟨areaIndex (2,3,4),false,(624501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[96, 110, 138, 10, 155, 29, 136],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[96, 109, 19, 143, 79, 123, 21],⟨areaIndex (2,7,8),true,(109691/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(109691/1000000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,3,4),false,(624501/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(169659/250000)⟩, ⟨areaIndex (3,4,5),false,(291499/1000000)⟩, ⟨areaIndex (0,2,5),true,(293493/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(63627/200000)⟩, ⟨areaIndex (3,5,9),true,(75473/200000)⟩, ⟨areaIndex (3,5,7),true,(336371/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(375499/1000000)⟩, ⟨areaIndex (0,4,9),true,(412487/1000000)⟩, ⟨areaIndex (0,4,5),true,(293493/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[97, 110, 20, 144, 12, 47, 8],⟨areaIndex (3,7,8),true,(153383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[98, 111, 21, 145, 11, 7],⟨areaIndex (4,8,9),true,(16557/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[98, 129, 137, 3, 69, 16, 120],⟨areaIndex (4,7,8),true,(20287/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 50, 127, 130, 160, 159, 158],⟨areaIndex (0,1,7),true,(110787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 51, 128, 131, 156, 155],⟨areaIndex (0,2,7),true,(30939/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 52, 129, 132, 40, 14],⟨areaIndex (2,5,7),true,(40357/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 53, 130, 133, 61, 125],⟨areaIndex (3,5,7),false,(155753/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 54, 131, 134, 10, 11],⟨areaIndex (4,5,7),false,(519923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[95, 23, 128, 132, 13, 19, 40],⟨areaIndex (0,5,7),true,(32383/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 114, 8, 124, 44, 3],⟨areaIndex (2,5,8),true,(64929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[3, 115, 9, 125, 138, 133, 131],⟨areaIndex (2,6,8),true,(24153/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 116, 8, 121, 22, 2],⟨areaIndex (0,5,8),true,(55211/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(55211/500000)⟩, ⟨areaIndex (2,6,8),true,(24153/200000)⟩, ⟨areaIndex (2,5,8),true,(64929/500000)⟩,
   ⟨areaIndex (0,5,7),true,(32383/100000)⟩, ⟨areaIndex (4,5,7),false,(519923/1000000)⟩, ⟨areaIndex (3,5,7),false,(155753/250000)⟩,
   ⟨areaIndex (2,5,7),true,(40357/250000)⟩, ⟨areaIndex (0,2,7),true,(30939/250000)⟩, ⟨areaIndex (0,1,7),true,(110787/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(20287/200000)⟩, ⟨areaIndex (4,8,9),true,(16557/125000)⟩, ⟨areaIndex (3,7,8),true,(153383/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[12, 117],⟨areaIndex (2,3,5),true,(709541/1000000)⟩⟩, .regular ⟨.polynomial 30,[162, 154, 2],⟨areaIndex (0,2,8),true,(61353/200000)⟩⟩,
   .regular ⟨.polynomial 31,[158, 2, 124],⟨areaIndex (0,4,5),true,(148211/500000)⟩⟩, .regular ⟨.polynomial 32,[6, 155, 119],⟨areaIndex (0,5,9),true,(50983/100000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 151, 143],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 36,[31, 7, 127],⟨areaIndex (2,4,5),true,(377409/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[133, 17, 123],⟨areaIndex (3,5,7),true,(339383/1000000)⟩⟩, .regular ⟨.polynomial 39,[129, 16, 124],⟨areaIndex (4,5,7),true,(57487/200000)⟩⟩,
   .regular ⟨.polynomial 40,[130, 18, 123],⟨areaIndex (4,5,9),true,(39807/125000)⟩⟩, .regular ⟨.polynomial 4,[8, 145, 148, 3, 23],⟨areaIndex (2,5,7),true,(161867/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[173, 2, 7, 146, 25],⟨areaIndex (0,4,7),true,(230221/1000000)⟩⟩, .regular ⟨.polynomial 7,[167, 2, 33, 133, 120],⟨areaIndex (4,8,9),true,(66257/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(66257/500000)⟩, ⟨areaIndex (0,4,7),true,(230221/1000000)⟩, ⟨areaIndex (2,5,7),true,(161867/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(39807/125000)⟩, ⟨areaIndex (4,5,7),true,(57487/200000)⟩, ⟨areaIndex (3,5,7),true,(339383/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(377409/1000000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩, ⟨areaIndex (0,5,9),true,(50983/100000)⟩,
   ⟨areaIndex (0,4,5),true,(148211/500000)⟩, ⟨areaIndex (0,2,8),true,(61353/200000)⟩, ⟨areaIndex (2,3,5),true,(709541/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[9, 127, 8, 134, 108],⟨areaIndex (0,5,8),true,(28349/250000)⟩⟩, .regular ⟨.polynomial 43,[12, 130, 3, 140, 18],⟨areaIndex (2,5,8),true,(130079/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[141, 36, 129, 173, 33, 170, 123],⟨areaIndex (3,8,9),true,(192707/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 94, 132, 164, 142, 40, 121],⟨areaIndex (3,7,8),true,(156329/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 154, 132, 57, 7, 155, 83],⟨areaIndex (4,7,9),true,(23769/250000)⟩⟩, .regular ⟨.polynomial 14,[180, 144, 173, 16, 15, 148, 128],⟨areaIndex (2,4,8),true,(154689/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[186, 134, 165, 14, 26, 37, 122],⟨areaIndex (0,3,7),true,(110397/1000000)⟩⟩, .regular ⟨.polynomial 49,[175, 6, 141],⟨areaIndex (0,4,5),true,(74849/250000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 172, 3],⟨areaIndex (0,4,9),true,(418297/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 7, 143],⟨areaIndex (2,4,5),true,(47221/125000)⟩⟩,
   .regular ⟨.polynomial 23,[149, 6, 139],⟨areaIndex (3,5,7),true,(342329/1000000)⟩⟩, .regular ⟨.polynomial 24,[150, 8, 138],⟨areaIndex (3,5,9),true,(378707/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(378707/1000000)⟩, ⟨areaIndex (3,5,7),true,(342329/1000000)⟩, ⟨areaIndex (2,4,5),true,(47221/125000)⟩,
   ⟨areaIndex (0,4,9),true,(418297/1000000)⟩, ⟨areaIndex (0,4,5),true,(74849/250000)⟩, ⟨areaIndex (0,3,7),true,(110397/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(154689/1000000)⟩, ⟨areaIndex (4,7,9),true,(23769/250000)⟩, ⟨areaIndex (3,7,8),true,(156329/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(192707/1000000)⟩, ⟨areaIndex (2,5,8),true,(130079/1000000)⟩, ⟨areaIndex (0,5,8),true,(28349/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[146, 12, 139],⟨areaIndex (4,5,9),true,(159257/500000)⟩⟩, .regular ⟨.polynomial 50,[5],⟨areaIndex (0,2,5),true,(74849/250000)⟩⟩,
   .regular ⟨.polynomial 51,[4],⟨areaIndex (2,3,4),false,(77779/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[137, 151, 179, 8, 196, 22, 177],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[137, 150, 15, 184, 35, 164, 18],⟨areaIndex (2,7,8),true,(5553/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[138, 151, 16, 185, 10, 88, 6],⟨areaIndex (3,7,8),true,(157963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[139, 152, 17, 186, 9, 5],⟨areaIndex (4,8,9),true,(66789/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[139, 170, 178, 3, 110, 13, 161],⟨areaIndex (4,7,8),true,(101453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 91, 168, 171, 201, 200, 199],⟨areaIndex (0,1,7),true,(27713/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 92, 169, 172, 197, 196],⟨areaIndex (0,2,7),true,(124207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 93, 170, 173, 33, 12],⟨areaIndex (2,5,7),true,(162511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 94, 171, 174, 102, 166],⟨areaIndex (3,5,7),false,(621977/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(621977/1000000)⟩, ⟨areaIndex (2,5,7),true,(162511/1000000)⟩, ⟨areaIndex (0,2,7),true,(124207/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(27713/250000)⟩, ⟨areaIndex (4,7,8),true,(101453/1000000)⟩, ⟨areaIndex (4,8,9),true,(66789/500000)⟩,
   ⟨areaIndex (3,7,8),true,(157963/1000000)⟩, ⟨areaIndex (2,7,8),true,(5553/50000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(77779/125000)⟩, ⟨areaIndex (0,2,5),true,(74849/250000)⟩, ⟨areaIndex (4,5,9),true,(159257/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[135, 19, 168, 172, 10, 16, 32],⟨areaIndex (0,5,7),true,(166949/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 154, 7, 164, 36, 2],⟨areaIndex (2,5,8),true,(16299/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[2, 155, 8, 165, 178, 173, 171],⟨areaIndex (2,6,8),true,(120811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[135, 154, 8, 161, 19, 35],⟨areaIndex (0,5,8),true,(56907/500000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 157],⟨areaIndex (2,3,5),true,(71091/100000)⟩⟩, .regular ⟨.polynomial 30,[202, 194, 2],⟨areaIndex (0,2,8),true,(306811/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[198, 2, 164],⟨areaIndex (0,4,5),true,(149907/500000)⟩⟩, .regular ⟨.polynomial 32,[6, 195, 159],⟨areaIndex (0,5,9),true,(259949/500000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 191, 183],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 36,[27, 7, 167],⟨areaIndex (2,4,5),true,(378081/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[173, 16, 163],⟨areaIndex (3,5,7),true,(343963/1000000)⟩⟩, .regular ⟨.polynomial 39,[169, 15, 164],⟨areaIndex (4,5,7),true,(287453/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(287453/1000000)⟩, ⟨areaIndex (3,5,7),true,(343963/1000000)⟩, ⟨areaIndex (2,4,5),true,(378081/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(303879/1000000)⟩, ⟨areaIndex (0,5,9),true,(259949/500000)⟩, ⟨areaIndex (0,4,5),true,(149907/500000)⟩,
   ⟨areaIndex (0,2,8),true,(306811/1000000)⟩, ⟨areaIndex (2,3,5),true,(71091/100000)⟩, ⟨areaIndex (0,5,8),true,(56907/500000)⟩,
   ⟨areaIndex (2,6,8),true,(120811/1000000)⟩, ⟨areaIndex (2,5,8),true,(16299/125000)⟩, ⟨areaIndex (0,5,7),true,(166949/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[170, 17, 163],⟨areaIndex (4,5,9),true,(159789/500000)⟩⟩, .regular ⟨.polynomial 4,[8, 185, 188, 3, 22],⟨areaIndex (2,5,7),true,(81381/500000)⟩⟩,
   .regular ⟨.polynomial 6,[213, 2, 7, 186, 65],⟨areaIndex (0,4,7),true,(115349/500000)⟩⟩, .regular ⟨.polynomial 7,[207, 2, 30, 173, 160],⟨areaIndex (4,8,9),true,(133771/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 167, 8, 174, 148],⟨areaIndex (0,5,8),true,(115289/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 170, 3, 180, 17],⟨areaIndex (2,5,8),true,(65317/500000)⟩⟩,
   .regular ⟨.polynomial 11,[181, 33, 169, 213, 30, 210, 163],⟨areaIndex (3,8,9),true,(194003/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 193, 171, 96, 6, 194, 122],⟨areaIndex (4,7,9),true,(95193/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[219, 183, 212, 15, 14, 187, 167],⟨areaIndex (2,4,8),true,(77419/500000)⟩⟩, .regular ⟨.polynomial 48,[225, 173, 204, 13, 24, 33, 161],⟨areaIndex (0,3,7),true,(55781/500000)⟩⟩,
   .regular ⟨.polynomial 49,[214, 5, 180],⟨areaIndex (0,4,5),true,(301289/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 211, 3],⟨areaIndex (0,4,9),true,(418891/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(418891/1000000)⟩, ⟨areaIndex (0,4,5),true,(301289/1000000)⟩, ⟨areaIndex (0,3,7),true,(55781/500000)⟩,
   ⟨areaIndex (2,4,8),true,(77419/500000)⟩, ⟨areaIndex (4,7,9),true,(95193/1000000)⟩, ⟨areaIndex (3,8,9),true,(194003/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(65317/500000)⟩, ⟨areaIndex (0,5,8),true,(115289/1000000)⟩, ⟨areaIndex (4,8,9),true,(133771/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(115349/500000)⟩, ⟨areaIndex (2,5,7),true,(81381/500000)⟩, ⟨areaIndex (4,5,9),true,(159789/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[3, 6, 182],⟨areaIndex (2,4,5),true,(47309/125000)⟩⟩, .regular ⟨.polynomial 24,[188, 6, 176],⟨areaIndex (3,5,9),true,(380003/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[184, 10, 177],⟨areaIndex (4,5,9),true,(319771/1000000)⟩⟩, .regular ⟨.polynomial 50,[4],⟨areaIndex (0,2,5),true,(301289/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3],⟨areaIndex (2,3,4),false,(77691/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[175, 189, 217, 7, 234, 20, 215],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[175, 188, 13, 222, 32, 202, 16],⟨areaIndex (2,7,8),true,(13913/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[176, 189, 14, 223, 9, 126, 20],⟨areaIndex (3,7,8),true,(159043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[177, 190, 15, 224, 8, 5],⟨areaIndex (4,8,9),true,(66957/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[177, 208, 216, 3, 148, 12, 199],⟨areaIndex (4,7,8),true,(101473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 129, 206, 209, 239, 238, 237],⟨areaIndex (0,1,7),true,(13859/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 130, 207, 210, 235, 234],⟨areaIndex (0,2,7),true,(31087/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(31087/250000)⟩, ⟨areaIndex (0,1,7),true,(13859/125000)⟩, ⟨areaIndex (4,7,8),true,(101473/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(66957/500000)⟩, ⟨areaIndex (3,7,8),true,(159043/1000000)⟩, ⟨areaIndex (2,7,8),true,(13913/125000)⟩,
   ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (2,3,4),false,(77691/125000)⟩, ⟨areaIndex (0,2,5),true,(301289/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(319771/1000000)⟩, ⟨areaIndex (3,5,9),true,(380003/1000000)⟩, ⟨areaIndex (2,4,5),true,(47309/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 131, 208, 211, 31, 11],⟨areaIndex (2,5,7),true,(32601/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 132, 209, 212, 140, 204],⟨areaIndex (3,5,7),false,(310827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[173, 18, 206, 210, 10, 15, 30],⟨areaIndex (0,5,7),true,(84283/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 192, 7, 202, 34, 2],⟨areaIndex (2,5,8),true,(65369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[2, 193, 8, 203, 216, 211, 209],⟨areaIndex (2,6,8),true,(4833/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[173, 192, 8, 199, 18, 33],⟨areaIndex (0,5,8),true,(14437/125000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 195],⟨areaIndex (2,3,5),true,(355577/500000)⟩⟩, .regular ⟨.polynomial 30,[240, 232, 2],⟨areaIndex (0,2,8),true,(12273/40000)⟩⟩,
   .regular ⟨.polynomial 31,[236, 2, 202],⟨areaIndex (0,4,5),true,(37687/125000)⟩⟩, .regular ⟨.polynomial 32,[6, 233, 197],⟨areaIndex (0,5,9),true,(130783/250000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 229, 221],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 36,[26, 7, 205],⟨areaIndex (2,4,5),true,(23661/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(23661/62500)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,5,9),true,(130783/250000)⟩,
   ⟨areaIndex (0,4,5),true,(37687/125000)⟩, ⟨areaIndex (0,2,8),true,(12273/40000)⟩, ⟨areaIndex (2,3,5),true,(355577/500000)⟩,
   ⟨areaIndex (0,5,8),true,(14437/125000)⟩, ⟨areaIndex (2,6,8),true,(4833/40000)⟩, ⟨areaIndex (2,5,8),true,(65369/500000)⟩,
   ⟨areaIndex (0,5,7),true,(84283/250000)⟩, ⟨areaIndex (3,5,7),false,(310827/500000)⟩, ⟨areaIndex (2,5,7),true,(32601/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 37,[211, 16, 201],⟨areaIndex (3,5,7),true,(345043/1000000)⟩⟩, .regular ⟨.polynomial 39,[207, 15, 202],⟨areaIndex (4,5,7),true,(287473/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[208, 17, 201],⟨areaIndex (4,5,9),true,(159957/500000)⟩⟩, .regular ⟨.polynomial 4,[8, 223, 226, 3, 22],⟨areaIndex (2,5,7),true,(163057/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[251, 2, 7, 224, 103],⟨areaIndex (0,4,7),true,(115471/500000)⟩⟩, .regular ⟨.polynomial 7,[245, 2, 29, 211, 198],⟨areaIndex (4,8,9),true,(6697/50000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 205, 8, 212, 186],⟨areaIndex (0,5,8),true,(5799/50000)⟩⟩, .regular ⟨.polynomial 43,[12, 208, 3, 218, 17],⟨areaIndex (2,5,8),true,(65391/500000)⟩⟩,
   .regular ⟨.polynomial 11,[219, 32, 207, 251, 30, 248, 201],⟨areaIndex (3,8,9),true,(97173/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 231, 209, 134, 6, 232, 160],⟨areaIndex (4,7,9),true,(9523/100000)⟩⟩,
   .regular ⟨.polynomial 14,[257, 221, 250, 15, 14, 225, 205],⟨areaIndex (2,4,8),true,(30973/200000)⟩⟩, .regular ⟨.polynomial 48,[263, 211, 242, 13, 24, 33, 199],⟨areaIndex (0,3,7),true,(112037/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(112037/1000000)⟩, ⟨areaIndex (2,4,8),true,(30973/200000)⟩, ⟨areaIndex (4,7,9),true,(9523/100000)⟩,
   ⟨areaIndex (3,8,9),true,(97173/500000)⟩, ⟨areaIndex (2,5,8),true,(65391/500000)⟩, ⟨areaIndex (0,5,8),true,(5799/50000)⟩,
   ⟨areaIndex (4,8,9),true,(6697/50000)⟩, ⟨areaIndex (0,4,7),true,(115471/500000)⟩, ⟨areaIndex (2,5,7),true,(163057/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(159957/500000)⟩, ⟨areaIndex (4,5,7),true,(287473/1000000)⟩, ⟨areaIndex (3,5,7),true,(345043/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 49,[252, 5, 218],⟨areaIndex (0,4,5),true,(15099/50000)⟩⟩, .regular ⟨.polynomial 19,[8, 249, 3],⟨areaIndex (0,4,9),true,(104793/250000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 6, 220],⟨areaIndex (2,4,5),true,(378647/1000000)⟩⟩, .regular ⟨.polynomial 24,[226, 6, 214],⟨areaIndex (3,5,9),true,(190173/500000)⟩⟩,
   .regular ⟨.polynomial 25,[222, 10, 215],⟨areaIndex (4,5,9),true,(15997/50000)⟩⟩, .regular ⟨.polynomial 50,[4],⟨areaIndex (0,2,5),true,(15099/50000)⟩⟩,
   .regular ⟨.polynomial 51,[3],⟨areaIndex (2,3,4),false,(621353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[213, 227, 255, 7, 272, 20, 253],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[213, 226, 13, 260, 32, 240, 16],⟨areaIndex (2,7,8),true,(13923/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[214, 227, 14, 261, 9, 164, 20],⟨areaIndex (3,7,8),true,(159553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[215, 228, 15, 262, 8, 5],⟨areaIndex (4,8,9),true,(26799/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[215, 246, 254, 3, 186, 12, 237],⟨areaIndex (4,7,8),true,(101477/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(101477/1000000)⟩, ⟨areaIndex (4,8,9),true,(26799/200000)⟩, ⟨areaIndex (3,7,8),true,(159553/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(13923/125000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (2,3,4),false,(621353/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(15099/50000)⟩, ⟨areaIndex (4,5,9),true,(15997/50000)⟩, ⟨areaIndex (3,5,9),true,(190173/500000)⟩,
   ⟨areaIndex (2,4,5),true,(378647/1000000)⟩, ⟨areaIndex (0,4,9),true,(104793/250000)⟩, ⟨areaIndex (0,4,5),true,(15099/50000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 167, 244, 247, 277, 276, 275],⟨areaIndex (0,1,7),true,(110877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 168, 245, 248, 30, 10],⟨areaIndex (2,5,7),true,(81557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 169, 246, 249, 177, 241],⟨areaIndex (3,5,7),false,(621573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[210, 17, 243, 247, 9, 14, 29],⟨areaIndex (0,5,7),true,(1057/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 229, 6, 239, 33, 2],⟨areaIndex (2,5,8),true,(16351/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[2, 230, 7, 240, 253, 248, 246],⟨areaIndex (2,6,8),true,(120829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[210, 229, 7, 236, 17, 32],⟨areaIndex (0,5,8),true,(7253/62500)⟩⟩, .regular ⟨.polynomial 29,[10, 232],⟨areaIndex (2,3,5),true,(355617/500000)⟩⟩,
   .regular ⟨.polynomial 30,[277, 269, 2],⟨areaIndex (0,2,8),true,(306829/1000000)⟩⟩, .regular ⟨.polynomial 31,[273, 2, 239],⟨areaIndex (0,4,5),true,(9439/31250)⟩⟩,
   .regular ⟨.polynomial 32,[6, 270, 234],⟨areaIndex (0,5,9),true,(6553/12500)⟩⟩, .regular ⟨.polynomial 33,[15, 266, 258],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,5,9),true,(6553/12500)⟩, ⟨areaIndex (0,4,5),true,(9439/31250)⟩,
   ⟨areaIndex (0,2,8),true,(306829/1000000)⟩, ⟨areaIndex (2,3,5),true,(355617/500000)⟩, ⟨areaIndex (0,5,8),true,(7253/62500)⟩,
   ⟨areaIndex (2,6,8),true,(120829/1000000)⟩, ⟨areaIndex (2,5,8),true,(16351/125000)⟩, ⟨areaIndex (0,5,7),true,(1057/3125)⟩,
   ⟨areaIndex (3,5,7),false,(621573/1000000)⟩, ⟨areaIndex (2,5,7),true,(81557/500000)⟩, ⟨areaIndex (0,1,7),true,(110877/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[25, 7, 242],⟨areaIndex (2,4,5),true,(378673/1000000)⟩⟩, .regular ⟨.polynomial 37,[248, 15, 238],⟨areaIndex (3,5,7),true,(345553/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[244, 14, 239],⟨areaIndex (4,5,7),true,(287477/1000000)⟩⟩, .regular ⟨.polynomial 40,[245, 16, 238],⟨areaIndex (4,5,9),true,(63999/200000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 260, 263, 3, 21],⟨areaIndex (2,5,7),true,(16313/100000)⟩⟩, .regular ⟨.polynomial 6,[288, 2, 7, 261, 140],⟨areaIndex (0,4,7),true,(11551/50000)⟩⟩,
   .regular ⟨.polynomial 7,[282, 2, 28, 248, 235],⟨areaIndex (4,8,9),true,(26801/200000)⟩⟩, .regular ⟨.polynomial 42,[9, 242, 8, 249, 223],⟨areaIndex (0,5,8),true,(58107/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 245, 3, 255, 17],⟨areaIndex (2,5,8),true,(65411/500000)⟩⟩, .regular ⟨.polynomial 11,[256, 31, 244, 288, 29, 285, 238],⟨areaIndex (3,8,9),true,(194459/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 268, 246, 171, 6, 269, 197],⟨areaIndex (4,7,9),true,(47619/500000)⟩⟩, .regular ⟨.polynomial 14,[294, 258, 287, 15, 14, 262, 242],⟨areaIndex (2,4,8),true,(77437/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(77437/500000)⟩, ⟨areaIndex (4,7,9),true,(47619/500000)⟩, ⟨areaIndex (3,8,9),true,(194459/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(65411/500000)⟩, ⟨areaIndex (0,5,8),true,(58107/500000)⟩, ⟨areaIndex (4,8,9),true,(26801/200000)⟩,
   ⟨areaIndex (0,4,7),true,(11551/50000)⟩, ⟨areaIndex (2,5,7),true,(16313/100000)⟩, ⟨areaIndex (4,5,9),true,(63999/200000)⟩,
   ⟨areaIndex (4,5,7),true,(287477/1000000)⟩, ⟨areaIndex (3,5,7),true,(345553/1000000)⟩, ⟨areaIndex (2,4,5),true,(378673/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 48,[300, 248, 279, 13, 23, 32, 236],⟨areaIndex (0,3,7),true,(112187/1000000)⟩⟩, .regular ⟨.polynomial 49,[289, 5, 255],⟨areaIndex (0,4,5),true,(151107/500000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 286, 3],⟨areaIndex (0,4,9),true,(209629/500000)⟩⟩, .regular ⟨.polynomial 22,[3, 6, 257],⟨areaIndex (2,4,5),true,(47337/125000)⟩⟩,
   .regular ⟨.polynomial 24,[263, 6, 251],⟨areaIndex (3,5,9),true,(380459/1000000)⟩⟩, .regular ⟨.polynomial 25,[259, 10, 252],⟨areaIndex (4,5,9),true,(64001/200000)⟩⟩,
   .regular ⟨.polynomial 50,[4],⟨areaIndex (0,2,5),true,(151107/500000)⟩⟩, .regular ⟨.polynomial 51,[3],⟨areaIndex (2,3,4),false,(77663/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[250, 264, 292, 7, 309, 20, 290],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[250, 263, 13, 297, 8, 200, 19],⟨areaIndex (3,7,8),true,(31949/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[251, 264, 14, 298, 7, 4],⟨areaIndex (4,8,9),true,(134023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[251, 282, 290, 2, 222, 11, 273],⟨areaIndex (4,7,8),true,(50739/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(50739/500000)⟩, ⟨areaIndex (4,8,9),true,(134023/1000000)⟩, ⟨areaIndex (3,7,8),true,(31949/200000)⟩,
   ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (2,3,4),false,(77663/125000)⟩, ⟨areaIndex (0,2,5),true,(151107/500000)⟩,
   ⟨areaIndex (4,5,9),true,(64001/200000)⟩, ⟨areaIndex (3,5,9),true,(380459/1000000)⟩, ⟨areaIndex (2,4,5),true,(47337/125000)⟩,
   ⟨areaIndex (0,4,9),true,(209629/500000)⟩, ⟨areaIndex (0,4,5),true,(151107/500000)⟩, ⟨areaIndex (0,3,7),true,(112187/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 203, 280, 283, 313, 312, 311],⟨areaIndex (0,1,7),true,(110879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[244, 14, 277, 281, 6, 11, 26],⟨areaIndex (0,5,7),true,(338617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[242, 261, 3, 268, 12, 27],⟨areaIndex (0,5,8),true,(116237/1000000)⟩⟩, .regular ⟨.polynomial 31,[303, 0, 269],⟨areaIndex (0,4,5),true,(302237/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 300, 264],⟨areaIndex (0,5,9),true,(524617/1000000)⟩⟩, .regular ⟨.polynomial 37,[276, 7, 266],⟨areaIndex (3,5,7),true,(69149/200000)⟩⟩,
   .regular ⟨.polynomial 39,[272, 6, 267],⟨areaIndex (4,5,7),true,(143739/500000)⟩⟩, .regular ⟨.polynomial 40,[273, 8, 266],⟨areaIndex (4,5,9),true,(320023/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[315, 1, 4, 288, 167],⟨areaIndex (0,4,7),true,(231047/1000000)⟩⟩, .regular ⟨.polynomial 7,[309, 1, 18, 275, 262],⟨areaIndex (4,8,9),true,(67013/500000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 269, 5, 276, 250],⟨areaIndex (0,5,8),true,(116293/1000000)⟩⟩, .regular ⟨.polynomial 11,[282, 20, 270, 314, 18, 311, 264],⟨areaIndex (3,8,9),true,(38899/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(38899/200000)⟩, ⟨areaIndex (0,5,8),true,(116293/1000000)⟩, ⟨areaIndex (4,8,9),true,(67013/500000)⟩,
   ⟨areaIndex (0,4,7),true,(231047/1000000)⟩, ⟨areaIndex (4,5,9),true,(320023/1000000)⟩, ⟨areaIndex (4,5,7),true,(143739/500000)⟩,
   ⟨areaIndex (3,5,7),true,(69149/200000)⟩, ⟨areaIndex (0,5,9),true,(524617/1000000)⟩, ⟨areaIndex (0,4,5),true,(302237/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(116237/1000000)⟩, ⟨areaIndex (0,5,7),true,(338617/1000000)⟩, ⟨areaIndex (0,1,7),true,(110879/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 47,[5, 294, 272, 197, 4, 295, 223],⟨areaIndex (4,7,9),true,(95241/1000000)⟩⟩, .regular ⟨.polynomial 48,[325, 273, 304, 8, 12, 20, 261],⟨areaIndex (0,3,7),true,(56119/500000)⟩⟩,
   .regular ⟨.polynomial 49,[314, 3, 280],⟨areaIndex (0,4,5),true,(302293/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 311, 2],⟨areaIndex (0,4,9),true,(52411/125000)⟩⟩,
   .regular ⟨.polynomial 24,[287, 4, 275],⟨areaIndex (3,5,9),true,(76099/200000)⟩⟩, .regular ⟨.polynomial 25,[283, 7, 276],⟨areaIndex (4,5,9),true,(160013/500000)⟩⟩,
   .regular ⟨.polynomial 50,[3],⟨areaIndex (0,2,5),true,(302293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[272, 285, 8, 319, 5, 222, 13],⟨areaIndex (3,7,8),true,(159813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[273, 286, 9, 320, 4, 2],⟨areaIndex (4,8,9),true,(8377/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[264, 8, 297, 301, 2, 6, 16],⟨areaIndex (0,5,7),true,(67749/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[262, 281, 1, 288, 7, 17],⟨areaIndex (0,5,8),true,(116301/1000000)⟩⟩, .regular ⟨.polynomial 31,[323, 0, 289],⟨areaIndex (0,4,5),true,(302301/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(302301/1000000)⟩, ⟨areaIndex (0,5,8),true,(116301/1000000)⟩, ⟨areaIndex (0,5,7),true,(67749/200000)⟩,
   ⟨areaIndex (4,8,9),true,(8377/62500)⟩, ⟨areaIndex (3,7,8),true,(159813/1000000)⟩, ⟨areaIndex (0,2,5),true,(302293/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(160013/500000)⟩, ⟨areaIndex (3,5,9),true,(76099/200000)⟩, ⟨areaIndex (0,4,9),true,(52411/125000)⟩,
   ⟨areaIndex (0,4,5),true,(302293/1000000)⟩, ⟨areaIndex (0,3,7),true,(56119/500000)⟩, ⟨areaIndex (4,7,9),true,(95241/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 32,[2, 320, 284],⟨areaIndex (0,5,9),true,(104949/200000)⟩⟩, .regular ⟨.polynomial 37,[296, 5, 286],⟨areaIndex (3,5,7),true,(345813/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[292, 5, 285],⟨areaIndex (4,5,9),true,(10001/31250)⟩⟩, .regular ⟨.polynomial 6,[334, 20, 3, 307, 186],⟨areaIndex (0,4,7),true,(46211/200000)⟩⟩,
   .regular ⟨.polynomial 7,[328, 1, 12, 294, 281],⟨areaIndex (4,8,9),true,(134033/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 288, 4, 295, 269],⟨areaIndex (0,5,8),true,(727/6250)⟩⟩,
   .regular ⟨.polynomial 11,[301, 14, 289, 333, 13, 330, 283],⟨areaIndex (3,8,9),true,(194507/1000000)⟩⟩, .regular ⟨.polynomial 47,[24, 313, 291, 216, 4, 314, 242],⟨areaIndex (4,7,9),true,(47621/500000)⟩⟩,
   .regular ⟨.polynomial 48,[344, 292, 323, 7, 31, 15, 280],⟨areaIndex (0,3,7),true,(56127/500000)⟩⟩, .regular ⟨.polynomial 49,[333, 3, 299],⟨areaIndex (0,4,5),true,(3779/12500)⟩⟩,
   .regular ⟨.polynomial 19,[6, 330, 2],⟨areaIndex (0,4,9),true,(419297/1000000)⟩⟩, .regular ⟨.polynomial 24,[306, 4, 294],⟨areaIndex (3,5,9),true,(380507/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(380507/1000000)⟩, ⟨areaIndex (0,4,9),true,(419297/1000000)⟩, ⟨areaIndex (0,4,5),true,(3779/12500)⟩,
   ⟨areaIndex (0,3,7),true,(56127/500000)⟩, ⟨areaIndex (4,7,9),true,(47621/500000)⟩, ⟨areaIndex (3,8,9),true,(194507/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(727/6250)⟩, ⟨areaIndex (4,8,9),true,(134033/1000000)⟩, ⟨areaIndex (0,4,7),true,(46211/200000)⟩,
   ⟨areaIndex (4,5,9),true,(10001/31250)⟩, ⟨areaIndex (3,5,7),true,(345813/1000000)⟩, ⟨areaIndex (0,5,9),true,(104949/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 25,[302, 7, 295],⟨areaIndex (4,5,9),true,(320033/1000000)⟩⟩, .regular ⟨.polynomial 50,[3],⟨areaIndex (0,2,5),true,(3779/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[291, 304, 8, 338, 5, 241, 12],⟨areaIndex (3,7,8),true,(39959/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[292, 305, 9, 339, 4, 2],⟨areaIndex (4,8,9),true,(26807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[283, 8, 316, 320, 2, 6, 15],⟨areaIndex (0,5,7),true,(338789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[281, 300, 1, 307, 7, 16],⟨areaIndex (0,5,8),true,(116323/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[342, 0, 308],⟨areaIndex (0,4,5),true,(302323/1000000)⟩⟩, .regular ⟨.polynomial 32,[2, 339, 303],⟨areaIndex (0,5,9),true,(524789/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[315, 5, 305],⟨areaIndex (3,5,7),true,(86459/250000)⟩⟩, .regular ⟨.polynomial 40,[311, 5, 304],⟨areaIndex (4,5,9),true,(64007/200000)⟩⟩,
   .regular ⟨.polynomial 6,[353, 39, 3, 326, 205],⟨areaIndex (0,4,7),true,(115529/500000)⟩⟩, .regular ⟨.polynomial 42,[4, 306, 3, 313, 287],⟨areaIndex (0,5,8),true,(11633/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(11633/100000)⟩, ⟨areaIndex (0,4,7),true,(115529/500000)⟩, ⟨areaIndex (4,5,9),true,(64007/200000)⟩,
   ⟨areaIndex (3,5,7),true,(86459/250000)⟩, ⟨areaIndex (0,5,9),true,(524789/1000000)⟩, ⟨areaIndex (0,4,5),true,(302323/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(116323/1000000)⟩, ⟨areaIndex (0,5,7),true,(338789/1000000)⟩, ⟨areaIndex (4,8,9),true,(26807/200000)⟩,
   ⟨areaIndex (3,7,8),true,(39959/250000)⟩, ⟨areaIndex (0,2,5),true,(3779/12500)⟩, ⟨areaIndex (4,5,9),true,(320033/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 11,[319, 13, 307, 351, 12, 348, 301],⟨areaIndex (3,8,9),true,(194511/1000000)⟩⟩, .regular ⟨.polynomial 47,[42, 331, 309, 234, 3, 332, 260],⟨areaIndex (4,7,9),true,(95243/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[362, 310, 341, 6, 49, 14, 298],⟨areaIndex (0,3,7),true,(5613/50000)⟩⟩, .regular ⟨.polynomial 49,[351, 3, 317],⟨areaIndex (0,4,5),true,(30233/100000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 348, 2],⟨areaIndex (0,4,9),true,(419301/1000000)⟩⟩, .regular ⟨.polynomial 24,[324, 4, 312],⟨areaIndex (3,5,9),true,(380511/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[2],⟨areaIndex (0,2,5),true,(30233/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[308, 321, 7, 355, 4, 258, 10],⟨areaIndex (3,7,8),true,(31969/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[309, 322, 8, 356, 3, 10],⟨areaIndex (4,8,9),true,(33509/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[300, 7, 333, 337, 2, 5, 13],⟨areaIndex (0,5,7),true,(84701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[298, 317, 1, 324, 6, 14],⟨areaIndex (0,5,8),true,(116331/1000000)⟩⟩, .regular ⟨.polynomial 31,[359, 0, 325],⟨areaIndex (0,4,5),true,(302331/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(302331/1000000)⟩, ⟨areaIndex (0,5,8),true,(116331/1000000)⟩, ⟨areaIndex (0,5,7),true,(84701/250000)⟩,
   ⟨areaIndex (4,8,9),true,(33509/250000)⟩, ⟨areaIndex (3,7,8),true,(31969/200000)⟩, ⟨areaIndex (0,2,5),true,(30233/100000)⟩,
   ⟨areaIndex (3,5,9),true,(380511/1000000)⟩, ⟨areaIndex (0,4,9),true,(419301/1000000)⟩, ⟨areaIndex (0,4,5),true,(30233/100000)⟩,
   ⟨areaIndex (0,3,7),true,(5613/50000)⟩, ⟨areaIndex (4,7,9),true,(95243/1000000)⟩, ⟨areaIndex (3,8,9),true,(194511/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 32,[2, 356, 320],⟨areaIndex (0,5,9),true,(131201/250000)⟩⟩, .regular ⟨.polynomial 37,[332, 5, 322],⟨areaIndex (3,5,7),true,(69169/200000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 321, 1, 328, 302],⟨areaIndex (0,5,8),true,(116333/1000000)⟩⟩, .regular ⟨.polynomial 11,[334, 10, 322, 366, 9, 363, 316],⟨areaIndex (3,8,9),true,(12157/62500)⟩⟩,
   .regular ⟨.polynomial 49,[364, 1, 330],⟨areaIndex (0,4,5),true,(302333/1000000)⟩⟩, .regular ⟨.polynomial 24,[336, 1, 324],⟨areaIndex (3,5,9),true,(11891/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(11891/31250)⟩, ⟨areaIndex (0,4,5),true,(302333/1000000)⟩, ⟨areaIndex (3,8,9),true,(12157/62500)⟩,
   ⟨areaIndex (0,5,8),true,(116333/1000000)⟩, ⟨areaIndex (3,5,7),true,(69169/200000)⟩, ⟨areaIndex (0,5,9),true,(131201/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(302333/1000000)⟩, ⟨areaIndex (0,5,8),true,(116333/1000000)⟩, ⟨areaIndex (0,5,9),true,(131201/250000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(69169/200000)⟩,
   ⟨areaIndex (3,5,9),true,(11891/31250)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpStage1
