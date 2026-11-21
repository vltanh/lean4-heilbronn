module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(225179/500000)), ((21139/200000),(201211/500000)), ((582843/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((1165687/2000000),(74209/100000)), ((133901/200000),(1)), ((21133/200000),(4173/6250)), ((119863/1000000),(774649/1000000)), ((675843/1000000),(171677/200000)), ((212863/1000000),(291673/500000)), ((207237/1000000),(750337/2000000)), ((553623/1000000),(874679/1000000)), ((864753/1000000),(1)), ((119863/1000000),(578563/1000000))]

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
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) false,
   Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(754368394609/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(834313880137/2000000000000)⟩, ⟨areaIndex (2,4,5),false,(157637951213/200000000000)⟩,
   ⟨areaIndex (2,3,5),false,(945795601/1000000000)⟩, ⟨areaIndex (2,3,4),false,(834313393939/2000000000000)⟩, ⟨areaIndex (1,8,9),false,(770058674349/1000000000000)⟩,
   ⟨areaIndex (1,5,9),false,(191091243257/200000000000)⟩, ⟨areaIndex (1,5,8),false,(72384539381/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(65314086633/100000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(426461542217/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(245702218849/2000000000000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(415349553623/2000000000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(233137333901/400000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(314346832107/2000000000000)⟩,
   ⟨areaIndex (1,5,7),true,(268717480791/1000000000000)⟩, ⟨areaIndex (1,3,8),true,(50139070503/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(80496717329/125000000000)⟩, ⟨areaIndex (1,3,4),true,(72374781/250000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(148108965921/1000000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(10538626911/50000000000)⟩,
   ⟨areaIndex (0,2,4),true,(1165686119863/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(201620050457/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(325774901311/2000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (754368394609/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (834313880137/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (157637951213/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (945795601/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (834313393939/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (770058674349/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191091243257/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (72384539381/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (65314086633/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (426461542217/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (245702218849/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (415349553623/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (233137333901/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,7,8) true true
      [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9])] (314346832107/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (268717480791/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (50139070503/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (80496717329/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (72374781/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (148108965921/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (10538626911/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1165686119863/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (201620050457/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (325774901311/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,8,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,4,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (4,5,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 0 5 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 1 7 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 3 7 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 7 0 1 2 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 8 2 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 9 2 3 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 6 8 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 9 0 3 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 9 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,6,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,6,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,3,6) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,5,6) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 4 3 5 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 0 3 4 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 3 5 0 1 4 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 5 9 0 1 3 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,4,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (4,5,6,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 0 8 2 3 4 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 4 3 5 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[52, 50, 15],⟨areaIndex (0,5,9),true,(83527/250000)⟩⟩, .regular ⟨.polynomial 1,[43, 41, 16],⟨areaIndex (1,5,9),true,(454717/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 42, 15],⟨areaIndex (1,8,9),true,(343173/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 39, 36],⟨areaIndex (3,4,7),false,(231157/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 37, 33],⟨areaIndex (4,7,9),false,(231157/1000000)⟩⟩, .regular ⟨.polynomial 5,[25, 23, 19],⟨areaIndex (4,5,9),true,(308851/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 45, 63, 55, 18],⟨areaIndex (1,2,4),true,(8843/40000)⟩⟩, .regular ⟨.polynomial 7,[65, 40, 64, 43, 11],⟨areaIndex (0,2,7),true,(43967/200000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 41, 1, 44, 12],⟨areaIndex (1,2,7),true,(22297/200000)⟩⟩, .regular ⟨.polynomial 9,[48, 40, 46, 43, 12],⟨areaIndex (2,4,6),true,(99683/500000)⟩⟩,
   .regular ⟨.polynomial 10,[48, 43, 46, 44, 14],⟨areaIndex (2,5,7),true,(17791/62500)⟩⟩, .regular ⟨.polynomial 11,[48, 44, 47, 1, 15],⟨areaIndex (2,6,7),true,(21329/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(21329/200000)⟩, ⟨areaIndex (2,5,7),true,(17791/62500)⟩, ⟨areaIndex (2,4,6),true,(99683/500000)⟩,
   ⟨areaIndex (1,2,7),true,(22297/200000)⟩, ⟨areaIndex (0,2,7),true,(43967/200000)⟩, ⟨areaIndex (1,2,4),true,(8843/40000)⟩,
   ⟨areaIndex (4,5,9),true,(308851/1000000)⟩, ⟨areaIndex (4,7,9),false,(231157/1000000)⟩, ⟨areaIndex (3,4,7),false,(231157/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(343173/1000000)⟩, ⟨areaIndex (1,5,9),true,(454717/1000000)⟩, ⟨areaIndex (0,5,9),true,(83527/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 26, 10, 36, 19],⟨areaIndex (3,5,9),true,(3529/12500)⟩⟩, .regular ⟨.polynomial 13,[56, 27, 10, 37, 20],⟨areaIndex (3,8,9),true,(763/5000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 71, 64, 48, 13, 47, 15],⟨areaIndex (0,5,7),true,(8359/25000)⟩⟩, .regular ⟨.polynomial 15,[28, 8, 12, 48, 55, 47, 16],⟨areaIndex (1,7,8),true,(17209/100000)⟩⟩,
   .regular ⟨.polynomial 16,[29, 55, 2, 49, 38, 48, 17],⟨areaIndex (3,7,8),true,(71259/500000)⟩⟩, .regular ⟨.polynomial 17,[79, 44, 74, 61, 77, 53, 25],⟨areaIndex (0,3,7),true,(100533/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 34, 51, 42, 54, 38, 14],⟨areaIndex (2,5,8),true,(4677/25000)⟩⟩, .regular ⟨.polynomial 19,[58, 34, 52, 6, 55, 13, 19],⟨areaIndex (3,4,7),true,(26819/250000)⟩⟩,
   .regular ⟨.polynomial 20,[59, 37, 48, 50, 58, 39, 22],⟨areaIndex (3,6,8),true,(125779/1000000)⟩⟩, .regular ⟨.polynomial 21,[77, 34, 47, 71, 75, 43, 16],⟨areaIndex (0,3,8),true,(159631/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[61, 37, 50, 51, 56, 44, 25],⟨areaIndex (4,7,9),true,(93889/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 5, 59],⟨areaIndex (0,2,3),true,(51671/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(51671/125000)⟩, ⟨areaIndex (4,7,9),true,(93889/1000000)⟩, ⟨areaIndex (0,3,8),true,(159631/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(125779/1000000)⟩, ⟨areaIndex (3,4,7),true,(26819/250000)⟩, ⟨areaIndex (2,5,8),true,(4677/25000)⟩,
   ⟨areaIndex (0,3,7),true,(100533/1000000)⟩, ⟨areaIndex (3,7,8),true,(71259/500000)⟩, ⟨areaIndex (1,7,8),true,(17209/100000)⟩,
   ⟨areaIndex (0,5,7),true,(8359/25000)⟩, ⟨areaIndex (3,8,9),true,(763/5000)⟩, ⟨areaIndex (3,5,9),true,(3529/12500)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[2, 75, 48],⟨areaIndex (0,3,5),true,(345631/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 75, 40],⟨areaIndex (0,5,9),true,(13009/25000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 70, 62],⟨areaIndex (1,2,3),true,(59497/200000)⟩⟩, .regular ⟨.polynomial 27,[63, 60, 7],⟨areaIndex (2,3,4),true,(73319/250000)⟩⟩,
   .regular ⟨.polynomial 28,[64, 16, 51],⟨areaIndex (2,3,6),true,(58529/200000)⟩⟩, .regular ⟨.polynomial 29,[62, 58, 6],⟨areaIndex (2,4,9),true,(279889/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[54, 9, 47],⟨areaIndex (3,5,6),true,(311779/1000000)⟩⟩, .regular ⟨.polynomial 31,[55, 14, 47],⟨areaIndex (3,5,7),true,(164259/500000)⟩⟩,
   .regular ⟨.polynomial 32,[56, 18, 46],⟨areaIndex (3,5,9),true,(1693/5000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (1,2,5),true,(59497/200000)⟩⟩,
   .regular ⟨.polynomial 34,[89],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 35,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(59497/200000)⟩,
   ⟨areaIndex (3,5,9),true,(1693/5000)⟩, ⟨areaIndex (3,5,7),true,(164259/500000)⟩, ⟨areaIndex (3,5,6),true,(311779/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(279889/1000000)⟩, ⟨areaIndex (2,3,6),true,(58529/200000)⟩, ⟨areaIndex (2,3,4),true,(73319/250000)⟩,
   ⟨areaIndex (1,2,3),true,(59497/200000)⟩, ⟨areaIndex (0,5,9),true,(13009/25000)⟩, ⟨areaIndex (0,3,5),true,(345631/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[8],⟨areaIndex (2,4,5),false,(176681/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[47, 57, 88, 91, 29, 70, 26],⟨areaIndex (2,7,8),true,(138349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[43, 51, 78, 22, 84, 64, 63],⟨areaIndex (3,4,7),true,(116731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[43, 0, 72, 75, 101, 100, 99],⟨areaIndex (0,1,7),true,(5041/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[44, 1, 73, 76, 16, 97],⟨areaIndex (0,2,7),true,(222093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[45, 2, 74, 77, 12, 31],⟨areaIndex (2,6,7),true,(109687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[46, 3, 75, 78, 6, 70],⟨areaIndex (3,5,7),false,(240929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[47, 4, 76, 79, 74, 12, 64],⟨areaIndex (5,6,7),true,(4581/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[8, 12, 33, 80, 17, 10],⟨areaIndex (1,2,7),true,(61933/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[8, 65, 26, 77, 46, 45],⟨areaIndex (2,8,9),false,(113167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 66, 27, 78, 81, 71, 13],⟨areaIndex (3,8,9),true,(16517/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 60, 76, 9, 19, 73, 72],⟨areaIndex (3,4,7),true,(125917/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(125917/1000000)⟩, ⟨areaIndex (3,8,9),true,(16517/100000)⟩, ⟨areaIndex (2,8,9),false,(113167/200000)⟩,
   ⟨areaIndex (1,2,7),true,(61933/500000)⟩, ⟨areaIndex (5,6,7),true,(4581/25000)⟩, ⟨areaIndex (3,5,7),false,(240929/500000)⟩,
   ⟨areaIndex (2,6,7),true,(109687/1000000)⟩, ⟨areaIndex (0,2,7),true,(222093/1000000)⟩, ⟨areaIndex (0,1,7),true,(5041/40000)⟩,
   ⟨areaIndex (3,4,7),true,(116731/1000000)⟩, ⟨areaIndex (2,7,8),true,(138349/1000000)⟩, ⟨areaIndex (2,4,5),false,(176681/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 64, 31, 72, 109, 107, 8],⟨areaIndex (0,1,8),true,(28619/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[6, 65, 32, 73, 24, 34],⟨areaIndex (0,5,8),true,(3281/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[7, 66, 33, 74, 22, 13, 83],⟨areaIndex (2,4,8),false,(359373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[8, 67, 34, 75, 22, 82, 9],⟨areaIndex (2,6,8),true,(4211/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[9, 68, 35, 76, 21, 8],⟨areaIndex (5,6,8),true,(4777/50000)⟩⟩, .regular ⟨.polynomial 37,[15, 69],⟨areaIndex (2,3,5),true,(738199/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 36, 90],⟨areaIndex (0,2,3),true,(207813/500000)⟩⟩, .regular ⟨.polynomial 39,[33, 5, 79],⟨areaIndex (0,3,5),true,(383871/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 100, 92],⟨areaIndex (1,2,3),true,(154933/500000)⟩⟩, .regular ⟨.polynomial 3,[93, 90, 9],⟨areaIndex (2,3,4),true,(311917/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[94, 16, 81],⟨areaIndex (2,3,6),true,(295687/1000000)⟩⟩, .regular ⟨.polynomial 42,[83, 38, 6],⟨areaIndex (3,5,6),true,(314319/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(314319/1000000)⟩, ⟨areaIndex (2,3,6),true,(295687/1000000)⟩, ⟨areaIndex (2,3,4),true,(311917/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(154933/500000)⟩, ⟨areaIndex (0,3,5),true,(383871/1000000)⟩, ⟨areaIndex (0,2,3),true,(207813/500000)⟩,
   ⟨areaIndex (2,3,5),true,(738199/1000000)⟩, ⟨areaIndex (5,6,8),true,(4777/50000)⟩, ⟨areaIndex (2,6,8),true,(4211/31250)⟩,
   ⟨areaIndex (2,4,8),false,(359373/1000000)⟩, ⟨areaIndex (0,5,8),true,(3281/25000)⟩, ⟨areaIndex (0,1,8),true,(28619/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 43,[84, 13, 74],⟨areaIndex (3,5,9),true,(35117/100000)⟩⟩, .regular ⟨.polynomial 7,[6, 94, 118, 97, 65],⟨areaIndex (0,2,7),true,(55649/250000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 96, 28, 4, 26],⟨areaIndex (1,2,4),true,(150713/500000)⟩⟩, .regular ⟨.polynomial 8,[6, 96, 0, 99, 67],⟨areaIndex (1,2,7),true,(3407/25000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 95, 5, 98, 28],⟨areaIndex (2,4,6),true,(27749/125000)⟩⟩, .regular ⟨.polynomial 10,[11, 98, 101, 99, 69],⟨areaIndex (2,5,7),true,(29451/100000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 99, 102, 1, 70],⟨areaIndex (2,6,7),true,(11541/100000)⟩⟩, .regular ⟨.polynomial 45,[124, 93, 121, 9, 16],⟨areaIndex (0,3,4),true,(231549/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 84, 53, 92, 25],⟨areaIndex (0,5,8),true,(6931/50000)⟩⟩, .regular ⟨.polynomial 47,[15, 85, 3, 93, 26],⟨areaIndex (2,5,8),true,(39863/200000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 86, 94, 26, 27],⟨areaIndex (5,6,8),true,(9603/100000)⟩⟩, .regular ⟨.polynomial 14,[86, 128, 121, 105, 45, 104, 72],⟨areaIndex (0,5,7),true,(375883/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(375883/1000000)⟩, ⟨areaIndex (5,6,8),true,(9603/100000)⟩, ⟨areaIndex (2,5,8),true,(39863/200000)⟩,
   ⟨areaIndex (0,5,8),true,(6931/50000)⟩, ⟨areaIndex (0,3,4),true,(231549/1000000)⟩, ⟨areaIndex (2,6,7),true,(11541/100000)⟩,
   ⟨areaIndex (2,5,7),true,(29451/100000)⟩, ⟨areaIndex (2,4,6),true,(27749/125000)⟩, ⟨areaIndex (1,2,7),true,(3407/25000)⟩,
   ⟨areaIndex (1,2,4),true,(150713/500000)⟩, ⟨areaIndex (0,2,7),true,(55649/250000)⟩, ⟨areaIndex (3,5,9),true,(35117/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[96, 42, 86, 14, 11, 104, 35],⟨areaIndex (3,8,9),true,(18107/100000)⟩⟩, .regular ⟨.polynomial 16,[86, 15, 0, 106, 95, 105, 74],⟨areaIndex (3,7,8),true,(156203/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 4, 100, 39, 128, 20, 37],⟨areaIndex (0,3,8),true,(199159/1000000)⟩⟩, .regular ⟨.polynomial 51,[135, 99, 129, 120, 26, 103, 86],⟨areaIndex (1,4,8),true,(97353/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 92, 109, 100, 112, 96, 72],⟨areaIndex (2,5,8),true,(200323/1000000)⟩⟩, .regular ⟨.polynomial 52,[138, 92, 121, 51, 37, 16, 83],⟨areaIndex (0,3,7),true,(113637/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 7, 106, 26, 24, 97, 41],⟨areaIndex (3,6,8),true,(157257/1000000)⟩⟩, .regular ⟨.polynomial 22,[21, 94, 107, 108, 113, 101, 43],⟨areaIndex (4,7,9),true,(633/6250)⟩⟩,
   .regular ⟨.polynomial 23,[18, 2, 116],⟨areaIndex (0,2,3),true,(429233/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 12, 105],⟨areaIndex (0,3,5),true,(430779/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[136, 13, 102],⟨areaIndex (0,4,5),true,(16231/50000)⟩⟩, .regular ⟨.polynomial 25,[11, 133, 98],⟨areaIndex (0,5,9),true,(561883/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(561883/1000000)⟩, ⟨areaIndex (0,4,5),true,(16231/50000)⟩, ⟨areaIndex (0,3,5),true,(430779/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(429233/1000000)⟩, ⟨areaIndex (4,7,9),true,(633/6250)⟩, ⟨areaIndex (3,6,8),true,(157257/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(113637/1000000)⟩, ⟨areaIndex (2,5,8),true,(200323/1000000)⟩, ⟨areaIndex (1,4,8),true,(97353/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(199159/1000000)⟩, ⟨areaIndex (3,7,8),true,(156203/1000000)⟩, ⟨areaIndex (3,8,9),true,(18107/100000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[120, 17, 107],⟨areaIndex (2,3,6),true,(30141/100000)⟩⟩, .regular ⟨.polynomial 29,[118, 114, 5],⟨areaIndex (2,4,9),true,(3591/12500)⟩⟩,
   .regular ⟨.polynomial 30,[110, 7, 15],⟨areaIndex (3,5,6),true,(346287/1000000)⟩⟩, .regular ⟨.polynomial 32,[111, 14, 101],⟨areaIndex (3,5,9),true,(36707/100000)⟩⟩,
   .regular ⟨.polynomial 54,[108, 107, 17],⟨areaIndex (4,5,6),true,(28203/100000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (0,2,5),true,(16231/50000)⟩⟩,
   .regular ⟨.polynomial 35,[36],⟨areaIndex (3,4,5),false,(261801/1000000)⟩⟩, .regular ⟨.polynomial 36,[33],⟨areaIndex (2,4,5),false,(688083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[102, 112, 23, 146, 30, 125, 26],⟨areaIndex (2,7,8),true,(28029/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[102, 129, 137, 29, 17, 125, 119],⟨areaIndex (4,7,8),true,(2179/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[98, 46, 127, 130, 13, 151],⟨areaIndex (0,2,7),true,(22563/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[99, 47, 128, 131, 10, 30],⟨areaIndex (2,6,7),true,(58343/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(58343/500000)⟩, ⟨areaIndex (0,2,7),true,(22563/100000)⟩, ⟨areaIndex (4,7,8),true,(2179/20000)⟩,
   ⟨areaIndex (2,7,8),true,(28029/200000)⟩, ⟨areaIndex (2,4,5),false,(688083/1000000)⟩, ⟨areaIndex (3,4,5),false,(261801/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(16231/50000)⟩, ⟨areaIndex (4,5,6),true,(28203/100000)⟩, ⟨areaIndex (3,5,9),true,(36707/100000)⟩,
   ⟨areaIndex (3,5,6),true,(346287/1000000)⟩, ⟨areaIndex (2,4,9),true,(3591/12500)⟩, ⟨areaIndex (2,3,6),true,(30141/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[100, 48, 129, 132, 4, 5],⟨areaIndex (4,5,7),false,(439649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[101, 49, 130, 133, 128, 10, 8],⟨areaIndex (5,6,7),true,(191609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[6, 118, 21, 130, 99, 98],⟨areaIndex (2,8,9),false,(554237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[100, 19, 128, 132, 9, 16, 15],⟨areaIndex (0,5,7),true,(188757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 113, 129, 7, 42, 126, 125],⟨areaIndex (3,4,7),true,(129733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[58, 117, 27, 125, 19, 1],⟨areaIndex (0,5,8),true,(78001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[59, 118, 28, 126, 17, 133, 6],⟨areaIndex (2,6,8),true,(27559/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[60, 119, 29, 127, 16, 5],⟨areaIndex (5,6,8),true,(20763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 120, 10, 124, 161, 14, 9],⟨areaIndex (0,2,8),true,(162861/500000)⟩⟩, .regular ⟨.polynomial 37,[12, 121],⟨areaIndex (2,3,5),true,(147999/200000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 28, 142],⟨areaIndex (0,2,3),true,(432267/1000000)⟩⟩, .regular ⟨.polynomial 39,[32, 5, 131],⟨areaIndex (0,3,5),true,(448161/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(448161/1000000)⟩, ⟨areaIndex (0,2,3),true,(432267/1000000)⟩, ⟨areaIndex (2,3,5),true,(147999/200000)⟩,
   ⟨areaIndex (0,2,8),true,(162861/500000)⟩, ⟨areaIndex (5,6,8),true,(20763/200000)⟩, ⟨areaIndex (2,6,8),true,(27559/200000)⟩,
   ⟨areaIndex (0,5,8),true,(78001/500000)⟩, ⟨areaIndex (3,4,7),true,(129733/1000000)⟩, ⟨areaIndex (0,5,7),true,(188757/500000)⟩,
   ⟨areaIndex (2,8,9),false,(554237/1000000)⟩, ⟨areaIndex (5,6,7),true,(191609/1000000)⟩, ⟨areaIndex (4,5,7),false,(439649/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 0,[8, 158, 123],⟨areaIndex (0,5,9),true,(281757/500000)⟩⟩, .regular ⟨.polynomial 3,[145, 142, 8],⟨areaIndex (2,3,4),true,(315733/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[146, 14, 133],⟨areaIndex (2,3,6),true,(151343/500000)⟩⟩, .regular ⟨.polynomial 42,[135, 32, 7],⟨areaIndex (3,5,6),true,(44259/125000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 145, 169, 148, 116],⟨areaIndex (0,2,7),true,(113153/500000)⟩⟩, .regular ⟨.polynomial 9,[3, 144, 2, 147, 77],⟨areaIndex (2,4,6),true,(226881/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 147, 150, 148, 118],⟨areaIndex (2,5,7),true,(29491/100000)⟩⟩, .regular ⟨.polynomial 11,[4, 148, 151, 1, 119],⟨areaIndex (2,6,7),true,(5903/50000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 132, 16, 140, 73],⟨areaIndex (0,5,8),true,(159357/1000000)⟩⟩, .regular ⟨.polynomial 48,[5, 133, 141, 19, 74],⟨areaIndex (5,6,8),true,(52659/500000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 1, 146, 13, 12, 172, 26],⟨areaIndex (0,3,8),true,(108581/500000)⟩⟩, .regular ⟨.polynomial 14,[134, 176, 169, 153, 10, 152, 120],⟨areaIndex (0,5,7),true,(385503/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(385503/1000000)⟩, ⟨areaIndex (0,3,8),true,(108581/500000)⟩, ⟨areaIndex (5,6,8),true,(52659/500000)⟩,
   ⟨areaIndex (0,5,8),true,(159357/1000000)⟩, ⟨areaIndex (2,6,7),true,(5903/50000)⟩, ⟨areaIndex (2,5,7),true,(29491/100000)⟩,
   ⟨areaIndex (2,4,6),true,(226881/1000000)⟩, ⟨areaIndex (0,2,7),true,(113153/500000)⟩, ⟨areaIndex (3,5,6),true,(44259/125000)⟩,
   ⟨areaIndex (2,3,6),true,(151343/500000)⟩, ⟨areaIndex (2,3,4),true,(315733/1000000)⟩, ⟨areaIndex (0,5,9),true,(281757/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 49,[144, 34, 134, 10, 32, 152, 28],⟨areaIndex (3,8,9),true,(192289/1000000)⟩⟩, .regular ⟨.polynomial 16,[134, 11, 0, 154, 143, 153, 122],⟨areaIndex (3,7,8),true,(31911/200000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 138, 155, 146, 158, 142, 118],⟨areaIndex (2,5,8),true,(201859/1000000)⟩⟩, .regular ⟨.polynomial 52,[184, 138, 167, 14, 83, 35, 129],⟨areaIndex (0,3,7),true,(23987/200000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 6, 152, 21, 18, 143, 32],⟨areaIndex (3,6,8),true,(83483/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 140, 153, 154, 159, 147, 89],⟨areaIndex (4,7,9),true,(12709/125000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 2, 162],⟨areaIndex (0,2,3),true,(439241/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 10, 151],⟨areaIndex (0,3,5),true,(469519/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[182, 11, 148],⟨areaIndex (0,4,5),true,(345357/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 179, 144],⟨areaIndex (0,5,9),true,(571503/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[166, 14, 153],⟨areaIndex (2,3,6),true,(15203/50000)⟩⟩, .regular ⟨.polynomial 29,[164, 160, 5],⟨areaIndex (2,4,9),true,(35959/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(35959/125000)⟩, ⟨areaIndex (2,3,6),true,(15203/50000)⟩, ⟨areaIndex (0,5,9),true,(571503/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(345357/1000000)⟩, ⟨areaIndex (0,3,5),true,(469519/1000000)⟩, ⟨areaIndex (0,2,3),true,(439241/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(12709/125000)⟩, ⟨areaIndex (3,6,8),true,(83483/500000)⟩, ⟨areaIndex (0,3,7),true,(23987/200000)⟩,
   ⟨areaIndex (2,5,8),true,(201859/1000000)⟩, ⟨areaIndex (3,7,8),true,(31911/200000)⟩, ⟨areaIndex (3,8,9),true,(192289/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[156, 7, 14],⟨areaIndex (3,5,6),true,(91321/250000)⟩⟩, .regular ⟨.polynomial 32,[157, 12, 147],⟨areaIndex (3,5,9),true,(378289/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[154, 153, 16],⟨areaIndex (4,5,6),true,(145659/500000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (0,2,5),true,(345357/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[30],⟨areaIndex (3,4,5),false,(52001/200000)⟩⟩, .regular ⟨.polynomial 36,[27],⟨areaIndex (2,4,5),false,(684267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[150, 174, 14, 25, 192, 170, 164],⟨areaIndex (4,7,8),true,(873/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[149, 159, 22, 193, 26, 172, 24],⟨areaIndex (2,7,8),true,(140731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[144, 39, 173, 176, 13, 197],⟨areaIndex (0,2,7),true,(227861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[145, 40, 174, 177, 10, 27],⟨areaIndex (2,6,7),true,(59183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[146, 41, 175, 178, 4, 5],⟨areaIndex (4,5,7),false,(218567/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[147, 42, 176, 179, 174, 10, 8],⟨areaIndex (5,6,7),true,(98957/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(98957/500000)⟩, ⟨areaIndex (4,5,7),false,(218567/500000)⟩, ⟨areaIndex (2,6,7),true,(59183/500000)⟩,
   ⟨areaIndex (0,2,7),true,(227861/1000000)⟩, ⟨areaIndex (2,7,8),true,(140731/1000000)⟩, ⟨areaIndex (4,7,8),true,(873/8000)⟩,
   ⟨areaIndex (2,4,5),false,(684267/1000000)⟩, ⟨areaIndex (3,4,5),false,(52001/200000)⟩, ⟨areaIndex (0,2,5),true,(345357/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(145659/500000)⟩, ⟨areaIndex (3,5,9),true,(378289/1000000)⟩, ⟨areaIndex (3,5,6),true,(91321/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[6, 164, 21, 176, 145, 144],⟨areaIndex (2,8,9),false,(138091/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[146, 19, 174, 178, 9, 16, 15],⟨areaIndex (0,5,7),true,(395773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 159, 175, 6, 36, 172, 171],⟨areaIndex (3,4,7),true,(261/2000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[104, 163, 25, 171, 19, 1],⟨areaIndex (0,5,8),true,(167003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[105, 164, 26, 172, 17, 179, 6],⟨areaIndex (2,6,8),true,(13863/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[106, 165, 27, 173, 16, 5],⟨areaIndex (5,6,8),true,(54349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 166, 11, 170, 207, 14, 9],⟨areaIndex (0,2,8),true,(166357/500000)⟩⟩, .regular ⟨.polynomial 37,[11, 167],⟨areaIndex (2,3,5),true,(740581/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 28, 188],⟨areaIndex (0,2,3),true,(110199/250000)⟩⟩, .regular ⟨.polynomial 39,[34, 5, 177],⟨areaIndex (0,3,5),true,(95433/200000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 204, 169],⟨areaIndex (0,5,9),true,(581773/1000000)⟩⟩, .regular ⟨.polynomial 3,[191, 188, 8],⟨areaIndex (2,3,4),true,(633/2000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(633/2000)⟩, ⟨areaIndex (0,5,9),true,(581773/1000000)⟩, ⟨areaIndex (0,3,5),true,(95433/200000)⟩,
   ⟨areaIndex (0,2,3),true,(110199/250000)⟩, ⟨areaIndex (2,3,5),true,(740581/1000000)⟩, ⟨areaIndex (0,2,8),true,(166357/500000)⟩,
   ⟨areaIndex (5,6,8),true,(54349/500000)⟩, ⟨areaIndex (2,6,8),true,(13863/100000)⟩, ⟨areaIndex (0,5,8),true,(167003/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(261/2000)⟩, ⟨areaIndex (0,5,7),true,(395773/1000000)⟩, ⟨areaIndex (2,8,9),false,(138091/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[192, 14, 179],⟨areaIndex (2,3,6),true,(152183/500000)⟩⟩, .regular ⟨.polynomial 42,[181, 32, 7],⟨areaIndex (3,5,6),true,(46083/125000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 191, 215, 194, 162],⟨areaIndex (0,2,7),true,(228207/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 190, 2, 193, 123],⟨areaIndex (2,4,6),true,(228039/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 193, 196, 194, 164],⟨areaIndex (2,5,7),true,(295041/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 194, 197, 1, 165],⟨areaIndex (2,6,7),true,(118693/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 178, 16, 186, 119],⟨areaIndex (0,5,8),true,(168479/1000000)⟩⟩, .regular ⟨.polynomial 48,[5, 179, 187, 19, 120],⟨areaIndex (5,6,8),true,(109351/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 1, 192, 13, 12, 218, 26],⟨areaIndex (0,3,8),true,(223801/1000000)⟩⟩, .regular ⟨.polynomial 49,[189, 33, 179, 9, 31, 197, 27],⟨areaIndex (3,8,9),true,(49231/250000)⟩⟩,
   .regular ⟨.polynomial 16,[179, 10, 0, 199, 188, 198, 167],⟨areaIndex (3,7,8),true,(4019/25000)⟩⟩, .regular ⟨.polynomial 18,[11, 183, 200, 191, 203, 187, 163],⟨areaIndex (2,5,8),true,(202167/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(202167/1000000)⟩, ⟨areaIndex (3,7,8),true,(4019/25000)⟩, ⟨areaIndex (3,8,9),true,(49231/250000)⟩,
   ⟨areaIndex (0,3,8),true,(223801/1000000)⟩, ⟨areaIndex (5,6,8),true,(109351/1000000)⟩, ⟨areaIndex (0,5,8),true,(168479/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(118693/1000000)⟩, ⟨areaIndex (2,5,7),true,(295041/1000000)⟩, ⟨areaIndex (2,4,6),true,(228039/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(228207/1000000)⟩, ⟨areaIndex (3,5,6),true,(46083/125000)⟩, ⟨areaIndex (2,3,6),true,(152183/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 52,[229, 183, 212, 13, 128, 34, 174],⟨areaIndex (0,3,7),true,(15399/125000)⟩⟩, .regular ⟨.polynomial 20,[13, 5, 197, 20, 17, 188, 31],⟨areaIndex (3,6,8),true,(85037/500000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 185, 198, 199, 204, 192, 134],⟨areaIndex (4,7,9),true,(407/4000)⟩⟩, .regular ⟨.polynomial 23,[12, 2, 207],⟨areaIndex (0,2,3),true,(444399/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 9, 196],⟨areaIndex (0,3,5),true,(3033/6250)⟩⟩, .regular ⟨.polynomial 53,[227, 10, 193],⟨areaIndex (0,4,5),true,(354479/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[210, 12, 197],⟨areaIndex (2,3,6),true,(304693/1000000)⟩⟩, .regular ⟨.polynomial 29,[208, 204, 4],⟨areaIndex (2,4,9),true,(1151/4000)⟩⟩,
   .regular ⟨.polynomial 30,[200, 6, 12],⟨areaIndex (3,5,6),true,(14897/40000)⟩⟩, .regular ⟨.polynomial 32,[201, 11, 191],⟨areaIndex (3,5,9),true,(95731/250000)⟩⟩,
   .regular ⟨.polynomial 54,[198, 197, 14],⟨areaIndex (4,5,6),true,(295351/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (0,2,5),true,(354479/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(354479/1000000)⟩, ⟨areaIndex (4,5,6),true,(295351/1000000)⟩, ⟨areaIndex (3,5,9),true,(95731/250000)⟩,
   ⟨areaIndex (3,5,6),true,(14897/40000)⟩, ⟨areaIndex (2,4,9),true,(1151/4000)⟩, ⟨areaIndex (2,3,6),true,(304693/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(354479/1000000)⟩, ⟨areaIndex (0,3,5),true,(3033/6250)⟩, ⟨areaIndex (0,2,3),true,(444399/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(407/4000)⟩, ⟨areaIndex (3,6,8),true,(85037/500000)⟩, ⟨areaIndex (0,3,7),true,(15399/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[28],⟨areaIndex (3,4,5),false,(259419/1000000)⟩⟩, .regular ⟨.polynomial 36,[25],⟨areaIndex (2,4,5),false,(1367/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[194, 218, 13, 23, 236, 214, 208],⟨areaIndex (4,7,8),true,(109563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[193, 203, 20, 237, 24, 216, 22],⟨areaIndex (2,7,8),true,(7051/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[188, 37, 217, 220, 12, 241],⟨areaIndex (0,2,7),true,(229011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[189, 38, 218, 221, 10, 25],⟨areaIndex (2,6,7),true,(59383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[190, 39, 219, 222, 4, 5],⟨areaIndex (4,5,7),false,(436579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[191, 40, 220, 223, 218, 10, 8],⟨areaIndex (5,6,7),true,(100203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[6, 208, 20, 220, 189, 188],⟨areaIndex (2,8,9),false,(110397/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[190, 18, 218, 222, 9, 15, 34],⟨areaIndex (0,5,7),true,(405151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 203, 219, 6, 34, 216, 215],⟨areaIndex (3,4,7),true,(26131/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[148, 207, 24, 215, 18, 1],⟨areaIndex (0,5,8),true,(34371/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(34371/200000)⟩, ⟨areaIndex (3,4,7),true,(26131/200000)⟩, ⟨areaIndex (0,5,7),true,(405151/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(110397/200000)⟩, ⟨areaIndex (5,6,7),true,(100203/500000)⟩, ⟨areaIndex (4,5,7),false,(436579/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(59383/500000)⟩, ⟨areaIndex (0,2,7),true,(229011/1000000)⟩, ⟨areaIndex (2,7,8),true,(7051/50000)⟩,
   ⟨areaIndex (4,7,8),true,(109563/1000000)⟩, ⟨areaIndex (2,4,5),false,(1367/2000)⟩, ⟨areaIndex (3,4,5),false,(259419/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[149, 208, 25, 216, 17, 223, 6],⟨areaIndex (2,6,8),true,(13883/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[150, 209, 26, 217, 16, 5],⟨areaIndex (5,6,8),true,(55279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 210, 11, 214, 251, 14, 9],⟨areaIndex (0,2,8),true,(335871/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 211],⟨areaIndex (2,3,5),true,(74087/100000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 27, 232],⟨areaIndex (0,2,3),true,(445203/1000000)⟩⟩, .regular ⟨.polynomial 39,[32, 5, 221],⟨areaIndex (0,3,5),true,(30541/62500)⟩⟩,
   .regular ⟨.polynomial 0,[8, 248, 213],⟨areaIndex (0,5,9),true,(591151/1000000)⟩⟩, .regular ⟨.polynomial 3,[235, 232, 8],⟨areaIndex (2,3,4),true,(63331/200000)⟩⟩,
   .regular ⟨.polynomial 41,[236, 14, 223],⟨areaIndex (2,3,6),true,(152383/500000)⟩⟩, .regular ⟨.polynomial 42,[225, 31, 7],⟨areaIndex (3,5,6),true,(5838/15625)⟩⟩,
   .regular ⟨.polynomial 7,[5, 235, 259, 238, 206],⟨areaIndex (0,2,7),true,(22919/100000)⟩⟩, .regular ⟨.polynomial 9,[3, 234, 2, 237, 167],⟨areaIndex (2,4,6),true,(28539/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(28539/125000)⟩, ⟨areaIndex (0,2,7),true,(22919/100000)⟩, ⟨areaIndex (3,5,6),true,(5838/15625)⟩,
   ⟨areaIndex (2,3,6),true,(152383/500000)⟩, ⟨areaIndex (2,3,4),true,(63331/200000)⟩, ⟨areaIndex (0,5,9),true,(591151/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(30541/62500)⟩, ⟨areaIndex (0,2,3),true,(445203/1000000)⟩, ⟨areaIndex (2,3,5),true,(74087/100000)⟩,
   ⟨areaIndex (0,2,8),true,(335871/1000000)⟩, ⟨areaIndex (5,6,8),true,(55279/500000)⟩, ⟨areaIndex (2,6,8),true,(13883/100000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 10,[8, 237, 240, 238, 208],⟨areaIndex (2,5,7),true,(59021/200000)⟩⟩, .regular ⟨.polynomial 11,[4, 238, 241, 1, 209],⟨areaIndex (2,6,7),true,(118843/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 222, 16, 230, 163],⟨areaIndex (0,5,8),true,(172507/1000000)⟩⟩, .regular ⟨.polynomial 48,[5, 223, 231, 19, 164],⟨areaIndex (5,6,8),true,(110791/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 1, 236, 13, 12, 262, 26],⟨areaIndex (0,3,8),true,(9057/40000)⟩⟩, .regular ⟨.polynomial 49,[233, 33, 223, 9, 31, 241, 27],⟨areaIndex (3,8,9),true,(39717/200000)⟩⟩,
   .regular ⟨.polynomial 16,[223, 10, 0, 243, 232, 242, 211],⟨areaIndex (3,7,8),true,(40291/250000)⟩⟩, .regular ⟨.polynomial 52,[272, 226, 255, 12, 171, 33, 217],⟨areaIndex (0,3,7),true,(31179/250000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 4, 240, 19, 16, 231, 30],⟨areaIndex (3,6,8),true,(171023/1000000)⟩⟩, .regular ⟨.polynomial 22,[13, 228, 241, 242, 247, 235, 177],⟨areaIndex (4,7,9),true,(50883/500000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 2, 250],⟨areaIndex (0,2,3),true,(223453/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 8, 239],⟨areaIndex (0,3,5),true,(122983/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(122983/250000)⟩, ⟨areaIndex (0,2,3),true,(223453/500000)⟩, ⟨areaIndex (4,7,9),true,(50883/500000)⟩,
   ⟨areaIndex (3,6,8),true,(171023/1000000)⟩, ⟨areaIndex (0,3,7),true,(31179/250000)⟩, ⟨areaIndex (3,7,8),true,(40291/250000)⟩,
   ⟨areaIndex (3,8,9),true,(39717/200000)⟩, ⟨areaIndex (0,3,8),true,(9057/40000)⟩, ⟨areaIndex (5,6,8),true,(110791/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(172507/1000000)⟩, ⟨areaIndex (2,6,7),true,(118843/1000000)⟩, ⟨areaIndex (2,5,7),true,(59021/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[270, 9, 236],⟨areaIndex (0,4,5),true,(358507/1000000)⟩⟩, .regular ⟨.polynomial 28,[253, 11, 240],⟨areaIndex (2,3,6),true,(304843/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[251, 247, 4],⟨areaIndex (2,4,9),true,(143883/500000)⟩⟩, .regular ⟨.polynomial 30,[243, 6, 11],⟨areaIndex (3,5,6),true,(187407/500000)⟩⟩,
   .regular ⟨.polynomial 31,[244, 9, 236],⟨areaIndex (3,5,7),true,(86791/250000)⟩⟩, .regular ⟨.polynomial 32,[245, 11, 235],⟨areaIndex (3,5,9),true,(76917/200000)⟩⟩,
   .regular ⟨.polynomial 54,[242, 241, 14],⟨areaIndex (4,5,6),true,(296791/1000000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (0,2,5),true,(358507/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[28],⟨areaIndex (3,4,5),false,(25913/100000)⟩⟩, .regular ⟨.polynomial 36,[25],⟨areaIndex (2,4,5),false,(136669/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[238, 262, 14, 23, 280, 258, 252],⟨areaIndex (4,7,8),true,(109767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[237, 247, 20, 281, 24, 260, 22],⟨areaIndex (2,7,8),true,(141169/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(141169/1000000)⟩, ⟨areaIndex (4,7,8),true,(109767/1000000)⟩, ⟨areaIndex (2,4,5),false,(136669/200000)⟩,
   ⟨areaIndex (3,4,5),false,(25913/100000)⟩, ⟨areaIndex (0,2,5),true,(358507/1000000)⟩, ⟨areaIndex (4,5,6),true,(296791/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(76917/200000)⟩, ⟨areaIndex (3,5,7),true,(86791/250000)⟩, ⟨areaIndex (3,5,6),true,(187407/500000)⟩,
   ⟨areaIndex (2,4,9),true,(143883/500000)⟩, ⟨areaIndex (2,3,6),true,(304843/1000000)⟩, ⟨areaIndex (0,4,5),true,(358507/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[232, 37, 261, 264, 13, 285],⟨areaIndex (0,2,7),true,(229569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[233, 38, 262, 265, 11, 25],⟨areaIndex (2,6,7),true,(5943/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[234, 39, 263, 266, 4, 5],⟨areaIndex (4,5,7),false,(436429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[235, 40, 264, 267, 262, 11, 8],⟨areaIndex (5,6,7),true,(201259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[196, 11, 27, 268, 32, 260],⟨areaIndex (3,4,7),true,(65369/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[234, 19, 262, 266, 9, 16, 34],⟨areaIndex (0,5,7),true,(102593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[191, 250, 23, 258, 18, 0],⟨areaIndex (0,5,8),true,(174147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[192, 251, 24, 259, 17, 266, 5],⟨areaIndex (2,6,8),true,(138877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[193, 252, 25, 260, 16, 4],⟨areaIndex (5,6,8),true,(111183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 253, 10, 257, 294, 13, 8],⟨areaIndex (0,2,8),true,(168639/500000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 254],⟨areaIndex (2,3,5),true,(741019/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 27, 275],⟨areaIndex (0,2,3),true,(89457/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(89457/200000)⟩, ⟨areaIndex (2,3,5),true,(741019/1000000)⟩, ⟨areaIndex (0,2,8),true,(168639/500000)⟩,
   ⟨areaIndex (5,6,8),true,(111183/1000000)⟩, ⟨areaIndex (2,6,8),true,(138877/1000000)⟩, ⟨areaIndex (0,5,8),true,(174147/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(102593/250000)⟩, ⟨areaIndex (3,4,7),true,(65369/500000)⟩, ⟨areaIndex (5,6,7),true,(201259/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(436429/1000000)⟩, ⟨areaIndex (2,6,7),true,(5943/50000)⟩, ⟨areaIndex (0,2,7),true,(229569/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[31, 5, 264],⟨areaIndex (0,3,5),true,(123393/250000)⟩⟩, .regular ⟨.polynomial 0,[7, 291, 256],⟨areaIndex (0,5,9),true,(149093/250000)⟩⟩,
   .regular ⟨.polynomial 3,[278, 275, 9],⟨areaIndex (2,3,4),true,(158369/500000)⟩⟩, .regular ⟨.polynomial 41,[279, 13, 266],⟨areaIndex (2,3,6),true,(15243/50000)⟩⟩,
   .regular ⟨.polynomial 42,[268, 31, 7],⟨areaIndex (3,5,6),true,(187603/500000)⟩⟩, .regular ⟨.polynomial 7,[5, 278, 302, 281, 249],⟨areaIndex (0,2,7),true,(114827/500000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 277, 2, 280, 210],⟨areaIndex (2,4,6),true,(228381/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 280, 283, 281, 251],⟨areaIndex (2,5,7),true,(147569/500000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 281, 284, 1, 252],⟨areaIndex (2,6,7),true,(118879/1000000)⟩⟩, .regular ⟨.polynomial 56,[6, 28, 285, 277, 213],⟨areaIndex (3,4,7),true,(13077/100000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 266, 16, 274, 207],⟨areaIndex (0,5,8),true,(174463/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 267, 275, 19, 208],⟨areaIndex (5,6,8),true,(111259/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(111259/1000000)⟩, ⟨areaIndex (0,5,8),true,(174463/1000000)⟩, ⟨areaIndex (3,4,7),true,(13077/100000)⟩,
   ⟨areaIndex (2,6,7),true,(118879/1000000)⟩, ⟨areaIndex (2,5,7),true,(147569/500000)⟩, ⟨areaIndex (2,4,6),true,(228381/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(114827/500000)⟩, ⟨areaIndex (3,5,6),true,(187603/500000)⟩, ⟨areaIndex (2,3,6),true,(15243/50000)⟩,
   ⟨areaIndex (2,3,4),true,(158369/500000)⟩, ⟨areaIndex (0,5,9),true,(149093/250000)⟩, ⟨areaIndex (0,3,5),true,(123393/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 55,[9, 1, 280, 14, 13, 306, 26],⟨areaIndex (0,3,8),true,(7113/31250)⟩⟩, .regular ⟨.polynomial 49,[277, 34, 267, 10, 31, 285, 27],⟨areaIndex (3,8,9),true,(199149/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[267, 11, 0, 287, 276, 286, 255],⟨areaIndex (3,7,8),true,(161309/1000000)⟩⟩, .regular ⟨.polynomial 52,[316, 270, 299, 13, 215, 33, 261],⟨areaIndex (0,3,7),true,(31361/250000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 4, 284, 20, 17, 275, 30],⟨areaIndex (3,6,8),true,(171319/1000000)⟩⟩, .regular ⟨.polynomial 22,[14, 272, 285, 286, 291, 279, 221],⟨areaIndex (4,7,9),true,(4071/40000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 2, 294],⟨areaIndex (0,2,3),true,(224049/500000)⟩⟩, .regular ⟨.polynomial 24,[6, 8, 283],⟨areaIndex (0,3,5),true,(495079/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[314, 9, 280],⟨areaIndex (0,4,5),true,(360463/1000000)⟩⟩, .regular ⟨.polynomial 27,[297, 294, 11],⟨areaIndex (2,3,4),true,(31677/100000)⟩⟩,
   .regular ⟨.polynomial 28,[298, 13, 285],⟨areaIndex (2,3,6),true,(304879/1000000)⟩⟩, .regular ⟨.polynomial 29,[296, 292, 5],⟨areaIndex (2,4,9),true,(11511/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(11511/40000)⟩, ⟨areaIndex (2,3,6),true,(304879/1000000)⟩, ⟨areaIndex (2,3,4),true,(31677/100000)⟩,
   ⟨areaIndex (0,4,5),true,(360463/1000000)⟩, ⟨areaIndex (0,3,5),true,(495079/1000000)⟩, ⟨areaIndex (0,2,3),true,(224049/500000)⟩,
   ⟨areaIndex (4,7,9),true,(4071/40000)⟩, ⟨areaIndex (3,6,8),true,(171319/1000000)⟩, ⟨areaIndex (0,3,7),true,(31361/250000)⟩,
   ⟨areaIndex (3,7,8),true,(161309/1000000)⟩, ⟨areaIndex (3,8,9),true,(199149/1000000)⟩, ⟨areaIndex (0,3,8),true,(7113/31250)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[288, 7, 12],⟨areaIndex (3,5,6),true,(187789/500000)⟩⟩, .regular ⟨.polynomial 31,[289, 10, 281],⟨areaIndex (3,5,7),true,(347309/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[290, 12, 280],⟨areaIndex (3,5,9),true,(385149/1000000)⟩⟩, .regular ⟨.polynomial 54,[287, 286, 15],⟨areaIndex (4,5,6),true,(297259/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7],⟨areaIndex (0,2,5),true,(360463/1000000)⟩⟩, .regular ⟨.polynomial 35,[30],⟨areaIndex (3,4,5),false,(258981/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8],⟨areaIndex (2,4,5),false,(68323/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[283, 307, 15, 25, 325, 303, 297],⟨areaIndex (4,7,8),true,(21973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[282, 292, 21, 326, 26, 305, 24],⟨areaIndex (2,7,8),true,(3531/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[277, 23, 306, 309, 14, 330],⟨areaIndex (0,2,7),true,(45967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[278, 24, 307, 310, 11, 27],⟨areaIndex (2,6,7),true,(118883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[279, 25, 308, 311, 4, 5],⟨areaIndex (4,5,7),false,(109083/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(109083/250000)⟩, ⟨areaIndex (2,6,7),true,(118883/1000000)⟩, ⟨areaIndex (0,2,7),true,(45967/200000)⟩,
   ⟨areaIndex (2,7,8),true,(3531/25000)⟩, ⟨areaIndex (4,7,8),true,(21973/200000)⟩, ⟨areaIndex (2,4,5),false,(68323/100000)⟩,
   ⟨areaIndex (3,4,5),false,(258981/1000000)⟩, ⟨areaIndex (0,2,5),true,(360463/1000000)⟩, ⟨areaIndex (4,5,6),true,(297259/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(385149/1000000)⟩, ⟨areaIndex (3,5,7),true,(347309/1000000)⟩, ⟨areaIndex (3,5,6),true,(187789/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[280, 26, 309, 312, 307, 11, 8],⟨areaIndex (5,6,7),true,(100767/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[241, 11, 29, 313, 15, 305],⟨areaIndex (3,4,7),true,(130833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[279, 20, 307, 311, 9, 17, 36],⟨areaIndex (0,5,7),true,(6454/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[236, 295, 24, 303, 19, 0],⟨areaIndex (0,5,8),true,(21909/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[237, 296, 25, 304, 17, 311, 5],⟨areaIndex (2,6,8),true,(17361/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[238, 297, 26, 305, 16, 4],⟨areaIndex (5,6,8),true,(13923/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 298, 10, 302, 339, 13, 8],⟨areaIndex (0,2,8),true,(168983/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 299],⟨areaIndex (2,3,5),true,(74109/100000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 28, 320],⟨areaIndex (0,2,3),true,(448279/1000000)⟩⟩, .regular ⟨.polynomial 39,[32, 5, 309],⟨areaIndex (0,3,5),true,(30993/62500)⟩⟩,
   .regular ⟨.polynomial 0,[7, 336, 301],⟨areaIndex (0,5,9),true,(37441/62500)⟩⟩, .regular ⟨.polynomial 3,[323, 320, 9],⟨areaIndex (2,3,4),true,(316833/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(316833/1000000)⟩, ⟨areaIndex (0,5,9),true,(37441/62500)⟩, ⟨areaIndex (0,3,5),true,(30993/62500)⟩,
   ⟨areaIndex (0,2,3),true,(448279/1000000)⟩, ⟨areaIndex (2,3,5),true,(74109/100000)⟩, ⟨areaIndex (0,2,8),true,(168983/500000)⟩,
   ⟨areaIndex (5,6,8),true,(13923/125000)⟩, ⟨areaIndex (2,6,8),true,(17361/125000)⟩, ⟨areaIndex (0,5,8),true,(21909/125000)⟩,
   ⟨areaIndex (0,5,7),true,(6454/15625)⟩, ⟨areaIndex (3,4,7),true,(130833/1000000)⟩, ⟨areaIndex (5,6,7),true,(100767/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 41,[324, 13, 311],⟨areaIndex (2,3,6),true,(304883/1000000)⟩⟩, .regular ⟨.polynomial 42,[313, 32, 7],⟨areaIndex (3,5,6),true,(375703/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 323, 347, 326, 294],⟨areaIndex (0,2,7),true,(57469/250000)⟩⟩, .regular ⟨.polynomial 9,[3, 322, 2, 325, 255],⟨areaIndex (2,4,6),true,(114203/500000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 325, 328, 326, 296],⟨areaIndex (2,5,7),true,(147577/500000)⟩⟩, .regular ⟨.polynomial 11,[4, 326, 329, 1, 297],⟨areaIndex (2,6,7),true,(11889/100000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 28, 330, 322, 258],⟨areaIndex (3,4,7),true,(130857/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 311, 16, 319, 252],⟨areaIndex (0,5,8),true,(43857/250000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 312, 320, 19, 253],⟨areaIndex (5,6,8),true,(6963/62500)⟩⟩, .regular ⟨.polynomial 55,[9, 1, 325, 14, 13, 351, 26],⟨areaIndex (0,3,8),true,(22823/100000)⟩⟩,
   .regular ⟨.polynomial 49,[322, 34, 312, 10, 31, 330, 27],⟨areaIndex (3,8,9),true,(24921/125000)⟩⟩, .regular ⟨.polynomial 16,[312, 11, 0, 332, 321, 331, 300],⟨areaIndex (3,7,8),true,(161379/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(161379/1000000)⟩, ⟨areaIndex (3,8,9),true,(24921/125000)⟩, ⟨areaIndex (0,3,8),true,(22823/100000)⟩,
   ⟨areaIndex (5,6,8),true,(6963/62500)⟩, ⟨areaIndex (0,5,8),true,(43857/250000)⟩, ⟨areaIndex (3,4,7),true,(130857/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(11889/100000)⟩, ⟨areaIndex (2,5,7),true,(147577/500000)⟩, ⟨areaIndex (2,4,6),true,(114203/500000)⟩,
   ⟨areaIndex (0,2,7),true,(57469/250000)⟩, ⟨areaIndex (3,5,6),true,(375703/1000000)⟩, ⟨areaIndex (2,3,6),true,(304883/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 52,[361, 315, 344, 13, 260, 33, 306],⟨areaIndex (0,3,7),true,(125779/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 4, 329, 20, 17, 320, 30],⟨areaIndex (3,6,8),true,(42861/250000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 317, 330, 331, 336, 324, 266],⟨areaIndex (4,7,9),true,(12723/125000)⟩⟩, .regular ⟨.polynomial 23,[12, 2, 339],⟨areaIndex (0,2,3),true,(89731/200000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 8, 328],⟨areaIndex (0,3,5),true,(248329/500000)⟩⟩, .regular ⟨.polynomial 53,[359, 9, 325],⟨areaIndex (0,4,5),true,(90357/250000)⟩⟩,
   .regular ⟨.polynomial 27,[342, 339, 11],⟨areaIndex (2,3,4),true,(316857/1000000)⟩⟩, .regular ⟨.polynomial 28,[343, 13, 330],⟨areaIndex (2,3,6),true,(30489/100000)⟩⟩,
   .regular ⟨.polynomial 29,[341, 337, 5],⟨areaIndex (2,4,9),true,(35973/125000)⟩⟩, .regular ⟨.polynomial 30,[333, 7, 12],⟨areaIndex (3,5,6),true,(93963/250000)⟩⟩,
   .regular ⟨.polynomial 31,[334, 10, 326],⟨areaIndex (3,5,7),true,(347379/1000000)⟩⟩, .regular ⟨.polynomial 32,[335, 12, 325],⟨areaIndex (3,5,9),true,(48171/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(48171/125000)⟩, ⟨areaIndex (3,5,7),true,(347379/1000000)⟩, ⟨areaIndex (3,5,6),true,(93963/250000)⟩,
   ⟨areaIndex (2,4,9),true,(35973/125000)⟩, ⟨areaIndex (2,3,6),true,(30489/100000)⟩, ⟨areaIndex (2,3,4),true,(316857/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(90357/250000)⟩, ⟨areaIndex (0,3,5),true,(248329/500000)⟩, ⟨areaIndex (0,2,3),true,(89731/200000)⟩,
   ⟨areaIndex (4,7,9),true,(12723/125000)⟩, ⟨areaIndex (3,6,8),true,(42861/250000)⟩, ⟨areaIndex (0,3,7),true,(125779/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 54,[332, 331, 15],⟨areaIndex (4,5,6),true,(4647/15625)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (0,2,5),true,(90357/250000)⟩⟩,
   .regular ⟨.polynomial 35,[30],⟨areaIndex (3,4,5),false,(25891/100000)⟩⟩, .regular ⟨.polynomial 36,[8],⟨areaIndex (2,4,5),false,(683143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[328, 352, 15, 25, 370, 348, 342],⟨areaIndex (4,7,8),true,(10991/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[327, 337, 21, 371, 26, 350, 24],⟨areaIndex (2,7,8),true,(70637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[322, 23, 351, 354, 14, 375],⟨areaIndex (0,2,7),true,(229959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[323, 24, 352, 355, 11, 27],⟨areaIndex (2,6,7),true,(118891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[324, 25, 353, 356, 4, 5],⟨areaIndex (4,5,7),false,(109067/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[325, 26, 354, 357, 352, 11, 8],⟨areaIndex (5,6,7),true,(50407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[286, 11, 29, 358, 15, 350],⟨areaIndex (3,4,7),true,(130891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[324, 20, 352, 356, 9, 17, 36],⟨areaIndex (0,5,7),true,(103601/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(103601/250000)⟩, ⟨areaIndex (3,4,7),true,(130891/1000000)⟩, ⟨areaIndex (5,6,7),true,(50407/250000)⟩,
   ⟨areaIndex (4,5,7),false,(109067/250000)⟩, ⟨areaIndex (2,6,7),true,(118891/1000000)⟩, ⟨areaIndex (0,2,7),true,(229959/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(70637/500000)⟩, ⟨areaIndex (4,7,8),true,(10991/100000)⟩, ⟨areaIndex (2,4,5),false,(683143/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(25891/100000)⟩, ⟨areaIndex (0,2,5),true,(90357/250000)⟩, ⟨areaIndex (4,5,6),true,(4647/15625)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[281, 340, 24, 348, 19, 0],⟨areaIndex (0,5,8),true,(175837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[282, 341, 25, 349, 17, 356, 5],⟨areaIndex (2,6,8),true,(34723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[283, 342, 26, 350, 16, 4],⟨areaIndex (5,6,8),true,(22291/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 343, 10, 347, 384, 13, 8],⟨areaIndex (0,2,8),true,(67661/200000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 344],⟨areaIndex (2,3,5),true,(185281/250000)⟩⟩, .regular ⟨.polynomial 38,[10, 28, 365],⟨areaIndex (0,2,3),true,(224369/500000)⟩⟩,
   .regular ⟨.polynomial 39,[32, 5, 354],⟨areaIndex (0,3,5),true,(497067/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 381, 346],⟨areaIndex (0,5,9),true,(150101/250000)⟩⟩,
   .regular ⟨.polynomial 3,[368, 365, 9],⟨areaIndex (2,3,4),true,(316891/1000000)⟩⟩, .regular ⟨.polynomial 41,[369, 13, 356],⟨areaIndex (2,3,6),true,(304891/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[358, 32, 7],⟨areaIndex (3,5,6),true,(375899/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 368, 392, 371, 339],⟨areaIndex (0,2,7),true,(114989/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(114989/500000)⟩, ⟨areaIndex (3,5,6),true,(375899/1000000)⟩, ⟨areaIndex (2,3,6),true,(304891/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(316891/1000000)⟩, ⟨areaIndex (0,5,9),true,(150101/250000)⟩, ⟨areaIndex (0,3,5),true,(497067/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(224369/500000)⟩, ⟨areaIndex (2,3,5),true,(185281/250000)⟩, ⟨areaIndex (0,2,8),true,(67661/200000)⟩,
   ⟨areaIndex (5,6,8),true,(22291/200000)⟩, ⟨areaIndex (2,6,8),true,(34723/250000)⟩, ⟨areaIndex (0,5,8),true,(175837/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 9,[3, 367, 2, 370, 300],⟨areaIndex (2,4,6),true,(228417/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 370, 373, 371, 341],⟨areaIndex (2,5,7),true,(147581/500000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 371, 374, 1, 342],⟨areaIndex (2,6,7),true,(59447/500000)⟩⟩, .regular ⟨.polynomial 56,[6, 28, 375, 367, 303],⟨areaIndex (3,4,7),true,(16363/125000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 356, 16, 364, 297],⟨areaIndex (0,5,8),true,(43979/250000)⟩⟩, .regular ⟨.polynomial 48,[6, 357, 365, 19, 298],⟨areaIndex (5,6,8),true,(13933/125000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 1, 370, 14, 13, 396, 26],⟨areaIndex (0,3,8),true,(228551/1000000)⟩⟩, .regular ⟨.polynomial 49,[367, 34, 357, 10, 31, 375, 27],⟨areaIndex (3,8,9),true,(199469/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[357, 11, 0, 377, 366, 376, 345],⟨areaIndex (3,7,8),true,(80707/500000)⟩⟩, .regular ⟨.polynomial 52,[406, 360, 389, 13, 305, 33, 351],⟨areaIndex (0,3,7),true,(125939/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 4, 374, 20, 17, 365, 30],⟨areaIndex (3,6,8),true,(85753/500000)⟩⟩, .regular ⟨.polynomial 22,[14, 362, 375, 376, 381, 369, 311],⟨areaIndex (4,7,9),true,(10179/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(10179/100000)⟩, ⟨areaIndex (3,6,8),true,(85753/500000)⟩, ⟨areaIndex (0,3,7),true,(125939/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(80707/500000)⟩, ⟨areaIndex (3,8,9),true,(199469/1000000)⟩, ⟨areaIndex (0,3,8),true,(228551/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(13933/125000)⟩, ⟨areaIndex (0,5,8),true,(43979/250000)⟩, ⟨areaIndex (3,4,7),true,(16363/125000)⟩,
   ⟨areaIndex (2,6,7),true,(59447/500000)⟩, ⟨areaIndex (2,5,7),true,(147581/500000)⟩, ⟨areaIndex (2,4,6),true,(228417/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 23,[12, 2, 384],⟨areaIndex (0,2,3),true,(448917/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 8, 373],⟨areaIndex (0,3,5),true,(497467/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[404, 9, 370],⟨areaIndex (0,4,5),true,(90479/250000)⟩⟩, .regular ⟨.polynomial 27,[387, 384, 11],⟨areaIndex (2,3,4),true,(39613/125000)⟩⟩,
   .regular ⟨.polynomial 28,[388, 13, 375],⟨areaIndex (2,3,6),true,(152447/500000)⟩⟩, .regular ⟨.polynomial 29,[386, 382, 5],⟨areaIndex (2,4,9),true,(28779/100000)⟩⟩,
   .regular ⟨.polynomial 30,[378, 7, 12],⟨areaIndex (3,5,6),true,(37597/100000)⟩⟩, .regular ⟨.polynomial 31,[379, 10, 371],⟨areaIndex (3,5,7),true,(173707/500000)⟩⟩,
   .regular ⟨.polynomial 32,[380, 12, 370],⟨areaIndex (3,5,9),true,(385469/1000000)⟩⟩, .regular ⟨.polynomial 54,[377, 376, 15],⟨areaIndex (4,5,6),true,(37183/125000)⟩⟩,
   .regular ⟨.polynomial 34,[7],⟨areaIndex (0,2,5),true,(90479/250000)⟩⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(85387/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(85387/125000)⟩, ⟨areaIndex (0,2,5),true,(90479/250000)⟩, ⟨areaIndex (4,5,6),true,(37183/125000)⟩,
   ⟨areaIndex (3,5,9),true,(385469/1000000)⟩, ⟨areaIndex (3,5,7),true,(173707/500000)⟩, ⟨areaIndex (3,5,6),true,(37597/100000)⟩,
   ⟨areaIndex (2,4,9),true,(28779/100000)⟩, ⟨areaIndex (2,3,6),true,(152447/500000)⟩, ⟨areaIndex (2,3,4),true,(39613/125000)⟩,
   ⟨areaIndex (0,4,5),true,(90479/250000)⟩, ⟨areaIndex (0,3,5),true,(497467/1000000)⟩, ⟨areaIndex (0,2,3),true,(448917/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[370, 380, 19, 414, 24, 393, 22],⟨areaIndex (2,7,8),true,(141289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[365, 21, 394, 397, 12, 418],⟨areaIndex (0,2,7),true,(115009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[366, 22, 395, 398, 9, 25],⟨areaIndex (2,6,7),true,(23779/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[367, 23, 396, 399, 394, 8, 5],⟨areaIndex (5,6,7),true,(201667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[328, 8, 26, 400, 12, 392],⟨areaIndex (3,4,7),true,(130921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[366, 17, 394, 398, 6, 14, 33],⟨areaIndex (0,5,7),true,(415083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[323, 382, 21, 390, 16, 0],⟨areaIndex (0,5,8),true,(44031/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[324, 383, 22, 391, 14, 398, 4],⟨areaIndex (2,6,8),true,(138893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[325, 384, 23, 392, 13, 4],⟨areaIndex (5,6,8),true,(22297/200000)⟩⟩, .regular ⟨.polynomial 37,[8, 385],⟨areaIndex (2,3,5),true,(741139/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 24, 406],⟨areaIndex (0,2,3),true,(448957/1000000)⟩⟩, .regular ⟨.polynomial 39,[28, 4, 395],⟨areaIndex (0,3,5),true,(19907/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(19907/40000)⟩, ⟨areaIndex (0,2,3),true,(448957/1000000)⟩, ⟨areaIndex (2,3,5),true,(741139/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(22297/200000)⟩, ⟨areaIndex (2,6,8),true,(138893/1000000)⟩, ⟨areaIndex (0,5,8),true,(44031/250000)⟩,
   ⟨areaIndex (0,5,7),true,(415083/1000000)⟩, ⟨areaIndex (3,4,7),true,(130921/1000000)⟩, ⟨areaIndex (5,6,7),true,(201667/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(23779/200000)⟩, ⟨areaIndex (0,2,7),true,(115009/500000)⟩, ⟨areaIndex (2,7,8),true,(141289/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 0,[6, 422, 387],⟨areaIndex (0,5,9),true,(601083/1000000)⟩⟩, .regular ⟨.polynomial 3,[409, 406, 8],⟨areaIndex (2,3,4),true,(316921/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[410, 11, 397],⟨areaIndex (2,3,6),true,(60979/200000)⟩⟩, .regular ⟨.polynomial 42,[399, 28, 6],⟨areaIndex (3,5,6),true,(375991/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 409, 433, 412, 380],⟨areaIndex (0,2,7),true,(230027/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 408, 2, 411, 341],⟨areaIndex (2,4,6),true,(228423/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 411, 414, 412, 382],⟨areaIndex (2,5,7),true,(59033/200000)⟩⟩, .regular ⟨.polynomial 11,[4, 412, 415, 1, 383],⟨areaIndex (2,6,7),true,(7431/62500)⟩⟩,
   .regular ⟨.polynomial 56,[6, 24, 416, 408, 344],⟨areaIndex (3,4,7),true,(8183/62500)⟩⟩, .regular ⟨.polynomial 46,[9, 397, 15, 405, 338],⟨areaIndex (0,5,8),true,(44041/250000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 398, 406, 18, 339],⟨areaIndex (5,6,8),true,(111489/1000000)⟩⟩, .regular ⟨.polynomial 49,[407, 29, 397, 9, 26, 415, 23],⟨areaIndex (3,8,9),true,(99759/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(99759/500000)⟩, ⟨areaIndex (5,6,8),true,(111489/1000000)⟩, ⟨areaIndex (0,5,8),true,(44041/250000)⟩,
   ⟨areaIndex (3,4,7),true,(8183/62500)⟩, ⟨areaIndex (2,6,7),true,(7431/62500)⟩, ⟨areaIndex (2,5,7),true,(59033/200000)⟩,
   ⟨areaIndex (2,4,6),true,(228423/1000000)⟩, ⟨areaIndex (0,2,7),true,(230027/1000000)⟩, ⟨areaIndex (3,5,6),true,(375991/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(60979/200000)⟩, ⟨areaIndex (2,3,4),true,(316921/1000000)⟩, ⟨areaIndex (0,5,9),true,(601083/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 16,[397, 10, 0, 417, 406, 416, 385],⟨areaIndex (3,7,8),true,(20179/125000)⟩⟩, .regular ⟨.polynomial 20,[11, 2, 413, 17, 15, 404, 25],⟨areaIndex (3,6,8),true,(10721/62500)⟩⟩,
   .regular ⟨.polynomial 22,[12, 401, 414, 415, 420, 408, 350],⟨areaIndex (4,7,9),true,(101793/1000000)⟩⟩, .regular ⟨.polynomial 53,[441, 5, 407],⟨areaIndex (0,4,5),true,(90541/250000)⟩⟩,
   .regular ⟨.polynomial 27,[424, 421, 7],⟨areaIndex (2,3,4),true,(4952/15625)⟩⟩, .regular ⟨.polynomial 28,[425, 9, 412],⟨areaIndex (2,3,6),true,(4764/15625)⟩⟩,
   .regular ⟨.polynomial 29,[423, 419, 3],⟨areaIndex (2,4,9),true,(287793/1000000)⟩⟩, .regular ⟨.polynomial 30,[415, 5, 8],⟨areaIndex (3,5,6),true,(15041/40000)⟩⟩,
   .regular ⟨.polynomial 31,[416, 7, 408],⟨areaIndex (3,5,7),true,(43429/125000)⟩⟩, .regular ⟨.polynomial 32,[417, 9, 407],⟨areaIndex (3,5,9),true,(192759/500000)⟩⟩,
   .regular ⟨.polynomial 54,[414, 413, 11],⟨areaIndex (4,5,6),true,(297489/1000000)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (0,2,5),true,(90541/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(90541/250000)⟩, ⟨areaIndex (4,5,6),true,(297489/1000000)⟩, ⟨areaIndex (3,5,9),true,(192759/500000)⟩,
   ⟨areaIndex (3,5,7),true,(43429/125000)⟩, ⟨areaIndex (3,5,6),true,(15041/40000)⟩, ⟨areaIndex (2,4,9),true,(287793/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(4764/15625)⟩, ⟨areaIndex (2,3,4),true,(4952/15625)⟩, ⟨areaIndex (0,4,5),true,(90541/250000)⟩,
   ⟨areaIndex (4,7,9),true,(101793/1000000)⟩, ⟨areaIndex (3,6,8),true,(10721/62500)⟩, ⟨areaIndex (3,7,8),true,(20179/125000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(10673/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[407, 417, 15, 451, 20, 430, 18],⟨areaIndex (2,7,8),true,(141297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[402, 17, 431, 434, 429, 6, 3],⟨areaIndex (5,6,7),true,(40337/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[363, 6, 20, 435, 10, 427],⟨areaIndex (3,4,7),true,(130937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[401, 13, 429, 433, 4, 12, 27],⟨areaIndex (0,5,7),true,(103857/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[358, 417, 16, 425, 9, 2],⟨areaIndex (5,6,8),true,(111499/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 418],⟨areaIndex (2,3,5),true,(741147/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 453, 418],⟨areaIndex (0,5,9),true,(150357/250000)⟩⟩,
   .regular ⟨.polynomial 3,[440, 437, 4],⟨areaIndex (2,3,4),true,(316937/1000000)⟩⟩, .regular ⟨.polynomial 42,[429, 19, 3],⟨areaIndex (3,5,6),true,(75207/200000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 437, 16, 440, 370],⟨areaIndex (2,4,6),true,(9137/40000)⟩⟩, .regular ⟨.polynomial 11,[17, 440, 443, 0, 411],⟨areaIndex (2,6,7),true,(118897/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(118897/1000000)⟩, ⟨areaIndex (2,4,6),true,(9137/40000)⟩, ⟨areaIndex (3,5,6),true,(75207/200000)⟩,
   ⟨areaIndex (2,3,4),true,(316937/1000000)⟩, ⟨areaIndex (0,5,9),true,(150357/250000)⟩, ⟨areaIndex (2,3,5),true,(741147/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(111499/1000000)⟩, ⟨areaIndex (0,5,7),true,(103857/250000)⟩, ⟨areaIndex (3,4,7),true,(130937/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(40337/200000)⟩, ⟨areaIndex (2,7,8),true,(141297/1000000)⟩, ⟨areaIndex (2,4,5),false,(10673/15625)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 56,[3, 15, 444, 436, 372],⟨areaIndex (3,4,7),true,(6547/50000)⟩⟩, .regular ⟨.polynomial 48,[3, 425, 433, 10, 366],⟨areaIndex (5,6,8),true,(111501/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 442, 426, 5, 434, 443, 13],⟨areaIndex (3,7,8),true,(80721/500000)⟩⟩, .regular ⟨.polynomial 49,[435, 20, 425, 6, 17, 443, 14],⟨areaIndex (3,8,9),true,(199543/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 428, 445, 436, 448, 432, 408],⟨areaIndex (2,5,8),true,(202343/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 428, 441, 442, 447, 435, 377],⟨areaIndex (4,7,9),true,(20359/200000)⟩⟩,
   .regular ⟨.polynomial 27,[450, 447, 5],⟨areaIndex (2,3,4),true,(15847/50000)⟩⟩, .regular ⟨.polynomial 28,[451, 7, 438],⟨areaIndex (2,3,6),true,(304897/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[449, 445, 2],⟨areaIndex (2,4,9),true,(57559/200000)⟩⟩, .regular ⟨.polynomial 32,[441, 5, 431],⟨areaIndex (3,5,9),true,(385543/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[438, 437, 8],⟨areaIndex (4,5,6),true,(297501/1000000)⟩⟩, .regular ⟨.polynomial 35,[16],⟨areaIndex (3,4,5),false,(258853/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(258853/1000000)⟩, ⟨areaIndex (4,5,6),true,(297501/1000000)⟩, ⟨areaIndex (3,5,9),true,(385543/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(57559/200000)⟩, ⟨areaIndex (2,3,6),true,(304897/1000000)⟩, ⟨areaIndex (2,3,4),true,(15847/50000)⟩,
   ⟨areaIndex (4,7,9),true,(20359/200000)⟩, ⟨areaIndex (2,5,8),true,(202343/1000000)⟩, ⟨areaIndex (3,8,9),true,(199543/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(80721/500000)⟩, ⟨areaIndex (5,6,8),true,(111501/1000000)⟩, ⟨areaIndex (3,4,7),true,(6547/50000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(34153/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[425, 12, 454, 457, 0, 1],⟨areaIndex (4,5,7),false,(436209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[379, 438, 11, 446, 7, 1, 455],⟨areaIndex (2,4,8),false,(85069/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(85069/250000)⟩, ⟨areaIndex (4,5,7),false,(436209/1000000)⟩, ⟨areaIndex (2,4,5),false,(34153/50000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(150357/250000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(304897/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(34153/50000)⟩,
   ⟨areaIndex (2,4,8),false,(85069/250000)⟩, ⟨areaIndex (2,4,9),true,(57559/200000)⟩, ⟨areaIndex (2,5,8),true,(202343/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(385543/1000000)⟩, ⟨areaIndex (4,5,6),true,(297501/1000000)⟩, ⟨areaIndex (4,5,7),false,(436209/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhStage1
