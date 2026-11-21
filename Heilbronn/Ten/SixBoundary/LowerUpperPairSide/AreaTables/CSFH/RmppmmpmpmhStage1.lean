module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpmpmH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7482/15625)), ((21139/200000),(201211/500000)), ((28129/50000),(881577/1000000)), ((606061/1000000),(907/1000)), ((28129/50000),(749269/1000000)), ((128203/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((32779/50000),(859469/1000000)), ((212863/1000000),(606243/1000000)), ((750337/2000000),(53473/100000)), ((684679/1000000),(87211/100000)), ((210497/250000),(1)), ((119863/1000000),(146083/250000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(245494446409/500000000000)⟩, ⟨areaIndex (2,5,9),false,(9576918707/12500000000)⟩, ⟨areaIndex (2,4,9),false,(21871/50000)⟩,
   ⟨areaIndex (2,3,5),false,(47384003/50000000)⟩, ⟨areaIndex (2,3,4),false,(21871/50000)⟩, ⟨areaIndex (1,8,9),false,(1495264862839/2000000000000)⟩,
   ⟨areaIndex (1,5,9),false,(47803298537/50000000000)⟩, ⟨areaIndex (1,4,5),false,(749269/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(659459369853/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(107037119463/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(28129/50000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(46560583719/500000000000)⟩, ⟨areaIndex (1,5,8),true,(98041481003/400000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(156737185353/250000000000)⟩, ⟨areaIndex (1,3,4),true,(282987771/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(5315672093/50000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(1328567239/6250000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(25043872389/125000000000)⟩,
   ⟨areaIndex (0,2,8),true,(73861272467/250000000000)⟩, ⟨areaIndex (0,2,4),true,(28129/50000)⟩, ⟨areaIndex (0,2,3),true,(9834706771/25000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(32091721351/200000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (245494446409/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (9576918707/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (21871/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (47384003/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (21871/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (1495264862839/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47803298537/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (749269/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (659459369853/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (107037119463/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (28129/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,7,8) true true
      [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9])] (46560583719/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (98041481003/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (156737185353/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (282987771/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (5315672093/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (1328567239/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (25043872389/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (73861272467/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (28129/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (9834706771/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (32091721351/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,8,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 7 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 1 7 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 3 7 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 0 2 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 5 2 4 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 7 0 1 2 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 9 2 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,7,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,5,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 0 8 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 4 3 5 8 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 3 5 0 1 4 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 5 9 0 1 3 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,3,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,4,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,4,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 5 0 4 8 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (4,5,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,3,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[48, 45, 18],⟨areaIndex (0,4,9),true,(39857/100000)⟩⟩, .regular ⟨.polynomial 1,[47, 46, 17],⟨areaIndex (0,5,9),true,(292313/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 38, 16],⟨areaIndex (1,8,9),true,(279121/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 38, 55, 46, 16],⟨areaIndex (1,2,4),true,(106801/500000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 35, 56, 37, 8],⟨areaIndex (0,2,7),true,(12703/62500)⟩⟩, .regular ⟨.polynomial 5,[48, 36, 1, 38, 9],⟨areaIndex (1,2,7),true,(26183/250000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 37, 39, 38, 10],⟨areaIndex (2,5,7),true,(267161/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 27, 54, 39, 17],⟨areaIndex (2,4,8),true,(6347/40000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 28, 57, 46, 15],⟨areaIndex (0,5,8),true,(10281/100000)⟩⟩, .regular ⟨.polynomial 9,[32, 8, 24, 59, 31, 56, 19],⟨areaIndex (3,8,9),true,(3869/31250)⟩⟩,
   .regular ⟨.polynomial 10,[26, 62, 55, 42, 8, 41, 12],⟨areaIndex (0,5,7),true,(301369/1000000)⟩⟩, .regular ⟨.polynomial 11,[25, 63, 55, 42, 56, 3, 13],⟨areaIndex (0,7,8),true,(26583/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(26583/125000)⟩, ⟨areaIndex (0,5,7),true,(301369/1000000)⟩, ⟨areaIndex (3,8,9),true,(3869/31250)⟩,
   ⟨areaIndex (0,5,8),true,(10281/100000)⟩, ⟨areaIndex (2,4,8),true,(6347/40000)⟩, ⟨areaIndex (2,5,7),true,(267161/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(26183/250000)⟩, ⟨areaIndex (0,2,7),true,(12703/62500)⟩, ⟨areaIndex (1,2,4),true,(106801/500000)⟩,
   ⟨areaIndex (1,8,9),true,(279121/1000000)⟩, ⟨areaIndex (0,5,9),true,(292313/1000000)⟩, ⟨areaIndex (0,4,9),true,(39857/100000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[26, 8, 9, 43, 48, 4, 14],⟨areaIndex (1,7,8),true,(138493/1000000)⟩⟩, .regular ⟨.polynomial 13,[27, 48, 3, 44, 34, 5, 15],⟨areaIndex (3,7,8),true,(119377/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 37, 61, 48, 65, 41, 26],⟨areaIndex (2,4,8),true,(32799/200000)⟩⟩, .regular ⟨.polynomial 15,[0, 37, 43, 42, 45, 38, 18],⟨areaIndex (4,8,9),true,(103039/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 42, 68, 55, 71, 49, 24],⟨areaIndex (0,3,7),true,(97813/1000000)⟩⟩, .regular ⟨.polynomial 17,[52, 33, 48, 39, 50, 36, 18],⟨areaIndex (3,4,7),true,(101599/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 1, 51],⟨areaIndex (0,2,3),true,(394061/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 64, 40],⟨areaIndex (0,3,9),true,(283813/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[67, 11, 40],⟨areaIndex (0,4,5),true,(28881/100000)⟩⟩, .regular ⟨.polynomial 21,[10, 66, 37],⟨areaIndex (0,5,9),true,(487369/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 67, 36],⟨areaIndex (0,8,9),true,(49833/125000)⟩⟩, .regular ⟨.polynomial 23,[17, 62, 56],⟨areaIndex (1,2,3),true,(72683/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(72683/250000)⟩, ⟨areaIndex (0,8,9),true,(49833/125000)⟩, ⟨areaIndex (0,5,9),true,(487369/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(28881/100000)⟩, ⟨areaIndex (0,3,9),true,(283813/1000000)⟩, ⟨areaIndex (0,2,3),true,(394061/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(101599/1000000)⟩, ⟨areaIndex (0,3,7),true,(97813/1000000)⟩, ⟨areaIndex (4,8,9),true,(103039/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(32799/200000)⟩, ⟨areaIndex (3,7,8),true,(119377/1000000)⟩, ⟨areaIndex (1,7,8),true,(138493/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[57, 55, 6],⟨areaIndex (2,3,4),true,(287599/1000000)⟩⟩, .regular ⟨.polynomial 25,[18, 54, 41],⟨areaIndex (2,5,9),true,(453161/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[49, 12, 43],⟨areaIndex (3,5,7),true,(305377/1000000)⟩⟩, .regular ⟨.polynomial 27,[50, 17, 42],⟨areaIndex (3,5,9),true,(19363/62500)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (4,5,9),false,(546839/1000000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(72683/250000)⟩⟩,
   .regular ⟨.polynomial 30,[9],⟨areaIndex (0,2,5),true,(28881/100000)⟩⟩, .regular ⟨.polynomial 31,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 32,[7],⟨areaIndex (2,4,5),false,(712401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[44, 54, 78, 16, 90, 9, 75],⟨areaIndex (1,2,7),true,(116361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[44, 54, 25, 81, 29, 65, 27],⟨areaIndex (2,7,8),true,(33277/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[45, 55, 26, 82, 18, 17, 8],⟨areaIndex (3,7,8),true,(63837/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(63837/500000)⟩, ⟨areaIndex (2,7,8),true,(33277/250000)⟩, ⟨areaIndex (1,2,7),true,(116361/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(712401/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(28881/100000)⟩,
   ⟨areaIndex (1,2,5),true,(72683/250000)⟩, ⟨areaIndex (4,5,9),false,(546839/1000000)⟩, ⟨areaIndex (3,5,9),true,(19363/62500)⟩,
   ⟨areaIndex (3,5,7),true,(305377/1000000)⟩, ⟨areaIndex (2,5,9),true,(453161/1000000)⟩, ⟨areaIndex (2,3,4),true,(287599/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[46, 56, 27, 83, 16, 60, 8],⟨areaIndex (3,8,9),true,(37621/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[42, 51, 73, 24, 78, 62, 61],⟨areaIndex (3,4,7),true,(116633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[42, 0, 69, 71, 95, 94, 93],⟨areaIndex (0,1,7),true,(123979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[43, 1, 70, 72, 20, 91],⟨areaIndex (0,2,7),true,(203391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[44, 2, 71, 73, 8, 67],⟨areaIndex (3,5,7),false,(501553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[43, 59, 70, 72, 10, 20, 19],⟨areaIndex (0,5,7),true,(13241/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[42, 56, 71, 7, 17, 67, 66],⟨areaIndex (3,4,7),true,(129859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 60, 7, 66, 99, 97, 4],⟨areaIndex (0,1,8),true,(56627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[15, 59, 28, 64, 23, 22],⟨areaIndex (0,5,8),true,(132003/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 62],⟨areaIndex (2,3,5),true,(366479/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 29, 79],⟨areaIndex (0,2,3),true,(98551/250000)⟩⟩, .regular ⟨.polynomial 35,[94, 2, 67],⟨areaIndex (0,4,5),true,(318003/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(318003/1000000)⟩, ⟨areaIndex (0,2,3),true,(98551/250000)⟩, ⟨areaIndex (2,3,5),true,(366479/500000)⟩,
   ⟨areaIndex (0,5,8),true,(132003/1000000)⟩, ⟨areaIndex (0,1,8),true,(56627/500000)⟩, ⟨areaIndex (3,4,7),true,(129859/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(13241/40000)⟩, ⟨areaIndex (3,5,7),false,(501553/1000000)⟩, ⟨areaIndex (0,2,7),true,(203391/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(123979/1000000)⟩, ⟨areaIndex (3,4,7),true,(116633/1000000)⟩, ⟨areaIndex (3,8,9),true,(37621/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 1,[6, 93, 64],⟨areaIndex (0,5,9),true,(20681/40000)⟩⟩, .regular ⟨.polynomial 36,[15, 88, 82],⟨areaIndex (1,2,3),true,(302361/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[83, 81, 7],⟨areaIndex (2,3,4),true,(315859/1000000)⟩⟩, .regular ⟨.polynomial 38,[74, 14, 66],⟨areaIndex (3,5,9),true,(84121/250000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 83, 104, 85, 56],⟨areaIndex (0,2,7),true,(101711/500000)⟩⟩, .regular ⟨.polynomial 39,[3, 85, 23, 2, 21],⟨areaIndex (1,2,4),true,(28879/100000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 85, 0, 87, 58],⟨areaIndex (1,2,7),true,(31421/250000)⟩⟩, .regular ⟨.polynomial 6,[9, 86, 88, 87, 59],⟨areaIndex (2,5,7),true,(68861/250000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 71, 7, 76, 27],⟨areaIndex (0,5,8),true,(142011/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 0, 84, 108, 11, 104, 24],⟨areaIndex (0,3,8),true,(6163/31250)⟩⟩,
   .regular ⟨.polynomial 10,[74, 110, 103, 90, 9, 89, 60],⟨areaIndex (0,5,7),true,(69829/200000)⟩⟩, .regular ⟨.polynomial 11,[73, 111, 36, 90, 104, 44, 61],⟨areaIndex (0,7,8),true,(239237/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(239237/1000000)⟩, ⟨areaIndex (0,5,7),true,(69829/200000)⟩, ⟨areaIndex (0,3,8),true,(6163/31250)⟩,
   ⟨areaIndex (0,5,8),true,(142011/1000000)⟩, ⟨areaIndex (2,5,7),true,(68861/250000)⟩, ⟨areaIndex (1,2,7),true,(31421/250000)⟩,
   ⟨areaIndex (1,2,4),true,(28879/100000)⟩, ⟨areaIndex (0,2,7),true,(101711/500000)⟩, ⟨areaIndex (3,5,9),true,(84121/250000)⟩,
   ⟨areaIndex (2,3,4),true,(315859/1000000)⟩, ⟨areaIndex (1,2,3),true,(302361/1000000)⟩, ⟨areaIndex (0,5,9),true,(20681/40000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[83, 90, 75, 9, 8, 45, 27],⟨areaIndex (3,8,9),true,(77557/500000)⟩⟩, .regular ⟨.polynomial 13,[75, 10, 0, 92, 82, 46, 63],⟨areaIndex (3,7,8),true,(27/200)⟩⟩,
   .regular ⟨.polynomial 43,[117, 85, 109, 102, 18, 89, 74],⟨areaIndex (1,4,8),true,(1487/15625)⟩⟩, .regular ⟨.polynomial 14,[115, 86, 110, 17, 114, 90, 75],⟨areaIndex (2,4,8),true,(168111/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[120, 80, 103, 15, 25, 12, 70],⟨areaIndex (0,3,7),true,(22117/200000)⟩⟩, .regular ⟨.polynomial 45,[14, 81, 92, 94, 97, 86, 33],⟨areaIndex (4,7,9),true,(99607/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 1, 99],⟨areaIndex (0,2,3),true,(407007/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 10, 90],⟨areaIndex (0,3,5),true,(432227/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 113, 89],⟨areaIndex (0,3,9),true,(59317/200000)⟩⟩, .regular ⟨.polynomial 20,[116, 12, 89],⟨areaIndex (0,4,5),true,(328011/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 115, 86],⟨areaIndex (0,5,9),true,(107029/200000)⟩⟩, .regular ⟨.polynomial 22,[11, 116, 85],⟨areaIndex (0,8,9),true,(425237/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(425237/1000000)⟩, ⟨areaIndex (0,5,9),true,(107029/200000)⟩, ⟨areaIndex (0,4,5),true,(328011/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(59317/200000)⟩, ⟨areaIndex (0,3,5),true,(432227/1000000)⟩, ⟨areaIndex (0,2,3),true,(407007/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(99607/1000000)⟩, ⟨areaIndex (0,3,7),true,(22117/200000)⟩, ⟨areaIndex (2,4,8),true,(168111/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(1487/15625)⟩, ⟨areaIndex (3,7,8),true,(27/200)⟩, ⟨areaIndex (3,8,9),true,(77557/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[17, 111, 105],⟨areaIndex (1,2,3),true,(77921/250000)⟩⟩, .regular ⟨.polynomial 47,[104, 102, 7],⟨areaIndex (2,4,9),true,(285607/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 103, 90],⟨areaIndex (2,5,9),true,(115361/250000)⟩⟩, .regular ⟨.polynomial 26,[98, 13, 92],⟨areaIndex (3,5,7),true,(321/1000)⟩⟩,
   .regular ⟨.polynomial 27,[99, 15, 91],⟨areaIndex (3,5,9),true,(170557/500000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (4,5,9),false,(134639/250000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(77921/250000)⟩⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (0,2,5),true,(328011/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[34],⟨areaIndex (3,4,5),false,(133521/500000)⟩⟩, .regular ⟨.polynomial 32,[30],⟨areaIndex (2,4,5),false,(684141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[92, 102, 25, 129, 29, 113, 26],⟨areaIndex (2,7,8),true,(134301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[93, 103, 26, 130, 18, 40, 7],⟨areaIndex (3,7,8),true,(144409/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(144409/1000000)⟩, ⟨areaIndex (2,7,8),true,(134301/1000000)⟩, ⟨areaIndex (2,4,5),false,(684141/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(133521/500000)⟩, ⟨areaIndex (0,2,5),true,(328011/1000000)⟩, ⟨areaIndex (1,2,5),true,(77921/250000)⟩,
   ⟨areaIndex (4,5,9),false,(134639/250000)⟩, ⟨areaIndex (3,5,9),true,(170557/500000)⟩, ⟨areaIndex (3,5,7),true,(321/1000)⟩,
   ⟨areaIndex (2,5,9),true,(115361/250000)⟩, ⟨areaIndex (2,4,9),true,(285607/1000000)⟩, ⟨areaIndex (1,2,3),true,(77921/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[94, 104, 27, 131, 15, 108, 7],⟨areaIndex (3,8,9),true,(1567/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[94, 118, 124, 30, 22, 21, 110],⟨areaIndex (4,7,8),true,(20671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[90, 43, 117, 119, 19, 138],⟨areaIndex (0,2,7),true,(3221/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[91, 44, 118, 120, 14, 33],⟨areaIndex (1,2,7),true,(63833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[92, 45, 119, 121, 6, 7],⟨areaIndex (4,5,7),false,(450007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[91, 23, 118, 120, 9, 19, 18],⟨areaIndex (0,5,7),true,(372049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[90, 104, 119, 7, 39, 115, 114],⟨areaIndex (3,4,7),true,(33803/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[50, 108, 7, 114, 23, 1],⟨areaIndex (0,5,8),true,(37283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 109, 6, 112, 147, 146, 53],⟨areaIndex (0,1,8),true,(113343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 110, 7, 113, 145, 13, 6],⟨areaIndex (0,2,8),true,(76949/250000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 111],⟨areaIndex (2,3,5),true,(734151/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 30, 128],⟨areaIndex (0,2,3),true,(409729/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(409729/1000000)⟩, ⟨areaIndex (2,3,5),true,(734151/1000000)⟩, ⟨areaIndex (0,2,8),true,(76949/250000)⟩,
   ⟨areaIndex (0,1,8),true,(113343/1000000)⟩, ⟨areaIndex (0,5,8),true,(37283/250000)⟩, ⟨areaIndex (3,4,7),true,(33803/250000)⟩,
   ⟨areaIndex (0,5,7),true,(372049/1000000)⟩, ⟨areaIndex (4,5,7),false,(450007/1000000)⟩, ⟨areaIndex (1,2,7),true,(63833/500000)⟩,
   ⟨areaIndex (0,2,7),true,(3221/15625)⟩, ⟨areaIndex (4,7,8),true,(20671/200000)⟩, ⟨areaIndex (3,8,9),true,(1567/10000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[143, 4, 116],⟨areaIndex (0,4,5),true,(83783/250000)⟩⟩, .regular ⟨.polynomial 1,[7, 142, 113],⟨areaIndex (0,5,9),true,(558049/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 137, 131],⟨areaIndex (1,2,3),true,(156833/500000)⟩⟩, .regular ⟨.polynomial 37,[132, 130, 8],⟨areaIndex (2,3,4),true,(80303/250000)⟩⟩,
   .regular ⟨.polynomial 48,[123, 16, 117],⟨areaIndex (3,5,7),true,(330409/1000000)⟩⟩, .regular ⟨.polynomial 38,[124, 16, 116],⟨areaIndex (3,5,9),true,(3427/10000)⟩⟩,
   .regular ⟨.polynomial 49,[122, 16, 119],⟨areaIndex (4,5,7),true,(57871/200000)⟩⟩, .regular ⟨.polynomial 4,[7, 134, 155, 136, 107],⟨areaIndex (0,2,7),true,(103361/500000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 136, 25, 4, 72],⟨areaIndex (1,2,4),true,(152469/500000)⟩⟩, .regular ⟨.polynomial 5,[6, 136, 0, 138, 109],⟨areaIndex (1,2,7),true,(131521/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 137, 139, 138, 110],⟨areaIndex (2,5,7),true,(137849/500000)⟩⟩, .regular ⟨.polynomial 50,[159, 4, 10, 138, 25],⟨areaIndex (0,4,7),true,(141749/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(141749/500000)⟩, ⟨areaIndex (2,5,7),true,(137849/500000)⟩, ⟨areaIndex (1,2,7),true,(131521/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(152469/500000)⟩, ⟨areaIndex (0,2,7),true,(103361/500000)⟩, ⟨areaIndex (4,5,7),true,(57871/200000)⟩,
   ⟨areaIndex (3,5,9),true,(3427/10000)⟩, ⟨areaIndex (3,5,7),true,(330409/1000000)⟩, ⟨areaIndex (2,3,4),true,(80303/250000)⟩,
   ⟨areaIndex (1,2,3),true,(156833/500000)⟩, ⟨areaIndex (0,5,9),true,(558049/1000000)⟩, ⟨areaIndex (0,4,5),true,(83783/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[11, 123, 10, 128, 30],⟨areaIndex (0,5,8),true,(77119/500000)⟩⟩, .regular ⟨.polynomial 41,[9, 0, 136, 15, 14, 156, 27],⟨areaIndex (0,3,8),true,(42811/200000)⟩⟩,
   .regular ⟨.polynomial 11,[124, 162, 38, 141, 155, 46, 112],⟨areaIndex (0,7,8),true,(122881/500000)⟩⟩, .regular ⟨.polynomial 42,[134, 37, 126, 11, 9, 47, 29],⟨areaIndex (3,8,9),true,(166699/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[167, 135, 159, 152, 19, 139, 124],⟨areaIndex (1,4,8),true,(47589/500000)⟩⟩, .regular ⟨.polynomial 14,[165, 136, 160, 18, 19, 140, 125],⟨areaIndex (2,4,8),true,(84771/500000)⟩⟩,
   .regular ⟨.polynomial 44,[170, 130, 153, 16, 75, 12, 120],⟨areaIndex (0,3,7),true,(115381/1000000)⟩⟩, .regular ⟨.polynomial 45,[15, 131, 142, 144, 147, 136, 83],⟨areaIndex (4,7,9),true,(25039/250000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 1, 149],⟨areaIndex (0,2,3),true,(415103/1000000)⟩⟩, .regular ⟨.polynomial 46,[7, 8, 140],⟨areaIndex (0,3,5),true,(461293/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[165, 9, 138],⟨areaIndex (0,4,5),true,(170119/500000)⟩⟩, .regular ⟨.polynomial 51,[11, 164, 3],⟨areaIndex (0,4,9),true,(238327/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(238327/500000)⟩, ⟨areaIndex (0,4,5),true,(170119/500000)⟩, ⟨areaIndex (0,3,5),true,(461293/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(415103/1000000)⟩, ⟨areaIndex (4,7,9),true,(25039/250000)⟩, ⟨areaIndex (0,3,7),true,(115381/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(84771/500000)⟩, ⟨areaIndex (1,4,8),true,(47589/500000)⟩, ⟨areaIndex (3,8,9),true,(166699/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(122881/500000)⟩, ⟨areaIndex (0,3,8),true,(42811/200000)⟩, ⟨areaIndex (0,5,8),true,(77119/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[9, 165, 134],⟨areaIndex (0,8,9),true,(215881/500000)⟩⟩, .regular ⟨.polynomial 47,[152, 150, 5],⟨areaIndex (2,4,9),true,(71539/250000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 151, 138],⟨areaIndex (2,5,9),true,(230849/500000)⟩⟩, .regular ⟨.polynomial 27,[146, 11, 138],⟨areaIndex (3,5,9),true,(352699/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (4,5,9),false,(269151/500000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (0,2,5),true,(170119/500000)⟩⟩,
   .regular ⟨.polynomial 31,[31],⟨areaIndex (3,4,5),false,(265849/1000000)⟩⟩, .regular ⟨.polynomial 32,[27],⟨areaIndex (2,4,5),false,(169697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[138, 148, 19, 175, 24, 159, 21],⟨areaIndex (2,7,8),true,(67401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[139, 149, 20, 176, 14, 38, 28],⟨areaIndex (3,7,8),true,(150343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[139, 163, 169, 24, 17, 16, 155],⟨areaIndex (4,7,8),true,(25887/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[135, 40, 162, 164, 14, 183],⟨areaIndex (0,2,7),true,(41573/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(41573/200000)⟩, ⟨areaIndex (4,7,8),true,(25887/250000)⟩, ⟨areaIndex (3,7,8),true,(150343/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(67401/500000)⟩, ⟨areaIndex (2,4,5),false,(169697/250000)⟩, ⟨areaIndex (3,4,5),false,(265849/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(170119/500000)⟩, ⟨areaIndex (4,5,9),false,(269151/500000)⟩, ⟨areaIndex (3,5,9),true,(352699/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(230849/500000)⟩, ⟨areaIndex (2,4,9),true,(71539/250000)⟩, ⟨areaIndex (0,8,9),true,(215881/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[136, 41, 163, 165, 4, 5],⟨areaIndex (4,5,7),false,(111669/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[135, 17, 162, 164, 7, 14, 35],⟨areaIndex (0,5,7),true,(193273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[134, 148, 163, 5, 34, 159, 158],⟨areaIndex (3,4,7),true,(68113/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[94, 152, 5, 158, 17, 1],⟨areaIndex (0,5,8),true,(157209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 153, 5, 156, 188, 10, 4],⟨areaIndex (0,2,8),true,(78101/250000)⟩⟩, .regular ⟨.polynomial 33,[8, 154],⟨areaIndex (2,3,5),true,(183663/250000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 23, 171],⟨areaIndex (0,2,3),true,(208123/500000)⟩⟩, .regular ⟨.polynomial 35,[186, 3, 159],⟨areaIndex (0,4,5),true,(343209/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 185, 156],⟨areaIndex (0,5,9),true,(286273/500000)⟩⟩, .regular ⟨.polynomial 37,[174, 172, 6],⟨areaIndex (2,3,4),true,(161113/500000)⟩⟩,
   .regular ⟨.polynomial 48,[165, 12, 159],⟨areaIndex (3,5,7),true,(336343/1000000)⟩⟩, .regular ⟨.polynomial 49,[163, 12, 160],⟨areaIndex (4,5,7),true,(72387/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(72387/250000)⟩, ⟨areaIndex (3,5,7),true,(336343/1000000)⟩, ⟨areaIndex (2,3,4),true,(161113/500000)⟩,
   ⟨areaIndex (0,5,9),true,(286273/500000)⟩, ⟨areaIndex (0,4,5),true,(343209/1000000)⟩, ⟨areaIndex (0,2,3),true,(208123/500000)⟩,
   ⟨areaIndex (2,3,5),true,(183663/250000)⟩, ⟨areaIndex (0,2,8),true,(78101/250000)⟩, ⟨areaIndex (0,5,8),true,(157209/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(68113/500000)⟩, ⟨areaIndex (0,5,7),true,(193273/500000)⟩, ⟨areaIndex (4,5,7),false,(111669/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 4,[5, 175, 196, 177, 148],⟨areaIndex (0,2,7),true,(52027/250000)⟩⟩, .regular ⟨.polynomial 6,[7, 176, 178, 177, 149],⟨areaIndex (2,5,7),true,(68951/250000)⟩⟩,
   .regular ⟨.polynomial 50,[198, 2, 6, 177, 18],⟨areaIndex (0,4,7),true,(287/1000)⟩⟩, .regular ⟨.polynomial 40,[7, 162, 6, 167, 22],⟨areaIndex (0,5,8),true,(15821/100000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 0, 175, 11, 10, 195, 20],⟨areaIndex (0,3,8),true,(218559/1000000)⟩⟩, .regular ⟨.polynomial 11,[163, 201, 28, 180, 194, 35, 151],⟨areaIndex (0,7,8),true,(247453/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[173, 28, 165, 8, 26, 36, 22],⟨areaIndex (3,8,9),true,(171447/1000000)⟩⟩, .regular ⟨.polynomial 14,[203, 174, 198, 13, 14, 178, 163],⟨areaIndex (2,4,8),true,(85041/500000)⟩⟩,
   .regular ⟨.polynomial 52,[199, 28, 31, 179, 32, 175, 164],⟨areaIndex (4,8,9),true,(16657/125000)⟩⟩, .regular ⟨.polynomial 44,[209, 169, 192, 12, 114, 29, 159],⟨areaIndex (0,3,7),true,(14761/125000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 170, 181, 183, 186, 175, 122],⟨areaIndex (4,7,9),true,(5013/50000)⟩⟩, .regular ⟨.polynomial 18,[10, 1, 188],⟨areaIndex (0,2,3),true,(104799/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(104799/250000)⟩, ⟨areaIndex (4,7,9),true,(5013/50000)⟩, ⟨areaIndex (0,3,7),true,(14761/125000)⟩,
   ⟨areaIndex (4,8,9),true,(16657/125000)⟩, ⟨areaIndex (2,4,8),true,(85041/500000)⟩, ⟨areaIndex (3,8,9),true,(171447/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(247453/1000000)⟩, ⟨areaIndex (0,3,8),true,(218559/1000000)⟩, ⟨areaIndex (0,5,8),true,(15821/100000)⟩,
   ⟨areaIndex (0,4,7),true,(287/1000)⟩, ⟨areaIndex (2,5,7),true,(68951/250000)⟩, ⟨areaIndex (0,2,7),true,(52027/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 46,[7, 8, 179],⟨areaIndex (0,3,5),true,(469769/1000000)⟩⟩, .regular ⟨.polynomial 20,[204, 9, 177],⟨areaIndex (0,4,5),true,(34421/100000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 203, 3],⟨areaIndex (0,4,9),true,(24013/50000)⟩⟩, .regular ⟨.polynomial 22,[9, 204, 173],⟨areaIndex (0,8,9),true,(433453/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[191, 189, 5],⟨areaIndex (2,4,9),true,(14313/50000)⟩⟩, .regular ⟨.polynomial 27,[184, 10, 176],⟨areaIndex (3,5,9),true,(357447/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[182, 9, 177],⟨areaIndex (4,5,9),true,(39907/125000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,5,9),false,(85093/125000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (0,2,5),true,(34421/100000)⟩⟩, .regular ⟨.polynomial 31,[27],⟨areaIndex (3,4,5),false,(66337/250000)⟩⟩,
   .regular ⟨.polynomial 32,[24],⟨areaIndex (2,4,5),false,(338887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[180, 200, 13, 22, 214, 15, 192],⟨areaIndex (4,7,8),true,(10363/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(10363/100000)⟩, ⟨areaIndex (2,4,5),false,(338887/500000)⟩, ⟨areaIndex (3,4,5),false,(66337/250000)⟩,
   ⟨areaIndex (0,2,5),true,(34421/100000)⟩, ⟨areaIndex (2,5,9),false,(85093/125000)⟩, ⟨areaIndex (4,5,9),true,(39907/125000)⟩,
   ⟨areaIndex (3,5,9),true,(357447/1000000)⟩, ⟨areaIndex (2,4,9),true,(14313/50000)⟩, ⟨areaIndex (0,8,9),true,(433453/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(24013/50000)⟩, ⟨areaIndex (0,4,5),true,(34421/100000)⟩, ⟨areaIndex (0,3,5),true,(469769/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[178, 188, 20, 215, 23, 199, 22],⟨areaIndex (2,7,8),true,(33753/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[179, 189, 21, 216, 15, 34, 26],⟨areaIndex (3,7,8),true,(76609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[174, 35, 201, 203, 14, 222],⟨areaIndex (0,2,7),true,(41747/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[175, 36, 202, 204, 4, 5],⟨areaIndex (4,5,7),false,(445987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[174, 17, 201, 203, 7, 14, 31],⟨areaIndex (0,5,7),true,(98189/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[173, 187, 202, 4, 31, 198, 197],⟨areaIndex (3,4,7),true,(68209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[133, 191, 4, 197, 17, 1],⟨areaIndex (0,5,8),true,(39983/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 192, 7, 195, 227, 10, 4],⟨areaIndex (0,2,8),true,(157/500)⟩⟩,
   .regular ⟨.polynomial 33,[7, 193],⟨areaIndex (2,3,5),true,(367431/500000)⟩⟩, .regular ⟨.polynomial 34,[6, 23, 210],⟨areaIndex (0,2,3),true,(419823/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[29, 3, 201],⟨areaIndex (0,3,5),true,(471491/1000000)⟩⟩, .regular ⟨.polynomial 35,[226, 4, 199],⟨areaIndex (0,4,5),true,(86483/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(86483/250000)⟩, ⟨areaIndex (0,3,5),true,(471491/1000000)⟩, ⟨areaIndex (0,2,3),true,(419823/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(367431/500000)⟩, ⟨areaIndex (0,2,8),true,(157/500)⟩, ⟨areaIndex (0,5,8),true,(39983/250000)⟩,
   ⟨areaIndex (3,4,7),true,(68209/500000)⟩, ⟨areaIndex (0,5,7),true,(98189/250000)⟩, ⟨areaIndex (4,5,7),false,(445987/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(41747/200000)⟩, ⟨areaIndex (3,7,8),true,(76609/500000)⟩, ⟨areaIndex (2,7,8),true,(33753/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 1,[7, 225, 196],⟨areaIndex (0,5,9),true,(144689/250000)⟩⟩, .regular ⟨.polynomial 37,[214, 212, 7],⟨areaIndex (2,3,4),true,(161209/500000)⟩⟩,
   .regular ⟨.polynomial 48,[205, 12, 199],⟨areaIndex (3,5,7),true,(169609/500000)⟩⟩, .regular ⟨.polynomial 49,[203, 15, 200],⟨areaIndex (4,5,7),true,(28963/100000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 215, 236, 217, 188],⟨areaIndex (0,2,7),true,(208869/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 216, 218, 217, 189],⟨areaIndex (2,5,7),true,(275849/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[238, 2, 6, 217, 19],⟨areaIndex (0,4,7),true,(287871/1000000)⟩⟩, .regular ⟨.polynomial 55,[8, 204, 14, 210, 146],⟨areaIndex (0,5,8),true,(40063/250000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 0, 215, 12, 11, 235, 21],⟨areaIndex (0,3,8),true,(4403/20000)⟩⟩, .regular ⟨.polynomial 11,[203, 241, 29, 220, 234, 37, 191],⟨areaIndex (0,7,8),true,(30991/125000)⟩⟩,
   .regular ⟨.polynomial 42,[213, 29, 205, 8, 28, 38, 23],⟨areaIndex (3,8,9),true,(173217/1000000)⟩⟩, .regular ⟨.polynomial 14,[243, 214, 238, 14, 15, 218, 203],⟨areaIndex (2,4,8),true,(170273/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(170273/1000000)⟩, ⟨areaIndex (3,8,9),true,(173217/1000000)⟩, ⟨areaIndex (0,7,8),true,(30991/125000)⟩,
   ⟨areaIndex (0,3,8),true,(4403/20000)⟩, ⟨areaIndex (0,5,8),true,(40063/250000)⟩, ⟨areaIndex (0,4,7),true,(287871/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(275849/1000000)⟩, ⟨areaIndex (0,2,7),true,(208869/1000000)⟩, ⟨areaIndex (4,5,7),true,(28963/100000)⟩,
   ⟨areaIndex (3,5,7),true,(169609/500000)⟩, ⟨areaIndex (2,3,4),true,(161209/500000)⟩, ⟨areaIndex (0,5,9),true,(144689/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 52,[239, 30, 32, 219, 33, 215, 204],⟨areaIndex (4,8,9),true,(134317/1000000)⟩⟩, .regular ⟨.polynomial 44,[249, 209, 232, 12, 154, 31, 199],⟨areaIndex (0,3,7),true,(29827/250000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 210, 225, 32, 227, 31, 30],⟨areaIndex (3,4,7),true,(27299/200000)⟩⟩, .regular ⟨.polynomial 45,[13, 211, 222, 224, 227, 216, 163],⟨areaIndex (4,7,9),true,(100279/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 2, 229],⟨areaIndex (0,2,3),true,(421177/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 9, 220],⟨areaIndex (0,3,5),true,(236701/500000)⟩⟩,
   .regular ⟨.polynomial 20,[245, 10, 218],⟨areaIndex (0,4,5),true,(86563/250000)⟩⟩, .regular ⟨.polynomial 51,[12, 244, 3],⟨areaIndex (0,4,9),true,(9623/20000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 245, 214],⟨areaIndex (0,8,9),true,(54241/125000)⟩⟩, .regular ⟨.polynomial 24,[234, 232, 6],⟨areaIndex (2,3,4),true,(64499/200000)⟩⟩,
   .regular ⟨.polynomial 47,[233, 231, 6],⟨areaIndex (2,4,9),true,(286279/1000000)⟩⟩, .regular ⟨.polynomial 27,[226, 12, 218],⟨areaIndex (3,5,9),true,(359217/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(359217/1000000)⟩, ⟨areaIndex (2,4,9),true,(286279/1000000)⟩, ⟨areaIndex (2,3,4),true,(64499/200000)⟩,
   ⟨areaIndex (0,8,9),true,(54241/125000)⟩, ⟨areaIndex (0,4,9),true,(9623/20000)⟩, ⟨areaIndex (0,4,5),true,(86563/250000)⟩,
   ⟨areaIndex (0,3,5),true,(236701/500000)⟩, ⟨areaIndex (0,2,3),true,(421177/1000000)⟩, ⟨areaIndex (4,7,9),true,(100279/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(27299/200000)⟩, ⟨areaIndex (0,3,7),true,(29827/250000)⟩, ⟨areaIndex (4,8,9),true,(134317/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 53,[224, 11, 219],⟨areaIndex (4,5,9),true,(320317/1000000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,5,9),false,(679683/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (0,2,5),true,(86563/250000)⟩⟩, .regular ⟨.polynomial 31,[30],⟨areaIndex (3,4,5),false,(132569/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(135501/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[222, 242, 15, 24, 256, 17, 234],⟨areaIndex (4,7,8),true,(51883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[220, 230, 22, 257, 25, 241, 24],⟨areaIndex (2,7,8),true,(67563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[221, 231, 23, 258, 17, 16, 28],⟨areaIndex (3,7,8),true,(154497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[216, 17, 243, 245, 15, 264],⟨areaIndex (0,2,7),true,(52289/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[217, 18, 244, 246, 4, 5],⟨areaIndex (4,5,7),false,(445787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[216, 18, 243, 245, 7, 15, 33],⟨areaIndex (0,5,7),true,(98921/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[174, 232, 3, 238, 17, 0],⟨areaIndex (0,5,8),true,(161149/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(161149/1000000)⟩, ⟨areaIndex (0,5,7),true,(98921/250000)⟩, ⟨areaIndex (4,5,7),false,(445787/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(52289/250000)⟩, ⟨areaIndex (3,7,8),true,(154497/1000000)⟩, ⟨areaIndex (2,7,8),true,(67563/500000)⟩,
   ⟨areaIndex (4,7,8),true,(51883/500000)⟩, ⟨areaIndex (2,4,5),false,(135501/200000)⟩, ⟨areaIndex (3,4,5),false,(132569/500000)⟩,
   ⟨areaIndex (0,2,5),true,(86563/250000)⟩, ⟨areaIndex (2,5,9),false,(679683/1000000)⟩, ⟨areaIndex (4,5,9),true,(320317/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 233, 6, 236, 268, 9, 3],⟨areaIndex (0,2,8),true,(314799/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 234],⟨areaIndex (2,3,5),true,(11484/15625)⟩⟩,
   .regular ⟨.polynomial 34,[5, 24, 251],⟨areaIndex (0,2,3),true,(52683/125000)⟩⟩, .regular ⟨.polynomial 54,[30, 3, 242],⟨areaIndex (0,3,5),true,(474299/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[267, 4, 240],⟨areaIndex (0,4,5),true,(347149/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 266, 237],⟨areaIndex (0,5,9),true,(145421/250000)⟩⟩,
   .regular ⟨.polynomial 48,[245, 10, 239],⟨areaIndex (3,5,7),true,(340497/1000000)⟩⟩, .regular ⟨.polynomial 49,[243, 13, 240],⟨areaIndex (4,5,7),true,(144883/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 255, 276, 257, 228],⟨areaIndex (0,2,7),true,(209217/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 256, 258, 257, 229],⟨areaIndex (2,5,7),true,(275873/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[278, 2, 5, 257, 17],⟨areaIndex (0,4,7),true,(57653/200000)⟩⟩, .regular ⟨.polynomial 55,[7, 244, 12, 250, 186],⟨areaIndex (0,5,8),true,(32263/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(32263/200000)⟩, ⟨areaIndex (0,4,7),true,(57653/200000)⟩, ⟨areaIndex (2,5,7),true,(275873/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(209217/1000000)⟩, ⟨areaIndex (4,5,7),true,(144883/500000)⟩, ⟨areaIndex (3,5,7),true,(340497/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(145421/250000)⟩, ⟨areaIndex (0,4,5),true,(347149/1000000)⟩, ⟨areaIndex (0,3,5),true,(474299/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(52683/125000)⟩, ⟨areaIndex (2,3,5),true,(11484/15625)⟩, ⟨areaIndex (0,2,8),true,(314799/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 41,[26, 0, 255, 11, 10, 275, 19],⟨areaIndex (0,3,8),true,(220887/1000000)⟩⟩, .regular ⟨.polynomial 11,[243, 281, 28, 260, 274, 37, 231],⟨areaIndex (0,7,8),true,(248069/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[253, 27, 245, 28, 26, 38, 21],⟨areaIndex (3,8,9),true,(34769/200000)⟩⟩, .regular ⟨.polynomial 14,[283, 254, 278, 13, 14, 258, 243],⟨areaIndex (2,4,8),true,(17037/100000)⟩⟩,
   .regular ⟨.polynomial 52,[279, 28, 31, 259, 32, 255, 244],⟨areaIndex (4,8,9),true,(16831/125000)⟩⟩, .regular ⟨.polynomial 44,[289, 249, 272, 11, 194, 29, 239],⟨areaIndex (0,3,7),true,(59911/500000)⟩⟩,
   .regular ⟨.polynomial 17,[32, 250, 265, 30, 267, 29, 28],⟨areaIndex (3,4,7),true,(68553/500000)⟩⟩, .regular ⟨.polynomial 45,[33, 251, 262, 264, 267, 256, 203],⟨areaIndex (4,7,9),true,(100287/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 2, 269],⟨areaIndex (0,2,3),true,(422039/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 9, 260],⟨areaIndex (0,3,5),true,(237601/500000)⟩⟩,
   .regular ⟨.polynomial 20,[285, 10, 258],⟨areaIndex (0,4,5),true,(69463/200000)⟩⟩, .regular ⟨.polynomial 51,[12, 284, 3],⟨areaIndex (0,4,9),true,(30097/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(30097/62500)⟩, ⟨areaIndex (0,4,5),true,(69463/200000)⟩, ⟨areaIndex (0,3,5),true,(237601/500000)⟩,
   ⟨areaIndex (0,2,3),true,(422039/1000000)⟩, ⟨areaIndex (4,7,9),true,(100287/1000000)⟩, ⟨areaIndex (3,4,7),true,(68553/500000)⟩,
   ⟨areaIndex (0,3,7),true,(59911/500000)⟩, ⟨areaIndex (4,8,9),true,(16831/125000)⟩, ⟨areaIndex (2,4,8),true,(17037/100000)⟩,
   ⟨areaIndex (3,8,9),true,(34769/200000)⟩, ⟨areaIndex (0,7,8),true,(248069/1000000)⟩, ⟨areaIndex (0,3,8),true,(220887/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[10, 285, 254],⟨areaIndex (0,8,9),true,(434069/1000000)⟩⟩, .regular ⟨.polynomial 24,[274, 272, 6],⟨areaIndex (2,3,4),true,(161553/500000)⟩⟩,
   .regular ⟨.polynomial 47,[273, 271, 6],⟨areaIndex (2,4,9),true,(286287/1000000)⟩⟩, .regular ⟨.polynomial 27,[266, 12, 258],⟨areaIndex (3,5,9),true,(71969/200000)⟩⟩,
   .regular ⟨.polynomial 53,[264, 11, 259],⟨areaIndex (4,5,9),true,(40081/125000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,5,9),false,(84919/125000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (0,2,5),true,(69463/200000)⟩⟩, .regular ⟨.polynomial 31,[29],⟨areaIndex (3,4,5),false,(4141/15625)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(338447/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[262, 282, 15, 24, 296, 17, 274],⟨areaIndex (4,7,8),true,(51913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[260, 270, 22, 297, 25, 281, 24],⟨areaIndex (2,7,8),true,(135179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[261, 271, 23, 298, 17, 16, 28],⟨areaIndex (3,7,8),true,(15517/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(15517/100000)⟩, ⟨areaIndex (2,7,8),true,(135179/1000000)⟩, ⟨areaIndex (4,7,8),true,(51913/500000)⟩,
   ⟨areaIndex (2,4,5),false,(338447/500000)⟩, ⟨areaIndex (3,4,5),false,(4141/15625)⟩, ⟨areaIndex (0,2,5),true,(69463/200000)⟩,
   ⟨areaIndex (2,5,9),false,(84919/125000)⟩, ⟨areaIndex (4,5,9),true,(40081/125000)⟩, ⟨areaIndex (3,5,9),true,(71969/200000)⟩,
   ⟨areaIndex (2,4,9),true,(286287/1000000)⟩, ⟨areaIndex (2,3,4),true,(161553/500000)⟩, ⟨areaIndex (0,8,9),true,(434069/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[256, 17, 283, 285, 15, 304],⟨areaIndex (0,2,7),true,(10467/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[257, 18, 284, 286, 4, 5],⟨areaIndex (4,5,7),false,(111353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[256, 18, 283, 285, 7, 15, 32],⟨areaIndex (0,5,7),true,(49643/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[214, 272, 3, 278, 17, 0],⟨areaIndex (0,5,8),true,(161753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 273, 6, 276, 308, 9, 3],⟨areaIndex (0,2,8),true,(315257/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 274],⟨areaIndex (2,3,5),true,(735029/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 24, 291],⟨areaIndex (0,2,3),true,(211081/500000)⟩⟩, .regular ⟨.polynomial 54,[30, 3, 282],⟨areaIndex (0,3,5),true,(11891/25000)⟩⟩,
   .regular ⟨.polynomial 35,[307, 4, 280],⟨areaIndex (0,4,5),true,(347753/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 306, 277],⟨areaIndex (0,5,9),true,(72893/125000)⟩⟩,
   .regular ⟨.polynomial 48,[285, 10, 279],⟨areaIndex (3,5,7),true,(34117/100000)⟩⟩, .regular ⟨.polynomial 49,[283, 13, 280],⟨areaIndex (4,5,7),true,(144913/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(144913/500000)⟩, ⟨areaIndex (3,5,7),true,(34117/100000)⟩, ⟨areaIndex (0,5,9),true,(72893/125000)⟩,
   ⟨areaIndex (0,4,5),true,(347753/1000000)⟩, ⟨areaIndex (0,3,5),true,(11891/25000)⟩, ⟨areaIndex (0,2,3),true,(211081/500000)⟩,
   ⟨areaIndex (2,3,5),true,(735029/1000000)⟩, ⟨areaIndex (0,2,8),true,(315257/1000000)⟩, ⟨areaIndex (0,5,8),true,(161753/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(49643/125000)⟩, ⟨areaIndex (4,5,7),false,(111353/250000)⟩, ⟨areaIndex (0,2,7),true,(10467/50000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 4,[5, 295, 316, 297, 268],⟨areaIndex (0,2,7),true,(104683/500000)⟩⟩, .regular ⟨.polynomial 6,[7, 296, 298, 297, 269],⟨areaIndex (2,5,7),true,(55177/200000)⟩⟩,
   .regular ⟨.polynomial 50,[318, 2, 5, 297, 17],⟨areaIndex (0,4,7),true,(144329/500000)⟩⟩, .regular ⟨.polynomial 55,[7, 284, 12, 290, 226],⟨areaIndex (0,5,8),true,(32367/200000)⟩⟩,
   .regular ⟨.polynomial 41,[26, 0, 295, 11, 10, 315, 19],⟨areaIndex (0,3,8),true,(4431/20000)⟩⟩, .regular ⟨.polynomial 11,[283, 321, 28, 300, 314, 37, 271],⟨areaIndex (0,7,8),true,(6203/25000)⟩⟩,
   .regular ⟨.polynomial 42,[293, 27, 285, 28, 26, 38, 21],⟨areaIndex (3,8,9),true,(21787/125000)⟩⟩, .regular ⟨.polynomial 14,[323, 294, 318, 13, 14, 298, 283],⟨areaIndex (2,4,8),true,(21303/125000)⟩⟩,
   .regular ⟨.polynomial 52,[319, 28, 31, 299, 32, 295, 284],⟨areaIndex (4,8,9),true,(33693/250000)⟩⟩, .regular ⟨.polynomial 44,[329, 289, 312, 11, 234, 29, 279],⟨areaIndex (0,3,7),true,(60023/500000)⟩⟩,
   .regular ⟨.polynomial 17,[32, 290, 305, 30, 307, 29, 28],⟨areaIndex (3,4,7),true,(137387/1000000)⟩⟩, .regular ⟨.polynomial 45,[33, 291, 302, 304, 307, 296, 243],⟨areaIndex (4,7,9),true,(2007/20000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(2007/20000)⟩, ⟨areaIndex (3,4,7),true,(137387/1000000)⟩, ⟨areaIndex (0,3,7),true,(60023/500000)⟩,
   ⟨areaIndex (4,8,9),true,(33693/250000)⟩, ⟨areaIndex (2,4,8),true,(21303/125000)⟩, ⟨areaIndex (3,8,9),true,(21787/125000)⟩,
   ⟨areaIndex (0,7,8),true,(6203/25000)⟩, ⟨areaIndex (0,3,8),true,(4431/20000)⟩, ⟨areaIndex (0,5,8),true,(32367/200000)⟩,
   ⟨areaIndex (0,4,7),true,(144329/500000)⟩, ⟨areaIndex (2,5,7),true,(55177/200000)⟩, ⟨areaIndex (0,2,7),true,(104683/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 18,[11, 2, 309],⟨areaIndex (0,2,3),true,(105603/250000)⟩⟩, .regular ⟨.polynomial 46,[8, 9, 300],⟨areaIndex (0,3,5),true,(95277/200000)⟩⟩,
   .regular ⟨.polynomial 20,[325, 10, 298],⟨areaIndex (0,4,5),true,(69567/200000)⟩⟩, .regular ⟨.polynomial 51,[12, 324, 3],⟨areaIndex (0,4,9),true,(60251/125000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 325, 294],⟨areaIndex (0,8,9),true,(10853/25000)⟩⟩, .regular ⟨.polynomial 24,[314, 312, 6],⟨areaIndex (2,3,4),true,(323387/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[313, 311, 6],⟨areaIndex (2,4,9),true,(5727/20000)⟩⟩, .regular ⟨.polynomial 27,[306, 12, 298],⟨areaIndex (3,5,9),true,(45037/125000)⟩⟩,
   .regular ⟨.polynomial 53,[304, 11, 299],⟨areaIndex (4,5,9),true,(80193/250000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,5,9),false,(169807/250000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (0,2,5),true,(69567/200000)⟩⟩, .regular ⟨.polynomial 31,[29],⟨areaIndex (3,4,5),false,(264971/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(264971/1000000)⟩, ⟨areaIndex (0,2,5),true,(69567/200000)⟩, ⟨areaIndex (2,5,9),false,(169807/250000)⟩,
   ⟨areaIndex (4,5,9),true,(80193/250000)⟩, ⟨areaIndex (3,5,9),true,(45037/125000)⟩, ⟨areaIndex (2,4,9),true,(5727/20000)⟩,
   ⟨areaIndex (2,3,4),true,(323387/1000000)⟩, ⟨areaIndex (0,8,9),true,(10853/25000)⟩, ⟨areaIndex (0,4,9),true,(60251/125000)⟩,
   ⟨areaIndex (0,4,5),true,(69567/200000)⟩, ⟨areaIndex (0,3,5),true,(95277/200000)⟩, ⟨areaIndex (0,2,3),true,(105603/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(676613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[302, 322, 15, 24, 336, 17, 314],⟨areaIndex (4,7,8),true,(51927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[300, 310, 22, 337, 25, 321, 24],⟨areaIndex (2,7,8),true,(135201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[301, 311, 23, 338, 17, 16, 28],⟨areaIndex (3,7,8),true,(31097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[296, 17, 323, 325, 15, 344],⟨areaIndex (0,2,7),true,(209419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[297, 18, 324, 326, 4, 5],⟨areaIndex (4,5,7),false,(445239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[296, 18, 323, 325, 7, 15, 32],⟨areaIndex (0,5,7),true,(49733/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[254, 312, 3, 318, 17, 0],⟨areaIndex (0,5,8),true,(81053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 313, 6, 316, 348, 9, 3],⟨areaIndex (0,2,8),true,(19717/62500)⟩⟩, .regular ⟨.polynomial 33,[6, 314],⟨areaIndex (2,3,5),true,(735051/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 24, 331],⟨areaIndex (0,2,3),true,(84493/200000)⟩⟩, .regular ⟨.polynomial 54,[30, 3, 322],⟨areaIndex (0,3,5),true,(29791/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(29791/62500)⟩, ⟨areaIndex (0,2,3),true,(84493/200000)⟩, ⟨areaIndex (2,3,5),true,(735051/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(19717/62500)⟩, ⟨areaIndex (0,5,8),true,(81053/500000)⟩, ⟨areaIndex (0,5,7),true,(49733/125000)⟩,
   ⟨areaIndex (4,5,7),false,(445239/1000000)⟩, ⟨areaIndex (0,2,7),true,(209419/1000000)⟩, ⟨areaIndex (3,7,8),true,(31097/200000)⟩,
   ⟨areaIndex (2,7,8),true,(135201/1000000)⟩, ⟨areaIndex (4,7,8),true,(51927/500000)⟩, ⟨areaIndex (2,4,5),false,(676613/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 35,[347, 4, 320],⟨areaIndex (0,4,5),true,(174053/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 346, 317],⟨areaIndex (0,5,9),true,(72983/125000)⟩⟩,
   .regular ⟨.polynomial 48,[325, 10, 319],⟨areaIndex (3,5,7),true,(68297/200000)⟩⟩, .regular ⟨.polynomial 49,[323, 13, 320],⟨areaIndex (4,5,7),true,(144927/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 335, 356, 337, 308],⟨areaIndex (0,2,7),true,(20943/100000)⟩⟩, .regular ⟨.polynomial 6,[7, 336, 338, 337, 309],⟨areaIndex (2,5,7),true,(275889/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[358, 2, 5, 337, 17],⟨areaIndex (0,4,7),true,(5777/20000)⟩⟩, .regular ⟨.polynomial 55,[7, 324, 12, 330, 266],⟨areaIndex (0,5,8),true,(162157/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[26, 0, 335, 11, 10, 355, 19],⟨areaIndex (0,3,8),true,(27737/125000)⟩⟩, .regular ⟨.polynomial 11,[323, 361, 28, 340, 354, 37, 311],⟨areaIndex (0,7,8),true,(124071/500000)⟩⟩,
   .regular ⟨.polynomial 42,[333, 27, 325, 28, 26, 38, 21],⟨areaIndex (3,8,9),true,(87279/500000)⟩⟩, .regular ⟨.polynomial 14,[363, 334, 358, 13, 14, 338, 323],⟨areaIndex (2,4,8),true,(170449/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(170449/1000000)⟩, ⟨areaIndex (3,8,9),true,(87279/500000)⟩, ⟨areaIndex (0,7,8),true,(124071/500000)⟩,
   ⟨areaIndex (0,3,8),true,(27737/125000)⟩, ⟨areaIndex (0,5,8),true,(162157/1000000)⟩, ⟨areaIndex (0,4,7),true,(5777/20000)⟩,
   ⟨areaIndex (2,5,7),true,(275889/1000000)⟩, ⟨areaIndex (0,2,7),true,(20943/100000)⟩, ⟨areaIndex (4,5,7),true,(144927/500000)⟩,
   ⟨areaIndex (3,5,7),true,(68297/200000)⟩, ⟨areaIndex (0,5,9),true,(72983/125000)⟩, ⟨areaIndex (0,4,5),true,(174053/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 52,[359, 28, 31, 339, 32, 335, 324],⟨areaIndex (4,8,9),true,(134873/1000000)⟩⟩, .regular ⟨.polynomial 44,[369, 329, 352, 11, 274, 29, 319],⟨areaIndex (0,3,7),true,(60087/500000)⟩⟩,
   .regular ⟨.polynomial 17,[32, 330, 345, 30, 347, 29, 28],⟨areaIndex (3,4,7),true,(13753/100000)⟩⟩, .regular ⟨.polynomial 45,[33, 331, 342, 344, 347, 336, 283],⟨areaIndex (4,7,9),true,(100379/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 2, 349],⟨areaIndex (0,2,3),true,(105651/250000)⟩⟩, .regular ⟨.polynomial 46,[8, 9, 340],⟨areaIndex (0,3,5),true,(477053/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[365, 10, 338],⟨areaIndex (0,4,5),true,(348157/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 364, 3],⟨areaIndex (0,4,9),true,(482229/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 365, 334],⟨areaIndex (0,8,9),true,(217071/500000)⟩⟩, .regular ⟨.polynomial 24,[354, 352, 6],⟨areaIndex (2,3,4),true,(32353/100000)⟩⟩,
   .regular ⟨.polynomial 47,[353, 351, 6],⟨areaIndex (2,4,9),true,(286379/1000000)⟩⟩, .regular ⟨.polynomial 27,[346, 12, 338],⟨areaIndex (3,5,9),true,(180279/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(180279/500000)⟩, ⟨areaIndex (2,4,9),true,(286379/1000000)⟩, ⟨areaIndex (2,3,4),true,(32353/100000)⟩,
   ⟨areaIndex (0,8,9),true,(217071/500000)⟩, ⟨areaIndex (0,4,9),true,(482229/1000000)⟩, ⟨areaIndex (0,4,5),true,(348157/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(477053/1000000)⟩, ⟨areaIndex (0,2,3),true,(105651/250000)⟩, ⟨areaIndex (4,7,9),true,(100379/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(13753/100000)⟩, ⟨areaIndex (0,3,7),true,(60087/500000)⟩, ⟨areaIndex (4,8,9),true,(134873/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 53,[344, 11, 339],⟨areaIndex (4,5,9),true,(320873/1000000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,5,9),false,(679127/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (0,2,5),true,(348157/1000000)⟩⟩, .regular ⟨.polynomial 31,[29],⟨areaIndex (3,4,5),false,(264949/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(67647/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[342, 362, 15, 24, 376, 17, 354],⟨areaIndex (4,7,8),true,(103869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[340, 350, 22, 377, 25, 361, 24],⟨areaIndex (2,7,8),true,(135211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[341, 351, 23, 378, 17, 16, 28],⟨areaIndex (3,7,8),true,(38913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[336, 17, 363, 365, 15, 384],⟨areaIndex (0,2,7),true,(10473/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[337, 18, 364, 366, 4, 5],⟨areaIndex (4,5,7),false,(13911/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[336, 18, 363, 365, 7, 15, 32],⟨areaIndex (0,5,7),true,(39827/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[294, 352, 3, 358, 17, 0],⟨areaIndex (0,5,8),true,(32461/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(32461/200000)⟩, ⟨areaIndex (0,5,7),true,(39827/100000)⟩, ⟨areaIndex (4,5,7),false,(13911/31250)⟩,
   ⟨areaIndex (0,2,7),true,(10473/50000)⟩, ⟨areaIndex (3,7,8),true,(38913/250000)⟩, ⟨areaIndex (2,7,8),true,(135211/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(103869/1000000)⟩, ⟨areaIndex (2,4,5),false,(67647/100000)⟩, ⟨areaIndex (3,4,5),false,(264949/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(348157/1000000)⟩, ⟨areaIndex (2,5,9),false,(679127/1000000)⟩, ⟨areaIndex (4,5,9),true,(320873/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 353, 6, 356, 388, 9, 3],⟨areaIndex (0,2,8),true,(63119/200000)⟩⟩, .regular ⟨.polynomial 33,[6, 354],⟨areaIndex (2,3,5),true,(735061/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[29, 2, 361],⟨areaIndex (0,3,5),true,(477201/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 384, 355],⟨areaIndex (0,5,9),true,(58427/100000)⟩⟩,
   .regular ⟨.polynomial 55,[1, 357, 5, 363, 299],⟨areaIndex (0,5,8),true,(162333/1000000)⟩⟩, .regular ⟨.polynomial 42,[364, 18, 356, 19, 17, 29, 12],⟨areaIndex (3,8,9),true,(87349/500000)⟩⟩,
   .regular ⟨.polynomial 14,[394, 365, 389, 4, 5, 369, 354],⟨areaIndex (2,4,8),true,(170463/1000000)⟩⟩, .regular ⟨.polynomial 52,[390, 19, 22, 370, 23, 366, 355],⟨areaIndex (4,8,9),true,(134927/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 360, 375, 20, 377, 19, 18],⟨areaIndex (3,4,7),true,(137619/1000000)⟩⟩, .regular ⟨.polynomial 45,[23, 361, 372, 374, 377, 366, 313],⟨areaIndex (4,7,9),true,(100393/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[393, 5, 366],⟨areaIndex (0,4,5),true,(348333/1000000)⟩⟩, .regular ⟨.polynomial 24,[380, 378, 2],⟨areaIndex (2,3,4),true,(323619/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(323619/1000000)⟩, ⟨areaIndex (0,4,5),true,(348333/1000000)⟩, ⟨areaIndex (4,7,9),true,(100393/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(137619/1000000)⟩, ⟨areaIndex (4,8,9),true,(134927/1000000)⟩, ⟨areaIndex (2,4,8),true,(170463/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(87349/500000)⟩, ⟨areaIndex (0,5,8),true,(162333/1000000)⟩, ⟨areaIndex (0,5,9),true,(58427/100000)⟩,
   ⟨areaIndex (0,3,5),true,(477201/1000000)⟩, ⟨areaIndex (2,3,5),true,(735061/1000000)⟩, ⟨areaIndex (0,2,8),true,(63119/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 47,[379, 377, 2],⟨areaIndex (2,4,9),true,(286393/1000000)⟩⟩, .regular ⟨.polynomial 27,[372, 7, 364],⟨areaIndex (3,5,9),true,(180349/500000)⟩⟩,
   .regular ⟨.polynomial 53,[370, 6, 365],⟨areaIndex (4,5,9),true,(320927/1000000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,5,9),false,(679073/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (0,2,5),true,(348333/1000000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (2,4,5),false,(676381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[356, 8, 383, 385, 1, 7, 14],⟨areaIndex (0,5,7),true,(79699/200000)⟩⟩, .regular ⟨.polynomial 1,[0, 400, 371],⟨areaIndex (0,5,9),true,(116899/200000)⟩⟩,
   .regular ⟨.polynomial 42,[379, 7, 371, 8, 6, 13, 2],⟨areaIndex (3,8,9),true,(87389/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 373, 388, 7, 390, 6, 5],⟨areaIndex (3,4,7),true,(137669/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 374, 385, 387, 390, 379, 326],⟨areaIndex (4,7,9),true,(50201/500000)⟩⟩, .regular ⟨.polynomial 24,[392, 390, 1],⟨areaIndex (2,3,4),true,(323669/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(323669/1000000)⟩, ⟨areaIndex (4,7,9),true,(50201/500000)⟩, ⟨areaIndex (3,4,7),true,(137669/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(87389/500000)⟩, ⟨areaIndex (0,5,9),true,(116899/200000)⟩, ⟨areaIndex (0,5,7),true,(79699/200000)⟩,
   ⟨areaIndex (2,4,5),false,(676381/1000000)⟩, ⟨areaIndex (0,2,5),true,(348333/1000000)⟩, ⟨areaIndex (2,5,9),false,(679073/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(320927/1000000)⟩, ⟨areaIndex (3,5,9),true,(180349/500000)⟩, ⟨areaIndex (2,4,9),true,(286393/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 47,[391, 389, 1],⟨areaIndex (2,4,9),true,(143201/500000)⟩⟩, .regular ⟨.polynomial 27,[384, 4, 376],⟨areaIndex (3,5,9),true,(180389/500000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (2,4,5),false,(676331/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(676331/1000000)⟩, ⟨areaIndex (3,5,9),true,(180389/500000)⟩, ⟨areaIndex (2,4,9),true,(143201/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(116899/200000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(676331/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(143201/500000)⟩,
   ⟨areaIndex (3,5,9),true,(180389/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhStage1
