module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(699413/1000000)), ((21139/200000),(201211/500000)), ((464403/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(792809/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((52501/125000),(881851/1000000)), ((119863/1000000),(652827/1000000)), ((39739/200000),(148247/200000)), ((77367/250000),(444261/500000)), ((71/100),(1)), ((119863/1000000),(366681/500000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(956810521/1000000000)⟩, ⟨areaIndex (2,3,4),false,(215236289/250000000)⟩, ⟨areaIndex (1,5,9),false,(97181769659/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(142250593821/250000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(3402097661/3906250000)⟩, ⟨areaIndex (0,1,9),false,(356537412239/500000000000)⟩, ⟨areaIndex (0,1,3),false,(391475287857/500000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(172827404897/500000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956810521/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (215236289/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (97181769659/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (142250593821/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (3402097661/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (356537412239/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (391475287857/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (172827404897/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 1 2 3 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 1 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 8 0 1 4 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 1 2 3 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,9) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,4,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 9 0 2 4 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 4 0 1 7 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,2,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 41, 38],⟨areaIndex (4,7,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 41, 38],⟨areaIndex (4,8,9),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 37, 30],⟨areaIndex (3,5,7),false,(770811/1000000)⟩⟩, .regular ⟨.polynomial 3,[66, 47, 64, 50, 17],⟨areaIndex (1,2,5),true,(13141/125000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 46, 63, 48, 6],⟨areaIndex (0,1,3),true,(100347/500000)⟩⟩, .regular ⟨.polynomial 5,[41, 36, 40, 37, 6],⟨areaIndex (2,5,7),true,(6569/62500)⟩⟩,
   .regular ⟨.polynomial 6,[46, 35, 45, 36, 14],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 43, 62, 3, 12],⟨areaIndex (0,2,5),true,(23701/250000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 23, 2, 29, 5],⟨areaIndex (2,5,8),true,(96413/1000000)⟩⟩, .regular ⟨.polynomial 9,[61, 47, 57, 50, 8],⟨areaIndex (0,1,7),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 35, 47, 40, 8],⟨areaIndex (1,2,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 11,[70, 33, 61, 53, 14],⟨areaIndex (0,3,9),true,(58027/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(58027/500000)⟩, ⟨areaIndex (1,2,8),true,(19871/200000)⟩, ⟨areaIndex (0,1,7),true,(19871/200000)⟩,
   ⟨areaIndex (2,5,8),true,(96413/1000000)⟩, ⟨areaIndex (0,2,5),true,(23701/250000)⟩, ⟨areaIndex (4,8,9),true,(116627/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(6569/62500)⟩, ⟨areaIndex (0,1,3),true,(100347/500000)⟩, ⟨areaIndex (1,2,5),true,(13141/125000)⟩,
   ⟨areaIndex (3,5,7),false,(770811/1000000)⟩, ⟨areaIndex (4,8,9),false,(104461/200000)⟩, ⟨areaIndex (4,7,9),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 50, 60, 51, 25],⟨areaIndex (4,7,9),true,(126899/1000000)⟩⟩, .regular ⟨.polynomial 13,[60, 62, 49, 73, 9, 67, 18],⟨areaIndex (0,2,8),true,(101261/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 74, 53, 68, 56, 65, 20],⟨areaIndex (0,8,9),true,(55427/500000)⟩⟩, .regular ⟨.polynomial 15,[77, 33, 54, 69, 74, 38, 25],⟨areaIndex (1,3,8),true,(5699/50000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 31, 60, 43, 12, 36, 16],⟨areaIndex (1,7,8),true,(24061/250000)⟩⟩, .regular ⟨.polynomial 17,[7, 65, 55],⟨areaIndex (0,1,9),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 18,[69, 3, 11],⟨areaIndex (0,4,9),true,(320481/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 59, 49],⟨areaIndex (1,2,4),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 60, 43],⟨areaIndex (1,3,4),true,(14999/50000)⟩⟩, .regular ⟨.polynomial 21,[61, 4, 37],⟨areaIndex (1,4,7),true,(70561/250000)⟩⟩,
   .regular ⟨.polynomial 22,[52, 13, 39],⟨areaIndex (2,4,5),true,(282413/1000000)⟩⟩, .regular ⟨.polynomial 23,[54, 49, 10],⟨areaIndex (2,4,9),true,(312899/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(312899/1000000)⟩, ⟨areaIndex (2,4,5),true,(282413/1000000)⟩, ⟨areaIndex (1,4,7),true,(70561/250000)⟩,
   ⟨areaIndex (1,3,4),true,(14999/50000)⟩, ⟨areaIndex (1,2,4),true,(57071/200000)⟩, ⟨areaIndex (0,4,9),true,(320481/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(57071/200000)⟩, ⟨areaIndex (1,7,8),true,(24061/250000)⟩, ⟨areaIndex (1,3,8),true,(5699/50000)⟩,
   ⟨areaIndex (0,8,9),true,(55427/500000)⟩, ⟨areaIndex (0,2,8),true,(101261/1000000)⟩, ⟨areaIndex (4,7,9),true,(126899/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[19],⟨areaIndex (0,3,4),false,(399653/500000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,9),false,(717587/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,4,5),false,(687101/1000000)⟩⟩, .regular ⟨.polynomial 26,[74],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 27,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[65],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (2,3,4),false,(717587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[44, 69, 79, 21, 93, 34],⟨areaIndex (1,4,7),false,(40453/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[45, 70, 80, 22, 88, 11, 54],⟨areaIndex (3,4,7),true,(36063/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[46, 71, 81, 23, 14, 72],⟨areaIndex (4,7,9),true,(132309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[46, 64, 85, 20, 22, 67, 56],⟨areaIndex (3,8,9),true,(95461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[46, 61, 83, 92, 89, 69, 0],⟨areaIndex (3,7,8),true,(59127/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(59127/500000)⟩, ⟨areaIndex (3,8,9),true,(95461/1000000)⟩, ⟨areaIndex (4,7,9),true,(132309/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(36063/250000)⟩, ⟨areaIndex (1,4,7),false,(40453/62500)⟩, ⟨areaIndex (2,3,4),false,(717587/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),false,(687101/1000000)⟩, ⟨areaIndex (2,4,9),false,(717587/1000000)⟩, ⟨areaIndex (0,3,4),false,(399653/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[11, 59, 87, 90, 99, 83, 16],⟨areaIndex (1,2,8),true,(137021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[12, 60, 88, 91, 27, 80, 15],⟨areaIndex (1,7,8),true,(57879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[13, 61, 89, 92, 86, 57, 4],⟨areaIndex (7,8,9),true,(97573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[47, 69, 79, 2, 46, 13],⟨areaIndex (2,8,9),false,(122753/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[46, 63, 80, 24, 101, 95, 93],⟨areaIndex (0,5,8),true,(56171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[45, 60, 79, 84, 101, 95, 26],⟨areaIndex (0,7,8),true,(47679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[10, 58, 4, 82, 84, 64, 61],⟨areaIndex (3,8,9),true,(4789/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[12, 10, 74, 78, 79, 20],⟨areaIndex (2,5,7),true,(7909/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 11, 75, 79, 15, 68],⟨areaIndex (3,5,7),false,(659851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 12, 76, 80, 18, 15],⟨areaIndex (4,5,7),false,(548661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 67, 37, 80, 109, 41, 107],⟨areaIndex (0,1,8),true,(104447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[7, 8, 73, 74, 110, 0, 29],⟨areaIndex (0,1,7),true,(3097/25000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(3097/25000)⟩, ⟨areaIndex (0,1,8),true,(104447/1000000)⟩, ⟨areaIndex (4,5,7),false,(548661/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(659851/1000000)⟩, ⟨areaIndex (2,5,7),true,(7909/62500)⟩, ⟨areaIndex (3,8,9),true,(4789/40000)⟩,
   ⟨areaIndex (0,7,8),true,(47679/500000)⟩, ⟨areaIndex (0,5,8),true,(56171/500000)⟩, ⟨areaIndex (2,8,9),false,(122753/200000)⟩,
   ⟨areaIndex (7,8,9),true,(97573/1000000)⟩, ⟨areaIndex (1,7,8),true,(57879/500000)⟩, ⟨areaIndex (1,2,8),true,(137021/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 63, 12, 69, 43, 109, 0],⟨areaIndex (0,1,8),true,(11253/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 64, 13, 70, 107, 41, 106],⟨areaIndex (0,2,8),true,(32233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 65, 14, 71, 86, 6],⟨areaIndex (2,5,8),true,(1807/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 66, 67, 68, 31, 23, 97],⟨areaIndex (1,2,8),true,(39283/250000)⟩⟩,
   .regular ⟨.polynomial 29,[68, 13],⟨areaIndex (1,4,9),true,(697423/1000000)⟩⟩, .regular ⟨.polynomial 30,[5, 101, 91],⟨areaIndex (0,1,9),true,(7747/25000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 105, 84],⟨areaIndex (0,2,4),true,(78733/250000)⟩⟩, .regular ⟨.polynomial 32,[109, 14, 76],⟨areaIndex (0,3,5),true,(149171/500000)⟩⟩,
   .regular ⟨.polynomial 33,[107, 14, 72],⟨areaIndex (0,4,7),true,(140679/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 97, 87],⟨areaIndex (1,2,4),true,(85783/250000)⟩⟩,
   .regular ⟨.polynomial 35,[93, 89, 25],⟨areaIndex (2,3,4),true,(82563/250000)⟩⟩, .regular ⟨.polynomial 36,[94, 86, 23],⟨areaIndex (2,3,8),true,(152127/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(152127/500000)⟩, ⟨areaIndex (2,3,4),true,(82563/250000)⟩, ⟨areaIndex (1,2,4),true,(85783/250000)⟩,
   ⟨areaIndex (0,4,7),true,(140679/500000)⟩, ⟨areaIndex (0,3,5),true,(149171/500000)⟩, ⟨areaIndex (0,2,4),true,(78733/250000)⟩,
   ⟨areaIndex (0,1,9),true,(7747/25000)⟩, ⟨areaIndex (1,4,9),true,(697423/1000000)⟩, ⟨areaIndex (1,2,8),true,(39283/250000)⟩,
   ⟨areaIndex (2,5,8),true,(1807/15625)⟩, ⟨areaIndex (0,2,8),true,(32233/250000)⟩, ⟨areaIndex (0,1,8),true,(11253/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[90, 9, 77],⟨areaIndex (2,4,5),true,(18853/62500)⟩⟩, .regular ⟨.polynomial 38,[92, 87, 27],⟨areaIndex (2,4,9),true,(318309/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[123, 104, 8, 106, 64],⟨areaIndex (0,1,3),true,(219951/1000000)⟩⟩, .regular ⟨.polynomial 5,[99, 94, 98, 2, 32],⟨areaIndex (2,5,7),true,(32259/250000)⟩⟩,
   .regular ⟨.polynomial 6,[104, 2, 11, 94, 72],⟨areaIndex (4,8,9),true,(121749/1000000)⟩⟩, .regular ⟨.polynomial 7,[126, 101, 9, 37, 70],⟨areaIndex (0,2,5),true,(74623/500000)⟩⟩,
   .regular ⟨.polynomial 8,[102, 81, 2, 87, 21],⟨areaIndex (2,5,8),true,(115999/1000000)⟩⟩, .regular ⟨.polynomial 13,[114, 26, 103, 18, 39, 121, 72],⟨areaIndex (0,2,8),true,(13673/100000)⟩⟩,
   .regular ⟨.polynomial 14,[90, 19, 15, 122, 110, 119, 74],⟨areaIndex (0,8,9),true,(113241/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 107, 100, 15, 12, 114, 72],⟨areaIndex (0,2,7),true,(94233/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[108, 15, 118, 12, 16, 101, 44],⟨areaIndex (0,1,7),true,(62723/500000)⟩⟩, .regular ⟨.polynomial 15,[133, 28, 18, 125, 17, 94, 81],⟨areaIndex (1,3,8),true,(60407/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(60407/500000)⟩, ⟨areaIndex (0,1,7),true,(62723/500000)⟩, ⟨areaIndex (0,2,7),true,(94233/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(113241/1000000)⟩, ⟨areaIndex (0,2,8),true,(13673/100000)⟩, ⟨areaIndex (2,5,8),true,(115999/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(74623/500000)⟩, ⟨areaIndex (4,8,9),true,(121749/1000000)⟩, ⟨areaIndex (2,5,7),true,(32259/250000)⟩,
   ⟨areaIndex (0,1,3),true,(219951/1000000)⟩, ⟨areaIndex (2,4,9),true,(318309/1000000)⟩, ⟨areaIndex (2,4,5),true,(18853/62500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[1, 120, 110],⟨areaIndex (0,1,9),true,(155723/500000)⟩⟩, .regular ⟨.polynomial 41,[5, 124, 103],⟨areaIndex (0,2,4),true,(32273/100000)⟩⟩,
   .regular ⟨.polynomial 18,[125, 5, 9],⟨areaIndex (0,4,9),true,(32799/100000)⟩⟩, .regular ⟨.polynomial 22,[105, 8, 92],⟨areaIndex (2,4,5),true,(301999/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[13],⟨areaIndex (0,3,4),false,(780049/1000000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(698001/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[19],⟨areaIndex (2,4,5),false,(167437/250000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(698001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[93, 118, 128, 9, 5, 27],⟨areaIndex (4,7,9),true,(26747/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[92, 107, 129, 11, 137, 22, 103],⟨areaIndex (3,4,7),true,(74859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[93, 108, 130, 12, 136, 22, 39],⟨areaIndex (3,7,8),true,(62469/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 106, 134, 137, 131, 102, 2],⟨areaIndex (7,8,9),true,(1529/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(1529/15625)⟩, ⟨areaIndex (3,7,8),true,(62469/500000)⟩, ⟨areaIndex (3,4,7),true,(74859/500000)⟩,
   ⟨areaIndex (4,7,9),true,(26747/200000)⟩, ⟨areaIndex (2,3,4),false,(698001/1000000)⟩, ⟨areaIndex (2,4,5),false,(167437/250000)⟩,
   ⟨areaIndex (2,4,9),false,(698001/1000000)⟩, ⟨areaIndex (0,3,4),false,(780049/1000000)⟩, ⟨areaIndex (2,4,5),true,(301999/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(32799/100000)⟩, ⟨areaIndex (0,2,4),true,(32273/100000)⟩, ⟨areaIndex (0,1,9),true,(155723/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[93, 119, 127, 130, 35, 16, 138],⟨areaIndex (0,7,8),true,(101477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[93, 115, 125, 33, 92, 7],⟨areaIndex (2,8,9),false,(299437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[92, 109, 126, 14, 147, 30, 139],⟨areaIndex (0,5,8),true,(114353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 5, 118, 122, 123, 11],⟨areaIndex (2,5,7),true,(4147/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 6, 119, 123, 59, 112],⟨areaIndex (3,5,7),false,(163229/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 7, 120, 124, 10, 59],⟨areaIndex (4,5,7),false,(33253/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[4, 6, 116, 117, 153, 41, 17],⟨areaIndex (0,1,7),true,(25991/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 106, 8, 112, 28, 152, 0],⟨areaIndex (0,1,8),true,(58173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 107, 9, 113, 128, 4],⟨areaIndex (2,5,8),true,(58877/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 108, 109, 110, 19, 27, 23],⟨areaIndex (0,2,8),true,(143789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 109, 110, 111, 36, 66, 140],⟨areaIndex (1,2,8),true,(84617/500000)⟩⟩, .regular ⟨.polynomial 29,[111, 11],⟨areaIndex (1,4,9),true,(348853/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(348853/500000)⟩, ⟨areaIndex (1,2,8),true,(84617/500000)⟩, ⟨areaIndex (0,2,8),true,(143789/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(58877/500000)⟩, ⟨areaIndex (0,1,8),true,(58173/500000)⟩, ⟨areaIndex (0,1,7),true,(25991/200000)⟩,
   ⟨areaIndex (4,5,7),false,(33253/62500)⟩, ⟨areaIndex (3,5,7),false,(163229/250000)⟩, ⟨areaIndex (2,5,7),true,(4147/31250)⟩,
   ⟨areaIndex (0,5,8),true,(114353/1000000)⟩, ⟨areaIndex (2,8,9),false,(299437/500000)⟩, ⟨areaIndex (0,7,8),true,(101477/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[5, 144, 134],⟨areaIndex (0,1,9),true,(63191/200000)⟩⟩, .regular ⟨.polynomial 31,[3, 148, 127],⟨areaIndex (0,2,4),true,(329789/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[152, 11, 119],⟨areaIndex (0,3,5),true,(300353/1000000)⟩⟩, .regular ⟨.polynomial 33,[150, 14, 115],⟨areaIndex (0,4,7),true,(287477/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 140, 130],⟨areaIndex (1,2,4),true,(177617/500000)⟩⟩, .regular ⟨.polynomial 35,[136, 132, 19],⟨areaIndex (2,3,4),true,(167859/500000)⟩⟩,
   .regular ⟨.polynomial 36,[137, 129, 19],⟨areaIndex (2,3,8),true,(155469/500000)⟩⟩, .regular ⟨.polynomial 37,[133, 10, 120],⟨areaIndex (2,4,5),true,(151877/500000)⟩⟩,
   .regular ⟨.polynomial 38,[135, 130, 23],⟨areaIndex (2,4,9),true,(63947/200000)⟩⟩, .regular ⟨.polynomial 4,[166, 147, 8, 149, 107],⟨areaIndex (0,1,3),true,(11187/50000)⟩⟩,
   .regular ⟨.polynomial 5,[142, 137, 141, 2, 26],⟨areaIndex (2,5,7),true,(66469/500000)⟩⟩, .regular ⟨.polynomial 6,[147, 2, 11, 137, 115],⟨areaIndex (4,8,9),true,(60977/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(60977/500000)⟩, ⟨areaIndex (2,5,7),true,(66469/500000)⟩, ⟨areaIndex (0,1,3),true,(11187/50000)⟩,
   ⟨areaIndex (2,4,9),true,(63947/200000)⟩, ⟨areaIndex (2,4,5),true,(151877/500000)⟩, ⟨areaIndex (2,3,8),true,(155469/500000)⟩,
   ⟨areaIndex (2,3,4),true,(167859/500000)⟩, ⟨areaIndex (1,2,4),true,(177617/500000)⟩, ⟨areaIndex (0,4,7),true,(287477/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(300353/1000000)⟩, ⟨areaIndex (0,2,4),true,(329789/1000000)⟩, ⟨areaIndex (0,1,9),true,(63191/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[169, 144, 9, 80, 113],⟨areaIndex (0,2,5),true,(149813/1000000)⟩⟩, .regular ⟨.polynomial 8,[145, 124, 2, 130, 20],⟨areaIndex (2,5,8),true,(117787/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[132, 18, 14, 164, 152, 161, 116],⟨areaIndex (0,8,9),true,(113667/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 149, 142, 14, 11, 156, 114],⟨areaIndex (0,2,7),true,(48523/500000)⟩⟩,
   .regular ⟨.polynomial 40,[150, 14, 160, 11, 15, 143, 34],⟨areaIndex (0,1,7),true,(133367/1000000)⟩⟩, .regular ⟨.polynomial 15,[175, 70, 17, 167, 16, 136, 123],⟨areaIndex (1,3,8),true,(60743/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 162, 152],⟨areaIndex (0,1,9),true,(319367/1000000)⟩⟩, .regular ⟨.polynomial 18,[166, 4, 7],⟨areaIndex (0,4,9),true,(328621/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[146, 6, 133],⟨areaIndex (2,4,5),true,(303787/1000000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (0,3,4),false,(38813/50000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(696213/1000000)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(332141/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(332141/500000)⟩, ⟨areaIndex (2,4,9),false,(696213/1000000)⟩, ⟨areaIndex (0,3,4),false,(38813/50000)⟩,
   ⟨areaIndex (2,4,5),true,(303787/1000000)⟩, ⟨areaIndex (0,4,9),true,(328621/1000000)⟩, ⟨areaIndex (0,1,9),true,(319367/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(60743/500000)⟩, ⟨areaIndex (0,1,7),true,(133367/1000000)⟩, ⟨areaIndex (0,2,7),true,(48523/500000)⟩,
   ⟨areaIndex (0,8,9),true,(113667/1000000)⟩, ⟨areaIndex (2,5,8),true,(117787/1000000)⟩, ⟨areaIndex (0,2,5),true,(149813/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(696213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[134, 159, 169, 8, 5, 25],⟨areaIndex (4,7,9),true,(66927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[133, 148, 170, 10, 178, 20, 144],⟨areaIndex (3,4,7),true,(3009/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[134, 149, 171, 11, 177, 20, 80],⟨areaIndex (3,7,8),true,(62971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 147, 175, 178, 172, 143, 2],⟨areaIndex (7,8,9),true,(48947/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[134, 160, 168, 171, 33, 31, 179],⟨areaIndex (0,7,8),true,(51467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[132, 149, 166, 12, 187, 27, 179],⟨areaIndex (0,5,8),true,(57281/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 158, 162, 163, 10],⟨areaIndex (2,5,7),true,(33321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 159, 163, 99, 152],⟨areaIndex (3,5,7),false,(81533/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 160, 164, 9, 99],⟨areaIndex (4,5,7),false,(527689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 145, 6, 151, 24, 191, 17],⟨areaIndex (0,1,8),true,(29349/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 146, 7, 152, 167, 3],⟨areaIndex (2,5,8),true,(58977/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(58977/500000)⟩, ⟨areaIndex (0,1,8),true,(29349/250000)⟩, ⟨areaIndex (4,5,7),false,(527689/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(81533/125000)⟩, ⟨areaIndex (2,5,7),true,(33321/250000)⟩, ⟨areaIndex (0,5,8),true,(57281/500000)⟩,
   ⟨areaIndex (0,7,8),true,(51467/500000)⟩, ⟨areaIndex (7,8,9),true,(48947/500000)⟩, ⟨areaIndex (3,7,8),true,(62971/500000)⟩,
   ⟨areaIndex (3,4,7),true,(3009/20000)⟩, ⟨areaIndex (4,7,9),true,(66927/500000)⟩, ⟨areaIndex (2,3,4),false,(696213/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 147, 148, 149, 34, 23, 20],⟨areaIndex (0,2,8),true,(36841/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 148, 149, 150, 32, 105, 179],⟨areaIndex (1,2,8),true,(42999/250000)⟩⟩,
   .regular ⟨.polynomial 29,[150, 9],⟨areaIndex (1,4,9),true,(43609/62500)⟩⟩, .regular ⟨.polynomial 31,[2, 186, 165],⟨areaIndex (0,2,4),true,(83341/250000)⟩⟩,
   .regular ⟨.polynomial 32,[190, 9, 157],⟨areaIndex (0,3,5),true,(150281/500000)⟩⟩, .regular ⟨.polynomial 33,[188, 11, 153],⟨areaIndex (0,4,7),true,(144467/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 178, 168],⟨areaIndex (1,2,4),true,(89499/250000)⟩⟩, .regular ⟨.polynomial 35,[174, 170, 16],⟨areaIndex (2,3,4),true,(6729/20000)⟩⟩,
   .regular ⟨.polynomial 36,[175, 167, 16],⟨areaIndex (2,3,8),true,(155971/500000)⟩⟩, .regular ⟨.polynomial 37,[171, 9, 158],⟨areaIndex (2,4,5),true,(151977/500000)⟩⟩,
   .regular ⟨.polynomial 38,[173, 168, 20],⟨areaIndex (2,4,9),true,(159927/500000)⟩⟩, .regular ⟨.polynomial 4,[204, 185, 28, 187, 145],⟨areaIndex (0,1,3),true,(56467/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(56467/250000)⟩, ⟨areaIndex (2,4,9),true,(159927/500000)⟩, ⟨areaIndex (2,4,5),true,(151977/500000)⟩,
   ⟨areaIndex (2,3,8),true,(155971/500000)⟩, ⟨areaIndex (2,3,4),true,(6729/20000)⟩, ⟨areaIndex (1,2,4),true,(89499/250000)⟩,
   ⟨areaIndex (0,4,7),true,(144467/500000)⟩, ⟨areaIndex (0,3,5),true,(150281/500000)⟩, ⟨areaIndex (0,2,4),true,(83341/250000)⟩,
   ⟨areaIndex (1,4,9),true,(43609/62500)⟩, ⟨areaIndex (1,2,8),true,(42999/250000)⟩, ⟨areaIndex (0,2,8),true,(36841/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 5,[180, 175, 179, 2, 23],⟨areaIndex (2,5,7),true,(66653/500000)⟩⟩, .regular ⟨.polynomial 6,[185, 2, 10, 175, 153],⟨areaIndex (4,8,9),true,(30493/250000)⟩⟩,
   .regular ⟨.polynomial 7,[207, 182, 9, 118, 151],⟨areaIndex (0,2,5),true,(149871/1000000)⟩⟩, .regular ⟨.polynomial 8,[183, 162, 2, 168, 18],⟨areaIndex (2,5,8),true,(117957/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[170, 17, 13, 202, 190, 199, 154],⟨areaIndex (0,8,9),true,(113781/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 187, 180, 34, 11, 194, 152],⟨areaIndex (0,2,7),true,(3917/40000)⟩⟩,
   .regular ⟨.polynomial 40,[188, 14, 198, 11, 35, 181, 31],⟨areaIndex (0,1,7),true,(33753/250000)⟩⟩, .regular ⟨.polynomial 15,[213, 108, 16, 205, 36, 174, 161],⟨areaIndex (1,3,8),true,(121851/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 200, 190],⟨areaIndex (0,1,9),true,(80253/250000)⟩⟩, .regular ⟨.polynomial 18,[204, 4, 7],⟨areaIndex (0,4,9),true,(328753/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[184, 6, 171],⟨areaIndex (2,4,5),true,(303957/1000000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (0,3,4),false,(193533/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(193533/250000)⟩, ⟨areaIndex (2,4,5),true,(303957/1000000)⟩, ⟨areaIndex (0,4,9),true,(328753/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(80253/250000)⟩, ⟨areaIndex (1,3,8),true,(121851/1000000)⟩, ⟨areaIndex (0,1,7),true,(33753/250000)⟩,
   ⟨areaIndex (0,2,7),true,(3917/40000)⟩, ⟨areaIndex (0,8,9),true,(113781/1000000)⟩, ⟨areaIndex (2,5,8),true,(117957/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(149871/1000000)⟩, ⟨areaIndex (4,8,9),true,(30493/250000)⟩, ⟨areaIndex (2,5,7),true,(66653/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(696043/1000000)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (2,4,5),false,(13271/20000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(696043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[172, 197, 207, 8, 5, 24],⟨areaIndex (4,7,9),true,(33469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[171, 186, 208, 10, 216, 20, 182],⟨areaIndex (3,4,7),true,(37637/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[172, 187, 209, 11, 215, 20, 118],⟨areaIndex (3,7,8),true,(12611/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 185, 213, 216, 210, 181, 2],⟨areaIndex (7,8,9),true,(9791/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[172, 198, 206, 209, 32, 30, 217],⟨areaIndex (0,7,8),true,(51777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[170, 187, 204, 12, 225, 27, 217],⟨areaIndex (0,5,8),true,(14323/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 196, 200, 201, 10],⟨areaIndex (2,5,7),true,(133339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 197, 201, 137, 190],⟨areaIndex (3,5,7),false,(326101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 198, 202, 9, 137],⟨areaIndex (4,5,7),false,(527119/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(527119/1000000)⟩, ⟨areaIndex (3,5,7),false,(326101/500000)⟩, ⟨areaIndex (2,5,7),true,(133339/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(14323/125000)⟩, ⟨areaIndex (0,7,8),true,(51777/500000)⟩, ⟨areaIndex (7,8,9),true,(9791/100000)⟩,
   ⟨areaIndex (3,7,8),true,(12611/100000)⟩, ⟨areaIndex (3,4,7),true,(37637/250000)⟩, ⟨areaIndex (4,7,9),true,(33469/250000)⟩,
   ⟨areaIndex (2,3,4),false,(696043/1000000)⟩, ⟨areaIndex (2,4,5),false,(13271/20000)⟩, ⟨areaIndex (2,4,9),false,(696043/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 183, 6, 189, 24, 229, 17],⟨areaIndex (0,1,8),true,(7371/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 184, 7, 190, 205, 3],⟨areaIndex (2,5,8),true,(117973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 185, 186, 187, 34, 23, 20],⟨areaIndex (0,2,8),true,(37157/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 186, 187, 188, 32, 143, 217],⟨areaIndex (1,2,8),true,(172569/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[188, 9],⟨areaIndex (1,4,9),true,(4361/6250)⟩⟩, .regular ⟨.polynomial 31,[2, 224, 203],⟨areaIndex (0,2,4),true,(83657/250000)⟩⟩,
   .regular ⟨.polynomial 32,[228, 9, 195],⟨areaIndex (0,3,5),true,(37573/125000)⟩⟩, .regular ⟨.polynomial 33,[226, 11, 191],⟨areaIndex (0,4,7),true,(144777/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 216, 206],⟨areaIndex (1,2,4),true,(358569/1000000)⟩⟩, .regular ⟨.polynomial 35,[212, 208, 16],⟨areaIndex (2,3,4),true,(84137/250000)⟩⟩,
   .regular ⟨.polynomial 36,[213, 205, 16],⟨areaIndex (2,3,8),true,(31211/100000)⟩⟩, .regular ⟨.polynomial 37,[209, 9, 196],⟨areaIndex (2,4,5),true,(303973/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(303973/1000000)⟩, ⟨areaIndex (2,3,8),true,(31211/100000)⟩, ⟨areaIndex (2,3,4),true,(84137/250000)⟩,
   ⟨areaIndex (1,2,4),true,(358569/1000000)⟩, ⟨areaIndex (0,4,7),true,(144777/500000)⟩, ⟨areaIndex (0,3,5),true,(37573/125000)⟩,
   ⟨areaIndex (0,2,4),true,(83657/250000)⟩, ⟨areaIndex (1,4,9),true,(4361/6250)⟩, ⟨areaIndex (1,2,8),true,(172569/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(37157/250000)⟩, ⟨areaIndex (2,5,8),true,(117973/1000000)⟩, ⟨areaIndex (0,1,8),true,(7371/62500)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[211, 206, 20],⟨areaIndex (2,4,9),true,(79969/250000)⟩⟩, .regular ⟨.polynomial 4,[242, 223, 28, 225, 183],⟨areaIndex (0,1,3),true,(113447/500000)⟩⟩,
   .regular ⟨.polynomial 6,[222, 1, 9, 212, 190],⟨areaIndex (4,8,9),true,(121977/1000000)⟩⟩, .regular ⟨.polynomial 7,[244, 219, 8, 155, 188],⟨areaIndex (0,2,5),true,(74939/500000)⟩⟩,
   .regular ⟨.polynomial 14,[206, 15, 11, 238, 226, 235, 190],⟨areaIndex (0,8,9),true,(56919/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 223, 216, 32, 9, 230, 188],⟨areaIndex (0,2,7),true,(24573/250000)⟩⟩,
   .regular ⟨.polynomial 40,[224, 12, 234, 9, 33, 217, 29],⟨areaIndex (0,1,7),true,(13551/100000)⟩⟩, .regular ⟨.polynomial 15,[249, 144, 14, 241, 34, 210, 197],⟨areaIndex (1,3,8),true,(61013/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 236, 226],⟨areaIndex (0,1,9),true,(32151/100000)⟩⟩, .regular ⟨.polynomial 18,[240, 4, 6],⟨areaIndex (0,4,9),true,(65763/200000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (0,3,4),false,(386553/500000)⟩⟩, .regular ⟨.polynomial 25,[11],⟨areaIndex (2,4,9),false,(696027/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(696027/1000000)⟩, ⟨areaIndex (0,3,4),false,(386553/500000)⟩, ⟨areaIndex (0,4,9),true,(65763/200000)⟩,
   ⟨areaIndex (0,1,9),true,(32151/100000)⟩, ⟨areaIndex (1,3,8),true,(61013/500000)⟩, ⟨areaIndex (0,1,7),true,(13551/100000)⟩,
   ⟨areaIndex (0,2,7),true,(24573/250000)⟩, ⟨areaIndex (0,8,9),true,(56919/500000)⟩, ⟨areaIndex (0,2,5),true,(74939/500000)⟩,
   ⟨areaIndex (4,8,9),true,(121977/1000000)⟩, ⟨areaIndex (0,1,3),true,(113447/500000)⟩, ⟨areaIndex (2,4,9),true,(79969/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[14],⟨areaIndex (2,4,5),false,(165863/250000)⟩⟩, .regular ⟨.polynomial 28,[13],⟨areaIndex (2,3,4),false,(696027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[207, 232, 242, 7, 4, 21],⟨areaIndex (4,7,9),true,(133887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[206, 221, 243, 9, 251, 17, 217],⟨areaIndex (3,4,7),true,(150561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[207, 222, 244, 10, 250, 17, 153],⟨areaIndex (3,7,8),true,(126147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 220, 248, 251, 245, 216, 2],⟨areaIndex (7,8,9),true,(48959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[207, 233, 241, 244, 29, 27, 252],⟨areaIndex (0,7,8),true,(25949/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[205, 222, 239, 11, 260, 24, 252],⟨areaIndex (0,5,8),true,(57293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 231, 235, 236, 20],⟨areaIndex (2,5,7),true,(4167/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 232, 236, 172, 225],⟨areaIndex (3,5,7),false,(163049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 233, 237, 9, 172],⟨areaIndex (4,5,7),false,(131761/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 218, 6, 224, 21, 264, 16],⟨areaIndex (0,1,8),true,(59077/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(59077/500000)⟩, ⟨areaIndex (4,5,7),false,(131761/250000)⟩, ⟨areaIndex (3,5,7),false,(163049/250000)⟩,
   ⟨areaIndex (2,5,7),true,(4167/31250)⟩, ⟨areaIndex (0,5,8),true,(57293/500000)⟩, ⟨areaIndex (0,7,8),true,(25949/250000)⟩,
   ⟨areaIndex (7,8,9),true,(48959/500000)⟩, ⟨areaIndex (3,7,8),true,(126147/1000000)⟩, ⟨areaIndex (3,4,7),true,(150561/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(133887/1000000)⟩, ⟨areaIndex (2,3,4),false,(696027/1000000)⟩, ⟨areaIndex (2,4,5),false,(165863/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 219, 7, 225, 240, 3],⟨areaIndex (2,5,8),true,(4719/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 220, 221, 222, 31, 21, 19],⟨areaIndex (0,2,8),true,(149097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 221, 222, 223, 29, 178, 252],⟨areaIndex (1,2,8),true,(172681/1000000)⟩⟩, .regular ⟨.polynomial 29,[223, 9],⟨areaIndex (1,4,9),true,(87221/125000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 259, 238],⟨areaIndex (0,2,4),true,(335097/1000000)⟩⟩, .regular ⟨.polynomial 32,[263, 9, 230],⟨areaIndex (0,3,5),true,(150293/500000)⟩⟩,
   .regular ⟨.polynomial 33,[261, 11, 226],⟨areaIndex (0,4,7),true,(72449/250000)⟩⟩, .regular ⟨.polynomial 34,[4, 251, 241],⟨areaIndex (1,2,4),true,(358681/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[247, 243, 16],⟨areaIndex (2,3,4),true,(336561/1000000)⟩⟩, .regular ⟨.polynomial 36,[248, 240, 16],⟨areaIndex (2,3,8),true,(312147/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[244, 9, 231],⟨areaIndex (2,4,5),true,(12159/40000)⟩⟩, .regular ⟨.polynomial 38,[246, 241, 20],⟨areaIndex (2,4,9),true,(319887/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(319887/1000000)⟩, ⟨areaIndex (2,4,5),true,(12159/40000)⟩, ⟨areaIndex (2,3,8),true,(312147/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(336561/1000000)⟩, ⟨areaIndex (1,2,4),true,(358681/1000000)⟩, ⟨areaIndex (0,4,7),true,(72449/250000)⟩,
   ⟨areaIndex (0,3,5),true,(150293/500000)⟩, ⟨areaIndex (0,2,4),true,(335097/1000000)⟩, ⟨areaIndex (1,4,9),true,(87221/125000)⟩,
   ⟨areaIndex (1,2,8),true,(172681/1000000)⟩, ⟨areaIndex (0,2,8),true,(149097/1000000)⟩, ⟨areaIndex (2,5,8),true,(4719/40000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 4,[277, 258, 27, 260, 218],⟨areaIndex (0,1,3),true,(56801/250000)⟩⟩, .regular ⟨.polynomial 6,[257, 1, 9, 247, 225],⟨areaIndex (4,8,9),true,(121979/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[240, 14, 10, 272, 260, 269, 224],⟨areaIndex (0,8,9),true,(56931/500000)⟩⟩, .regular ⟨.polynomial 39,[10, 257, 250, 30, 8, 264, 222],⟨areaIndex (0,2,7),true,(98417/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[258, 11, 268, 8, 31, 251, 28],⟨areaIndex (0,1,7),true,(67829/500000)⟩⟩, .regular ⟨.polynomial 15,[283, 178, 13, 275, 32, 244, 231],⟨areaIndex (1,3,8),true,(763/6250)⟩⟩,
   .regular ⟨.polynomial 17,[1, 270, 260],⟨areaIndex (0,1,9),true,(160829/500000)⟩⟩, .regular ⟨.polynomial 18,[274, 4, 5],⟨areaIndex (0,4,9),true,(328841/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (0,3,4),false,(193199/250000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,9),false,(27841/40000)⟩⟩,
   .regular ⟨.polynomial 28,[13],⟨areaIndex (2,4,5),false,(663439/1000000)⟩⟩, .regular ⟨.polynomial 28,[12],⟨areaIndex (2,3,4),false,(27841/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(27841/40000)⟩, ⟨areaIndex (2,4,5),false,(663439/1000000)⟩, ⟨areaIndex (2,4,9),false,(27841/40000)⟩,
   ⟨areaIndex (0,3,4),false,(193199/250000)⟩, ⟨areaIndex (0,4,9),true,(328841/1000000)⟩, ⟨areaIndex (0,1,9),true,(160829/500000)⟩,
   ⟨areaIndex (1,3,8),true,(763/6250)⟩, ⟨areaIndex (0,1,7),true,(67829/500000)⟩, ⟨areaIndex (0,2,7),true,(98417/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(56931/500000)⟩, ⟨areaIndex (4,8,9),true,(121979/1000000)⟩, ⟨areaIndex (0,1,3),true,(56801/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[241, 266, 276, 7, 4, 20],⟨areaIndex (4,7,9),true,(133891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[240, 255, 277, 9, 285, 16, 251],⟨areaIndex (3,4,7),true,(150563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[241, 256, 278, 10, 284, 16, 187],⟨areaIndex (3,7,8),true,(31539/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[6, 254, 282, 285, 279, 250, 2],⟨areaIndex (7,8,9),true,(306/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[241, 267, 275, 278, 28, 26, 286],⟨areaIndex (0,7,8),true,(6493/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[239, 256, 273, 11, 294, 23, 286],⟨areaIndex (0,5,8),true,(114587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 265, 269, 205, 258],⟨areaIndex (3,5,7),false,(130439/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 266, 270, 8, 205],⟨areaIndex (4,5,7),false,(263517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 251, 5, 257, 19, 297, 15],⟨areaIndex (0,1,8),true,(118219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 252, 253, 254, 28, 53, 17],⟨areaIndex (0,2,8),true,(74631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 253, 254, 255, 26, 210, 284],⟨areaIndex (1,2,8),true,(172703/1000000)⟩⟩, .regular ⟨.polynomial 29,[255, 7],⟨areaIndex (1,4,9),true,(69777/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(69777/100000)⟩, ⟨areaIndex (1,2,8),true,(172703/1000000)⟩, ⟨areaIndex (0,2,8),true,(74631/500000)⟩,
   ⟨areaIndex (0,1,8),true,(118219/1000000)⟩, ⟨areaIndex (4,5,7),false,(263517/500000)⟩, ⟨areaIndex (3,5,7),false,(130439/200000)⟩,
   ⟨areaIndex (0,5,8),true,(114587/1000000)⟩, ⟨areaIndex (0,7,8),true,(6493/62500)⟩, ⟨areaIndex (7,8,9),true,(306/3125)⟩,
   ⟨areaIndex (3,7,8),true,(31539/250000)⟩, ⟨areaIndex (3,4,7),true,(150563/1000000)⟩, ⟨areaIndex (4,7,9),true,(133891/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 31,[2, 291, 270],⟨areaIndex (0,2,4),true,(167631/500000)⟩⟩, .regular ⟨.polynomial 32,[295, 7, 262],⟨areaIndex (0,3,5),true,(300587/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[293, 9, 258],⟨areaIndex (0,4,7),true,(9059/31250)⟩⟩, .regular ⟨.polynomial 34,[4, 283, 273],⟨areaIndex (1,2,4),true,(358703/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[279, 275, 14],⟨areaIndex (2,3,4),true,(336563/1000000)⟩⟩, .regular ⟨.polynomial 36,[280, 272, 14],⟨areaIndex (2,3,8),true,(78039/250000)⟩⟩,
   .regular ⟨.polynomial 38,[277, 272, 17],⟨areaIndex (2,4,9),true,(319891/1000000)⟩⟩, .regular ⟨.polynomial 4,[308, 289, 24, 291, 249],⟨areaIndex (0,1,3),true,(227297/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[288, 1, 8, 278, 256],⟨areaIndex (4,8,9),true,(6099/50000)⟩⟩, .regular ⟨.polynomial 7,[310, 285, 7, 221, 254],⟨areaIndex (0,2,5),true,(149879/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[272, 13, 10, 304, 292, 301, 256],⟨areaIndex (0,8,9),true,(113869/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 289, 282, 28, 8, 296, 254],⟨areaIndex (0,2,7),true,(98459/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(98459/1000000)⟩, ⟨areaIndex (0,8,9),true,(113869/1000000)⟩, ⟨areaIndex (0,2,5),true,(149879/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(6099/50000)⟩, ⟨areaIndex (0,1,3),true,(227297/1000000)⟩, ⟨areaIndex (2,4,9),true,(319891/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(78039/250000)⟩, ⟨areaIndex (2,3,4),true,(336563/1000000)⟩, ⟨areaIndex (1,2,4),true,(358703/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(9059/31250)⟩, ⟨areaIndex (0,3,5),true,(300587/1000000)⟩, ⟨areaIndex (0,2,4),true,(167631/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 40,[290, 11, 300, 8, 29, 283, 26],⟨areaIndex (0,1,7),true,(135703/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 301, 291],⟨areaIndex (0,1,9),true,(321703/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[305, 3, 5],⟨areaIndex (0,4,9),true,(328849/1000000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (0,3,4),false,(772703/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11],⟨areaIndex (2,4,5),false,(663437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[270, 295, 305, 4, 2, 17],⟨areaIndex (4,7,9),true,(33473/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[269, 284, 306, 6, 312, 12, 215],⟨areaIndex (3,7,8),true,(126159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[3, 282, 310, 313, 307, 278, 1],⟨areaIndex (7,8,9),true,(97921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[269, 295, 303, 306, 23, 22, 314],⟨areaIndex (0,7,8),true,(51959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[33, 31, 292, 296, 4, 231],⟨areaIndex (4,5,7),false,(527033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[27, 277, 3, 283, 14, 323, 9],⟨areaIndex (0,1,8),true,(118239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 278, 279, 280, 22, 13, 11],⟨areaIndex (0,2,8),true,(74659/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(74659/500000)⟩, ⟨areaIndex (0,1,8),true,(118239/1000000)⟩, ⟨areaIndex (4,5,7),false,(527033/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(51959/500000)⟩, ⟨areaIndex (7,8,9),true,(97921/1000000)⟩, ⟨areaIndex (3,7,8),true,(126159/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(33473/250000)⟩, ⟨areaIndex (2,4,5),false,(663437/1000000)⟩, ⟨areaIndex (0,3,4),false,(772703/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(328849/1000000)⟩, ⟨areaIndex (0,1,9),true,(321703/1000000)⟩, ⟨areaIndex (0,1,7),true,(135703/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 279, 280, 281, 20, 236, 310],⟨areaIndex (1,2,8),true,(172707/1000000)⟩⟩, .regular ⟨.polynomial 29,[281, 5],⟨areaIndex (1,4,9),true,(697771/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 317, 296],⟨areaIndex (0,2,4),true,(167659/500000)⟩⟩, .regular ⟨.polynomial 33,[318, 6, 283],⟨areaIndex (0,4,7),true,(144959/500000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 308, 298],⟨areaIndex (1,2,4),true,(358707/1000000)⟩⟩, .regular ⟨.polynomial 36,[304, 296, 10],⟨areaIndex (2,3,8),true,(312159/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 308, 301, 16, 2, 315, 273],⟨areaIndex (0,2,7),true,(98473/1000000)⟩⟩, .regular ⟨.polynomial 40,[309, 4, 319, 2, 17, 302, 45],⟨areaIndex (0,1,7),true,(135717/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 320, 310],⟨areaIndex (0,1,9),true,(321717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[284, 299, 321, 2, 327, 3, 230],⟨areaIndex (3,7,8),true,(1577/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[283, 309, 317, 320, 11, 10, 328],⟨areaIndex (0,7,8),true,(103929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 290, 291, 292, 8, 25, 4],⟨areaIndex (0,2,8),true,(149337/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(149337/1000000)⟩, ⟨areaIndex (0,7,8),true,(103929/1000000)⟩, ⟨areaIndex (3,7,8),true,(1577/12500)⟩,
   ⟨areaIndex (0,1,9),true,(321717/1000000)⟩, ⟨areaIndex (0,1,7),true,(135717/1000000)⟩, ⟨areaIndex (0,2,7),true,(98473/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(312159/1000000)⟩, ⟨areaIndex (1,2,4),true,(358707/1000000)⟩, ⟨areaIndex (0,4,7),true,(144959/500000)⟩,
   ⟨areaIndex (0,2,4),true,(167659/500000)⟩, ⟨areaIndex (1,4,9),true,(697771/1000000)⟩, ⟨areaIndex (1,2,8),true,(172707/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[14, 291, 292, 293, 7, 248, 322],⟨areaIndex (1,2,8),true,(43177/250000)⟩⟩, .regular ⟨.polynomial 31,[1, 328, 307],⟨areaIndex (0,2,4),true,(335337/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[329, 3, 294],⟨areaIndex (0,4,7),true,(289929/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 319, 309],⟨areaIndex (1,2,4),true,(89677/250000)⟩⟩,
   .regular ⟨.polynomial 36,[315, 307, 6],⟨areaIndex (2,3,8),true,(1951/6250)⟩⟩, .regular ⟨.polynomial 4,[342, 323, 8, 325, 283],⟨areaIndex (0,1,3),true,(227333/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 320, 313, 9, 3, 327, 285],⟨areaIndex (0,2,7),true,(49239/500000)⟩⟩, .regular ⟨.polynomial 40,[321, 5, 331, 3, 10, 314, 57],⟨areaIndex (0,1,7),true,(135721/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[331, 299, 328, 311, 256, 10, 255],⟨areaIndex (1,7,8),true,(64779/500000)⟩⟩, .regular ⟨.polynomial 17,[1, 333, 323],⟨areaIndex (0,1,9),true,(321721/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[326, 1, 302],⟨areaIndex (1,4,7),true,(157779/500000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (0,3,4),false,(772667/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(772667/1000000)⟩, ⟨areaIndex (1,4,7),true,(157779/500000)⟩, ⟨areaIndex (0,1,9),true,(321721/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(64779/500000)⟩, ⟨areaIndex (0,1,7),true,(135721/1000000)⟩, ⟨areaIndex (0,2,7),true,(49239/500000)⟩,
   ⟨areaIndex (0,1,3),true,(227333/1000000)⟩, ⟨areaIndex (2,3,8),true,(1951/6250)⟩, ⟨areaIndex (1,2,4),true,(89677/250000)⟩,
   ⟨areaIndex (0,4,7),true,(289929/1000000)⟩, ⟨areaIndex (0,2,4),true,(335337/1000000)⟩, ⟨areaIndex (1,2,8),true,(43177/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[0, 311, 339, 342, 2, 330, 22],⟨areaIndex (1,8,9),true,(167273/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[27, 304, 305, 306, 11, 39, 6],⟨areaIndex (0,2,8),true,(4667/31250)⟩⟩,
   .regular ⟨.polynomial 31,[0, 341, 320],⟨areaIndex (0,2,4),true,(20959/62500)⟩⟩, .regular ⟨.polynomial 40,[329, 0, 339, 11, 5, 322, 65],⟨areaIndex (0,1,7),true,(135723/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 340, 330],⟨areaIndex (0,1,9),true,(321723/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(321723/1000000)⟩, ⟨areaIndex (0,1,7),true,(135723/1000000)⟩, ⟨areaIndex (0,2,4),true,(20959/62500)⟩,
   ⟨areaIndex (0,2,8),true,(4667/31250)⟩, ⟨areaIndex (1,8,9),true,(167273/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(321723/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(89677/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(157779/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(697771/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(167273/500000)⟩,
   ⟨areaIndex (2,3,4),true,(336563/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(1951/6250)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmmStage0
