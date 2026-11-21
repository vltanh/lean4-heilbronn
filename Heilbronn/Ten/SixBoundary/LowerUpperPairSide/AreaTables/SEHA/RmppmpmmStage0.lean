module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(32697/62500)), ((21139/200000),(11421/31250)), ((81743/125000),(881577/1000000)), ((606061/1000000),(907/1000)), ((81743/125000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((11233/20000),(788577/1000000)), ((331989/1000000),(117717/200000)), ((40623/250000),(501843/1000000)), ((193791/500000),(39541/50000)), ((200553/250000),(1)), ((119863/1000000),(115589/250000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(184692551667/500000000000)⟩, ⟨areaIndex (4,5,9),false,(411279987123/500000000000)⟩, ⟨areaIndex (3,5,9),false,(201382821/250000000)⟩,
   ⟨areaIndex (2,5,7),false,(12988365731/25000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(117397901/125000000)⟩,
   ⟨areaIndex (1,5,7),false,(29803699663/40000000000)⟩, ⟨areaIndex (1,4,9),false,(828590230113/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,7),false,(45667250697/100000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,7,9),false,(234361/500000)⟩, ⟨areaIndex (0,5,7),false,(694055795049/1000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(107692946037/125000000000)⟩, ⟨areaIndex (0,1,4),false,(7943417037/12500000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,7),true,(116342082347/500000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(77124412869/250000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(33284153/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(21853953599/125000000000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(17307053963/125000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(81743/125000)⟩, ⟨areaIndex (0,1,9),true,(24038884239/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(171409769887/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (184692551667/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (411279987123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (201382821/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (12988365731/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (117397901/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (29803699663/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (828590230113/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (45667250697/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (234361/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (694055795049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (107692946037/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (7943417037/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (116342082347/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (77124412869/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (33284153/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (21853953599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (17307053963/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (81743/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (24038884239/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (171409769887/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (5,7,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 1 4 5 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 2 1 3 4 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 2 4 5 7 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 4 1 2 3 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 4 2 5 7 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 4 5 7 8 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 3 0 2 4 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 3 2 4 5 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 3 4 5 7 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 4 5 7 8 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 4 1 3 5 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 4 3 5 7 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 7 3 4 5 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 3 7 0 1 2 4

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 7 2 3 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 8 0 1 2 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 8 0 1 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 4 8 0 1 5 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 5 8 0 2 4 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 5 9 0 2 4 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 5 9 1 2 3 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 5 9 1 3 4 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 5 9 1 3 4 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 5 9 1 3 7 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 5 9 2 3 4 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 7 8 3 4 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 7 9 0 2 4 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 9 1 2 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,3,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,7,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,2,3,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,2,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,4,5,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,5,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,4,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,5,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (3,7,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (4,7,8,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (5,7,8,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms65 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms66 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms67 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms68 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms69 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation70 : Relation := .fan (0,2,3) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (0,2,4) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (0,4,5) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (0,5,7) 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .fan (2,5,7) 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (3,8,9) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨3,1,7,8,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 1 3 0 4 5 9

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 1 3 2 4 7 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 1 3 4 5 7 8

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 4 9 3 5 7 8

def clause89 : Clause := [(relation89.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hbox hs,
   clause63_holds S hbox hs,
   clause64_holds S hs,
   clause65_holds S hs,
   clause66_holds S hs,
   clause67_holds S hs,
   clause68_holds S hs,
   clause69_holds S hs,
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 28, 22],⟨areaIndex (3,5,7),false,(108383/250000)⟩⟩, .regular ⟨.polynomial 1,[2, 26, 23],⟨areaIndex (4,5,7),false,(1408/3125)⟩⟩,
   .regular ⟨.polynomial 2,[2, 25, 23],⟨areaIndex (7,8,9),false,(91693/500000)⟩⟩, .regular ⟨.polynomial 3,[66, 57, 63, 60, 23],⟨areaIndex (0,2,5),true,(68267/500000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 41, 0, 44, 8],⟨areaIndex (0,2,7),true,(110681/500000)⟩⟩, .regular ⟨.polynomial 5,[55, 47, 54, 48, 17],⟨areaIndex (2,5,9),true,(29107/250000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 43, 49, 46, 10],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩, .regular ⟨.polynomial 7,[54, 0, 53, 50, 6],⟨areaIndex (1,2,3),true,(60723/200000)⟩⟩,
   .regular ⟨.polynomial 7,[55, 1, 54, 51, 20],⟨areaIndex (3,5,7),true,(5927/31250)⟩⟩, .regular ⟨.polynomial 8,[1, 39, 56, 51, 14],⟨areaIndex (1,3,9),true,(142183/500000)⟩⟩,
   .regular ⟨.polynomial 9,[67, 36, 64, 48, 14],⟨areaIndex (0,4,9),true,(544233/1000000)⟩⟩, .regular ⟨.polynomial 10,[51, 37, 49, 38, 15],⟨areaIndex (4,7,9),true,(48879/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(48879/500000)⟩, ⟨areaIndex (0,4,9),true,(544233/1000000)⟩, ⟨areaIndex (1,3,9),true,(142183/500000)⟩,
   ⟨areaIndex (3,5,7),true,(5927/31250)⟩, ⟨areaIndex (1,2,3),true,(60723/200000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩,
   ⟨areaIndex (2,5,9),true,(29107/250000)⟩, ⟨areaIndex (0,2,7),true,(110681/500000)⟩, ⟨areaIndex (0,2,5),true,(68267/500000)⟩,
   ⟨areaIndex (7,8,9),false,(91693/500000)⟩, ⟨areaIndex (4,5,7),false,(1408/3125)⟩, ⟨areaIndex (3,5,7),false,(108383/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[72, 38, 66, 57, 20],⟨areaIndex (0,5,9),true,(42711/250000)⟩⟩, .regular ⟨.polynomial 12,[65, 34, 0, 36, 13],⟨areaIndex (0,5,8),true,(113257/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[61, 36, 59, 5, 16],⟨areaIndex (1,5,7),true,(70637/250000)⟩⟩, .regular ⟨.polynomial 14,[0, 36, 60, 38, 15],⟨areaIndex (1,5,8),true,(148807/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[59, 39, 52, 7, 19],⟨areaIndex (3,5,8),true,(158181/1000000)⟩⟩, .regular ⟨.polynomial 16,[60, 38, 11, 0, 19],⟨areaIndex (2,5,8),true,(51493/500000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 39, 48, 41, 18],⟨areaIndex (3,5,8),true,(222479/1000000)⟩⟩, .regular ⟨.polynomial 18,[46, 40, 45, 42, 19],⟨areaIndex (4,5,8),true,(233311/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[66, 57, 5, 13, 19],⟨areaIndex (1,2,7),true,(13199/100000)⟩⟩, .regular ⟨.polynomial 20,[70, 51, 66, 63, 30],⟨areaIndex (2,5,9),true,(132443/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 48, 67, 53, 24],⟨areaIndex (1,4,9),true,(28061/100000)⟩⟩, .regular ⟨.polynomial 22,[65, 49, 1, 54, 25],⟨areaIndex (2,4,9),true,(47707/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(47707/500000)⟩, ⟨areaIndex (1,4,9),true,(28061/100000)⟩, ⟨areaIndex (2,5,9),true,(132443/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(13199/100000)⟩, ⟨areaIndex (4,5,8),true,(233311/1000000)⟩, ⟨areaIndex (3,5,8),true,(222479/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(51493/500000)⟩, ⟨areaIndex (3,5,8),true,(158181/1000000)⟩, ⟨areaIndex (1,5,8),true,(148807/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(70637/250000)⟩, ⟨areaIndex (0,5,8),true,(113257/1000000)⟩, ⟨areaIndex (0,5,9),true,(42711/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[51, 82, 46, 85, 12, 84, 25],⟨areaIndex (0,1,7),true,(12049/125000)⟩⟩, .regular ⟨.polynomial 24,[73, 20, 58, 88, 71, 82, 44],⟨areaIndex (1,4,7),true,(123389/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[53, 82, 48, 83, 14, 22, 27],⟨areaIndex (0,2,7),true,(132171/500000)⟩⟩, .regular ⟨.polynomial 26,[20, 88, 73, 84, 6, 82, 39],⟨areaIndex (0,4,7),true,(17663/125000)⟩⟩,
   .regular ⟨.polynomial 27,[65, 81, 51, 85, 10, 0, 44],⟨areaIndex (2,7,8),true,(130577/1000000)⟩⟩, .regular ⟨.polynomial 28,[52, 18, 50, 1, 51, 82, 45],⟨areaIndex (7,8,9),true,(14451/125000)⟩⟩,
   .regular ⟨.polynomial 28,[53, 19, 51, 2, 52, 83, 27],⟨areaIndex (0,4,5),true,(244571/500000)⟩⟩, .regular ⟨.polynomial 29,[88, 77, 71, 93, 4, 79, 43],⟨areaIndex (0,4,7),true,(17397/100000)⟩⟩,
   .regular ⟨.polynomial 30,[73, 78, 69, 80, 72, 79, 30],⟨areaIndex (1,2,3),true,(371397/1000000)⟩⟩, .regular ⟨.polynomial 31,[55, 81, 21, 80, 59, 79, 42],⟨areaIndex (4,5,7),true,(241811/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 42, 57, 11, 55, 8, 56],⟨areaIndex (1,4,8),false,(444793/1000000)⟩⟩, .regular ⟨.polynomial 33,[82, 75, 20, 79, 81, 76, 46],⟨areaIndex (3,5,7),true,(39791/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(39791/200000)⟩, ⟨areaIndex (1,4,8),false,(444793/1000000)⟩, ⟨areaIndex (4,5,7),true,(241811/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(371397/1000000)⟩, ⟨areaIndex (0,4,7),true,(17397/100000)⟩, ⟨areaIndex (0,4,5),true,(244571/500000)⟩,
   ⟨areaIndex (7,8,9),true,(14451/125000)⟩, ⟨areaIndex (2,7,8),true,(130577/1000000)⟩, ⟨areaIndex (0,4,7),true,(17663/125000)⟩,
   ⟨areaIndex (0,2,7),true,(132171/500000)⟩, ⟨areaIndex (1,4,7),true,(123389/1000000)⟩, ⟨areaIndex (0,1,7),true,(12049/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[0, 12, 58, 80, 66, 76, 40],⟨areaIndex (3,7,9),true,(132223/1000000)⟩⟩, .regular ⟨.polynomial 35,[71, 72, 67, 77, 68, 74, 38],⟨areaIndex (2,3,7),true,(120523/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[101, 71, 95, 84, 99, 0, 49],⟨areaIndex (0,3,7),true,(116157/1000000)⟩⟩, .regular ⟨.polynomial 37,[69, 79, 17, 72, 81, 5, 44],⟨areaIndex (4,7,9),true,(5289/50000)⟩⟩,
   .regular ⟨.polynomial 38,[103, 20, 90, 93, 100, 79, 5],⟨areaIndex (0,2,5),true,(143671/1000000)⟩⟩, .regular ⟨.polynomial 39,[103, 21, 88, 94, 101, 73, 58],⟨areaIndex (1,4,8),true,(59631/500000)⟩⟩,
   .regular ⟨.polynomial 40,[102, 66, 87, 95, 100, 22, 7],⟨areaIndex (0,5,9),true,(86637/500000)⟩⟩, .regular ⟨.polynomial 41,[100, 64, 19, 29, 99, 23, 58],⟨areaIndex (2,5,8),true,(10603/100000)⟩⟩,
   .regular ⟨.polynomial 42,[101, 66, 84, 1, 12, 22, 45],⟨areaIndex (0,2,7),true,(26941/100000)⟩⟩, .regular ⟨.polynomial 43,[12, 67, 7, 90, 91, 23, 47],⟨areaIndex (1,2,7),true,(190083/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[94, 68, 79, 91, 92, 72, 48],⟨areaIndex (1,4,7),true,(8669/50000)⟩⟩, .regular ⟨.polynomial 45,[95, 68, 79, 92, 5, 77, 48],⟨areaIndex (1,3,8),true,(154317/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(154317/1000000)⟩, ⟨areaIndex (1,4,7),true,(8669/50000)⟩, ⟨areaIndex (1,2,7),true,(190083/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(26941/100000)⟩, ⟨areaIndex (2,5,8),true,(10603/100000)⟩, ⟨areaIndex (0,5,9),true,(86637/500000)⟩,
   ⟨areaIndex (1,4,8),true,(59631/500000)⟩, ⟨areaIndex (0,2,5),true,(143671/1000000)⟩, ⟨areaIndex (4,7,9),true,(5289/50000)⟩,
   ⟨areaIndex (0,3,7),true,(116157/1000000)⟩, ⟨areaIndex (2,3,7),true,(120523/1000000)⟩, ⟨areaIndex (3,7,9),true,(132223/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[94, 69, 77, 93, 0, 70, 50],⟨areaIndex (1,7,8),true,(49901/500000)⟩⟩, .regular ⟨.polynomial 47,[93, 71, 82, 27, 89, 79, 50],⟨areaIndex (2,3,7),true,(66803/500000)⟩⟩,
   .regular ⟨.polynomial 48,[84, 20, 76, 79, 81, 73, 52],⟨areaIndex (4,7,8),true,(104207/1000000)⟩⟩, .regular ⟨.polynomial 49,[108, 73, 20, 86, 10, 11, 55],⟨areaIndex (0,7,9),true,(275799/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 74, 99, 87, 102, 15, 57],⟨areaIndex (1,7,9),true,(48739/250000)⟩⟩, .regular ⟨.polynomial 51,[14, 1, 16],⟨areaIndex (0,3,9),true,(524179/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[105, 2, 51],⟨areaIndex (0,8,9),true,(185413/1000000)⟩⟩, .regular ⟨.polynomial 53,[9, 101, 5],⟨areaIndex (1,2,3),true,(416689/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 9, 96],⟨areaIndex (1,2,4),true,(456463/1000000)⟩⟩, .regular ⟨.polynomial 55,[15, 41, 37],⟨areaIndex (1,4,5),true,(25069/50000)⟩⟩,
   .regular ⟨.polynomial 56,[42, 9, 81],⟨areaIndex (1,5,7),true,(341609/1000000)⟩⟩, .regular ⟨.polynomial 57,[99, 30, 8],⟨areaIndex (2,4,8),true,(40973/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(40973/125000)⟩, ⟨areaIndex (1,5,7),true,(341609/1000000)⟩, ⟨areaIndex (1,4,5),true,(25069/50000)⟩,
   ⟨areaIndex (1,2,4),true,(456463/1000000)⟩, ⟨areaIndex (1,2,3),true,(416689/1000000)⟩, ⟨areaIndex (0,8,9),true,(185413/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(524179/1000000)⟩, ⟨areaIndex (1,7,9),true,(48739/250000)⟩, ⟨areaIndex (0,7,9),true,(275799/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(104207/1000000)⟩, ⟨areaIndex (2,3,7),true,(66803/500000)⟩, ⟨areaIndex (1,7,8),true,(49901/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 58,[16, 31, 83],⟨areaIndex (2,5,7),true,(329607/1000000)⟩⟩, .regular ⟨.polynomial 59,[90, 24, 31],⟨areaIndex (3,8,9),true,(340831/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 22, 32],⟨areaIndex (4,8,9),true,(65119/200000)⟩⟩, .regular ⟨.polynomial 61,[86, 84, 33],⟨areaIndex (5,7,9),true,(37701/125000)⟩⟩,
   .regular ⟨.polynomial 62,[95],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 63,[99],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[10],⟨areaIndex (1,2,5),true,(416689/1000000)⟩⟩, .regular ⟨.polynomial 65,[36],⟨areaIndex (0,2,5),true,(244571/500000)⟩⟩,
   .regular ⟨.polynomial 66,[102],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[87, 109, 37, 24, 15, 111, 100],⟨areaIndex (3,7,9),true,(69243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[86, 50, 56, 123, 132, 118, 117],⟨areaIndex (1,3,8),true,(27571/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[87, 51, 57, 124, 46, 24, 12],⟨areaIndex (1,7,8),true,(137021/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(137021/1000000)⟩, ⟨areaIndex (1,3,8),true,(27571/125000)⟩, ⟨areaIndex (3,7,9),true,(69243/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(244571/500000)⟩, ⟨areaIndex (1,2,5),true,(416689/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (5,7,9),true,(37701/125000)⟩,
   ⟨areaIndex (4,8,9),true,(65119/200000)⟩, ⟨areaIndex (3,8,9),true,(340831/1000000)⟩, ⟨areaIndex (2,5,7),true,(329607/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[88, 52, 58, 125, 33, 105, 36],⟨areaIndex (3,7,8),true,(56331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[88, 33, 21, 41, 136, 16, 122],⟨areaIndex (1,2,7),true,(103447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[88, 97, 125, 60, 129, 108, 107],⟨areaIndex (3,4,8),true,(9909/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[87, 25, 121, 1, 136, 132, 130],⟨areaIndex (0,4,7),true,(106939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[88, 26, 122, 2, 34, 16, 1],⟨areaIndex (4,7,8),true,(133619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,3,5, false⟩,[86, 7, 24, 123, 124, 107],⟨areaIndex (3,5,7),true,(52729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,5, false⟩,[87, 8, 25, 124, 20, 112, 104],⟨areaIndex (4,5,7),true,(12637/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[86, 39, 26, 32, 138, 132, 24],⟨areaIndex (0,7,8),true,(112337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[86, 103, 8, 64, 128, 114, 113],⟨areaIndex (3,4,8),true,(25541/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[85, 2, 20, 121, 123, 112, 111],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[86, 62, 38, 22, 14, 51],⟨areaIndex (0,5,8),true,(94141/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[17, 19, 1, 5, 17],⟨areaIndex (3,5,7),false,(41141/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(41141/125000)⟩, ⟨areaIndex (0,5,8),true,(94141/500000)⟩, ⟨areaIndex (3,7,9),true,(156401/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25541/250000)⟩, ⟨areaIndex (0,7,8),true,(112337/1000000)⟩, ⟨areaIndex (4,5,7),true,(12637/50000)⟩,
   ⟨areaIndex (3,5,7),true,(52729/250000)⟩, ⟨areaIndex (4,7,8),true,(133619/1000000)⟩, ⟨areaIndex (0,4,7),true,(106939/500000)⟩,
   ⟨areaIndex (3,4,8),true,(9909/100000)⟩, ⟨areaIndex (1,2,7),true,(103447/500000)⟩, ⟨areaIndex (3,7,8),true,(56331/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[18, 105, 22, 65, 18],⟨areaIndex (3,8,9),false,(235829/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[0, 55, 3, 12, 66, 115],⟨areaIndex (3,5,7),true,(47909/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,9, false⟩,[1, 56, 4, 13, 1],⟨areaIndex (3,7,9),false,(60847/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[2, 57, 5, 14, 121, 67, 113],⟨areaIndex (4,5,7),true,(70771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[23, 24, 48, 0, 145, 20, 144],⟨areaIndex (0,2,7),true,(361173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[24, 25, 49, 1, 24],⟨areaIndex (4,5,7),false,(379749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,9, false⟩,[25, 26, 50, 2, 25],⟨areaIndex (4,7,9),false,(40489/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[26, 112, 28, 71, 132, 69],⟨areaIndex (2,5,8),true,(30313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[92, 62, 113, 115, 6, 122],⟨areaIndex (3,5,8),true,(117519/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,7, false⟩,[93, 63, 114, 116, 9, 11],⟨areaIndex (3,7,8),false,(124023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,9, false⟩,[94, 64, 115, 117, 28, 7],⟨areaIndex (3,8,9),false,(452061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[95, 65, 116, 118, 7, 121],⟨areaIndex (4,5,8),true,(123/500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(123/500)⟩, ⟨areaIndex (3,8,9),false,(452061/1000000)⟩, ⟨areaIndex (3,7,8),false,(124023/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(117519/500000)⟩, ⟨areaIndex (2,5,8),true,(30313/250000)⟩, ⟨areaIndex (4,7,9),false,(40489/200000)⟩,
   ⟨areaIndex (4,5,7),false,(379749/1000000)⟩, ⟨areaIndex (0,2,7),true,(361173/1000000)⟩, ⟨areaIndex (4,5,7),true,(70771/250000)⟩,
   ⟨areaIndex (3,7,9),false,(60847/250000)⟩, ⟨areaIndex (3,5,7),true,(47909/200000)⟩, ⟨areaIndex (3,8,9),false,(235829/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,4,7, false⟩,[96, 66, 117, 119, 6, 56],⟨areaIndex (4,7,8),false,(161899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[97, 67, 118, 120, 32, 6],⟨areaIndex (4,8,9),false,(55219/125000)⟩⟩,
   .regular ⟨.polynomial 67,[21, 121],⟨areaIndex (2,4,5),true,(733469/1000000)⟩⟩, .regular ⟨.polynomial 68,[26, 122],⟨areaIndex (3,5,9),true,(11133/15625)⟩⟩,
   .regular ⟨.polynomial 69,[23, 123],⟨areaIndex (4,5,9),true,(733469/1000000)⟩⟩, .regular ⟨.polynomial 70,[12, 62, 51],⟨areaIndex (0,2,3),true,(76367/125000)⟩⟩,
   .regular ⟨.polynomial 71,[13, 26, 142],⟨areaIndex (0,2,4),true,(668051/1000000)⟩⟩, .regular ⟨.polynomial 72,[156, 20, 7],⟨areaIndex (0,4,5),true,(263641/500000)⟩⟩,
   .regular ⟨.polynomial 73,[21, 24, 127],⟨areaIndex (0,5,7),true,(393619/1000000)⟩⟩, .regular ⟨.polynomial 74,[13, 76, 128],⟨areaIndex (2,5,7),true,(344829/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[33, 24, 76],⟨areaIndex (3,8,9),true,(384671/1000000)⟩⟩, .regular ⟨.polynomial 75,[12, 34, 25],⟨areaIndex (7,8,9),false,(91499/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(91499/500000)⟩, ⟨areaIndex (3,8,9),true,(384671/1000000)⟩, ⟨areaIndex (2,5,7),true,(344829/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(393619/1000000)⟩, ⟨areaIndex (0,4,5),true,(263641/500000)⟩, ⟨areaIndex (0,2,4),true,(668051/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(76367/125000)⟩, ⟨areaIndex (4,5,9),true,(733469/1000000)⟩, ⟨areaIndex (3,5,9),true,(11133/15625)⟩,
   ⟨areaIndex (2,4,5),true,(733469/1000000)⟩, ⟨areaIndex (4,8,9),false,(55219/125000)⟩, ⟨areaIndex (4,7,8),false,(161899/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 76,[171, 150, 6, 157, 120],⟨areaIndex (0,2,9),true,(94331/1000000)⟩⟩, .regular ⟨.polynomial 77,[42, 144, 158, 3, 119],⟨areaIndex (2,5,9),true,(3877/25000)⟩⟩,
   .regular ⟨.polynomial 78,[154, 0, 152, 11, 41],⟨areaIndex (2,4,9),true,(47727/500000)⟩⟩, .regular ⟨.polynomial 79,[157, 30, 40, 144, 17],⟨areaIndex (1,3,4),true,(60501/250000)⟩⟩,
   .regular ⟨.polynomial 80,[158, 5, 41, 30, 18],⟨areaIndex (1,3,9),true,(2833/5000)⟩⟩, .regular ⟨.polynomial 81,[20, 31, 13, 40, 18],⟨areaIndex (3,5,7),true,(32361/125000)⟩⟩,
   .regular ⟨.polynomial 9,[11, 13, 10, 3, 118],⟨areaIndex (0,4,9),true,(153227/250000)⟩⟩, .regular ⟨.polynomial 82,[47, 14, 11, 5, 119],⟨areaIndex (0,5,9),true,(499719/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 137, 0, 139, 116],⟨areaIndex (0,5,8),true,(44983/200000)⟩⟩, .regular ⟨.polynomial 18,[29, 138, 16, 140, 117],⟨areaIndex (4,5,8),true,(255937/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[158, 4, 12, 151, 28],⟨areaIndex (2,3,7),true,(147849/1000000)⟩⟩, .regular ⟨.polynomial 84,[46, 140, 12, 142, 11],⟨areaIndex (3,5,8),true,(50549/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(50549/200000)⟩, ⟨areaIndex (2,3,7),true,(147849/1000000)⟩, ⟨areaIndex (4,5,8),true,(255937/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(44983/200000)⟩, ⟨areaIndex (0,5,9),true,(499719/1000000)⟩, ⟨areaIndex (0,4,9),true,(153227/250000)⟩,
   ⟨areaIndex (3,5,7),true,(32361/125000)⟩, ⟨areaIndex (1,3,9),true,(2833/5000)⟩, ⟨areaIndex (1,3,4),true,(60501/250000)⟩,
   ⟨areaIndex (2,4,9),true,(47727/500000)⟩, ⟨areaIndex (2,5,9),true,(3877/25000)⟩, ⟨areaIndex (0,2,9),true,(94331/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 85,[11, 56, 4, 155, 133],⟨areaIndex (2,5,9),true,(159849/1000000)⟩⟩, .regular ⟨.polynomial 22,[163, 20, 0, 152, 55],⟨areaIndex (2,4,9),true,(21109/200000)⟩⟩,
   .regular ⟨.polynomial 28,[145, 7, 143, 46, 58, 175, 14],⟨areaIndex (0,4,5),true,(143363/250000)⟩⟩, .regular ⟨.polynomial 86,[0, 10, 22, 185, 7, 11, 138],⟨areaIndex (1,3,5),true,(162321/250000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 170, 18, 12, 164, 0, 136],⟨areaIndex (4,5,7),true,(305541/1000000)⟩⟩, .regular ⟨.polynomial 87,[165, 12, 160, 13, 3, 171, 137],⟨areaIndex (4,7,9),true,(122501/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[1, 55, 149, 14, 8, 172, 29],⟨areaIndex (1,3,5),true,(87787/125000)⟩⟩, .regular ⟨.polynomial 31,[63, 15, 1, 0, 26, 173, 136],⟨areaIndex (4,5,7),true,(80701/250000)⟩⟩,
   .regular ⟨.polynomial 36,[191, 161, 25, 174, 189, 9, 139],⟨areaIndex (0,3,7),true,(24777/200000)⟩⟩, .regular ⟨.polynomial 37,[29, 169, 8, 162, 171, 1, 60],⟨areaIndex (4,7,9),true,(122547/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[153, 161, 57, 29, 10, 0, 32],⟨areaIndex (3,5,7),true,(276753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[147, 13, 14, 184, 2, 164, 0],⟨areaIndex (3,7,8),true,(31303/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(31303/250000)⟩, ⟨areaIndex (3,5,7),true,(276753/1000000)⟩, ⟨areaIndex (4,7,9),true,(122547/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(24777/200000)⟩, ⟨areaIndex (4,5,7),true,(80701/250000)⟩, ⟨areaIndex (1,3,5),true,(87787/125000)⟩,
   ⟨areaIndex (4,7,9),true,(122501/1000000)⟩, ⟨areaIndex (4,5,7),true,(305541/1000000)⟩, ⟨areaIndex (1,3,5),true,(162321/250000)⟩,
   ⟨areaIndex (0,4,5),true,(143363/250000)⟩, ⟨areaIndex (2,4,9),true,(21109/200000)⟩, ⟨areaIndex (2,5,9),true,(159849/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  exact false_of_endpoints (l := 0) (u := 38)
    (index := areaIndex (3,7,8)) (low := (31303/250000))
    (high := (124023/1000000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmpmmStage0
