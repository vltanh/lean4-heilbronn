module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmpmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(582047/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((67227/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((415111/1000000),(907/1000)), ((520297/1000000),(907/1000)), ((21133/200000),(666707/1000000)), ((383103/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,8,9) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(830641751881/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (3,4,5),false,(569605039027/1000000000000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩,
   ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(98284231301/125000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(107760304620197/157000000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(225799895227/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(430394960973/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(465941334693/1000000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(187176732467/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(84996271703/250000000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (830641751881/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (569605039027/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (30599867711/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (161282235907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (46222782209/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (98284231301/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (107760304620197/157000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (225799895227/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (430394960973/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (465941334693/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (187176732467/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (84996271703/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 4 2 5 8 9

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 2 4 3 5 7 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 3 5 0 4 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 5 1 4 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 5 2 4 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 7 0 4 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 8 0 2 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,4,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,4,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,5,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,7,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,4,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (1,4,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (1,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,5,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,5,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,5,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,4,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (4,8,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 0 3 4 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 0 4 8 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 7 0 3 4 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 7 0 2 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 4 7 0 2 3 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 8 0 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 9 2 3 5 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 9 0 2 4 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,3,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,5,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,5,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,1,4,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 9 0 3 5 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((-1),[(1,4,9),(4,8,9)]), ((1023/1000),[(1,4,9)]), ((-1023/1000),[(1,8,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 1) (c := 0) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((-1),[(2,4,9),(4,8,9)]), ((1023/1000),[(2,4,9)]), ((-1023/1000),[(2,8,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 0) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation51 : Relation := .fan (0,3,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,5,9) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (4,5,9) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,4,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (3,4,5,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 8 0 1 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 4 9 1 3 5 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,5,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,3,4,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,4,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def terms64 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms65 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms66 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms67 : SignedPoly := [((1),[(0,2,3),(0,2,8)]), ((-1156/625),[(0,2,3)]), ((1156/625),[(2,3,8)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 8) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hs,
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   clause64_holds S hbox hs,
   clause65_holds S hbox hs,
   clause66_holds S hbox hs,
   clause67_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 45, 40],⟨areaIndex (2,3,7),false,(491889/1000000)⟩⟩, .regular ⟨.polynomial 1,[50, 38, 49, 41, 3],⟨areaIndex (2,3,7),true,(115823/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 36, 49, 39, 1],⟨areaIndex (3,5,9),true,(24739/250000)⟩⟩, .regular ⟨.polynomial 3,[75, 42, 68, 52, 23],⟨areaIndex (2,4,8),true,(153639/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 68, 31, 76, 46, 69, 21],⟨areaIndex (2,8,9),true,(6727/62500)⟩⟩, .regular ⟨.polynomial 5,[42, 49, 39, 51, 2, 50, 9],⟨areaIndex (5,7,9),true,(4767/50000)⟩⟩,
   .regular ⟨.polynomial 6,[72, 3, 36, 75, 70, 43, 8],⟨areaIndex (0,7,9),true,(107261/1000000)⟩⟩, .regular ⟨.polynomial 7,[61, 4, 37, 63, 60, 44, 9],⟨areaIndex (1,7,9),true,(137783/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 5, 38, 56, 52, 45, 10],⟨areaIndex (2,7,9),true,(6599/50000)⟩⟩, .regular ⟨.polynomial 9,[76, 43, 71, 49, 73, 46, 9],⟨areaIndex (0,3,7),true,(93711/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[83, 41, 59, 71, 82, 45, 30],⟨areaIndex (2,7,8),true,(50209/500000)⟩⟩, .regular ⟨.polynomial 11,[1, 77, 51],⟨areaIndex (0,3,4),true,(279711/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(279711/1000000)⟩, ⟨areaIndex (2,7,8),true,(50209/500000)⟩, ⟨areaIndex (0,3,7),true,(93711/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(6599/50000)⟩, ⟨areaIndex (1,7,9),true,(137783/1000000)⟩, ⟨areaIndex (0,7,9),true,(107261/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(4767/50000)⟩, ⟨areaIndex (2,8,9),true,(6727/62500)⟩, ⟨areaIndex (2,4,8),true,(153639/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(24739/250000)⟩, ⟨areaIndex (2,3,7),true,(115823/1000000)⟩, ⟨areaIndex (2,3,7),false,(491889/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[78, 5, 42],⟨areaIndex (0,4,9),true,(293261/1000000)⟩⟩, .regular ⟨.polynomial 13,[67, 5, 43],⟨areaIndex (1,4,9),true,(323783/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 59, 54],⟨areaIndex (2,3,4),true,(301823/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 58, 47],⟨areaIndex (2,4,5),true,(339639/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[61, 7, 46],⟨areaIndex (2,4,9),true,(15899/50000)⟩⟩, .regular ⟨.polynomial 17,[60, 6, 45],⟨areaIndex (2,5,7),true,(143209/500000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 13, 45],⟨areaIndex (2,5,9),true,(4588/15625)⟩⟩, .regular ⟨.polynomial 19,[52, 49, 13],⟨areaIndex (4,5,9),true,(14067/50000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,9),false,(660361/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(34101/50000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(35933/50000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(11037/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(11037/15625)⟩, ⟨areaIndex (2,5,9),false,(35933/50000)⟩, ⟨areaIndex (2,4,5),false,(34101/50000)⟩,
   ⟨areaIndex (2,4,9),false,(660361/1000000)⟩, ⟨areaIndex (4,5,9),true,(14067/50000)⟩, ⟨areaIndex (2,5,9),true,(4588/15625)⟩,
   ⟨areaIndex (2,5,7),true,(143209/500000)⟩, ⟨areaIndex (2,4,9),true,(15899/50000)⟩, ⟨areaIndex (2,4,5),true,(339639/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(301823/1000000)⟩, ⟨areaIndex (1,4,9),true,(323783/1000000)⟩, ⟨areaIndex (0,4,9),true,(293261/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[91],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 23,[66],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 24,[10],⟨areaIndex (2,3,4),false,(660361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[44, 59, 90, 92, 102, 81, 79],⟨areaIndex (1,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[45, 60, 91, 93, 102, 14, 78],⟨areaIndex (1,8,9),true,(28591/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[46, 61, 92, 94, 102, 14, 77],⟨areaIndex (2,3,8),true,(262637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[47, 62, 93, 95, 101, 75, 12],⟨areaIndex (2,7,8),true,(12747/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[48, 63, 94, 96, 101, 14, 12],⟨areaIndex (2,8,9),true,(144013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 68, 75, 2, 111, 110, 108],⟨areaIndex (0,1,8),true,(100501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[7, 69, 76, 3, 6, 35],⟨areaIndex (3,4,8),false,(135531/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[12, 66, 77, 30, 81, 72, 31],⟨areaIndex (3,8,9),true,(94341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[14, 65, 26, 80, 8, 82],⟨areaIndex (2,3,7),false,(28829/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(28829/62500)⟩, ⟨areaIndex (3,8,9),true,(94341/1000000)⟩, ⟨areaIndex (3,4,8),false,(135531/250000)⟩,
   ⟨areaIndex (0,1,8),true,(100501/1000000)⟩, ⟨areaIndex (2,8,9),true,(144013/1000000)⟩, ⟨areaIndex (2,7,8),true,(12747/100000)⟩,
   ⟨areaIndex (2,3,8),true,(262637/1000000)⟩, ⟨areaIndex (1,8,9),true,(28591/200000)⟩, ⟨areaIndex (1,7,8),true,(115293/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(660361/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[13, 63, 4, 79, 34, 73, 70],⟨areaIndex (3,7,8),true,(95953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[39, 70, 74, 77, 110, 109, 12],⟨areaIndex (0,2,7),true,(127983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[40, 71, 75, 78, 106, 25, 100],⟨areaIndex (0,7,9),true,(31213/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[41, 72, 76, 79, 94, 25, 89],⟨areaIndex (1,7,9),true,(20131/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[42, 73, 77, 80, 25, 88],⟨areaIndex (2,3,7),true,(119549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[43, 74, 78, 81, 88, 24, 22],⟨areaIndex (2,7,9),true,(16249/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[44, 75, 79, 82, 7, 71, 69],⟨areaIndex (7,8,9),true,(123587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[9, 74, 6, 83, 121, 120, 10],⟨areaIndex (0,1,7),true,(114593/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[110, 5, 74],⟨areaIndex (0,4,9),true,(68413/200000)⟩⟩, .regular ⟨.polynomial 26,[99, 5, 75],⟨areaIndex (1,4,9),true,(43381/125000)⟩⟩,
   .regular ⟨.polynomial 27,[97, 18, 74],⟨areaIndex (1,5,7),true,(301293/1000000)⟩⟩, .regular ⟨.polynomial 28,[98, 18, 74],⟨areaIndex (1,5,9),true,(65791/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(65791/200000)⟩, ⟨areaIndex (1,5,7),true,(301293/1000000)⟩, ⟨areaIndex (1,4,9),true,(43381/125000)⟩,
   ⟨areaIndex (0,4,9),true,(68413/200000)⟩, ⟨areaIndex (0,1,7),true,(114593/1000000)⟩, ⟨areaIndex (7,8,9),true,(123587/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(16249/100000)⟩, ⟨areaIndex (2,3,7),true,(119549/1000000)⟩, ⟨areaIndex (1,7,9),true,(20131/125000)⟩,
   ⟨areaIndex (0,7,9),true,(31213/200000)⟩, ⟨areaIndex (0,2,7),true,(127983/500000)⟩, ⟨areaIndex (3,7,8),true,(95953/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[7, 93, 88],⟨areaIndex (2,3,4),true,(305549/1000000)⟩⟩, .regular ⟨.polynomial 29,[19, 92, 85],⟨areaIndex (2,3,5),true,(448637/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[95, 8, 80],⟨areaIndex (2,4,9),true,(34849/100000)⟩⟩, .regular ⟨.polynomial 31,[94, 20, 79],⟨areaIndex (2,5,7),true,(31347/100000)⟩⟩,
   .regular ⟨.polynomial 32,[95, 20, 79],⟨areaIndex (2,5,9),true,(330013/1000000)⟩⟩, .regular ⟨.polynomial 33,[93, 16, 84],⟨areaIndex (3,4,8),true,(281953/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[85, 84, 11],⟨areaIndex (4,8,9),true,(309587/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 92, 5, 95, 57],⟨areaIndex (2,3,7),true,(1924/15625)⟩⟩,
   .regular ⟨.polynomial 2,[6, 90, 103, 93, 20],⟨areaIndex (3,5,9),true,(27301/250000)⟩⟩, .regular ⟨.polynomial 35,[32, 98, 124, 7, 35],⟨areaIndex (0,3,5),true,(14883/50000)⟩⟩,
   .regular ⟨.polynomial 5,[95, 7, 92, 42, 1, 103, 31],⟨areaIndex (5,7,9),true,(11229/100000)⟩⟩, .regular ⟨.polynomial 36,[47, 102, 5, 34, 124, 9, 37],⟨areaIndex (0,3,8),true,(107329/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(107329/500000)⟩, ⟨areaIndex (5,7,9),true,(11229/100000)⟩, ⟨areaIndex (0,3,5),true,(14883/50000)⟩,
   ⟨areaIndex (3,5,9),true,(27301/250000)⟩, ⟨areaIndex (2,3,7),true,(1924/15625)⟩, ⟨areaIndex (4,8,9),true,(309587/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(281953/1000000)⟩, ⟨areaIndex (2,5,9),true,(330013/1000000)⟩, ⟨areaIndex (2,5,7),true,(31347/100000)⟩,
   ⟨areaIndex (2,4,9),true,(34849/100000)⟩, ⟨areaIndex (2,3,5),true,(448637/1000000)⟩, ⟨areaIndex (2,3,4),true,(305549/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[125, 7, 5, 35, 15, 103, 38],⟨areaIndex (0,8,9),true,(218289/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 23, 126, 5, 1, 106, 81],⟨areaIndex (2,7,8),true,(131741/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[134, 99, 129, 6, 37, 102, 40],⟨areaIndex (0,3,7),true,(16847/125000)⟩⟩, .regular ⟨.polynomial 40,[136, 96, 5, 108, 38, 103, 37],⟨areaIndex (0,4,7),true,(2081/20000)⟩⟩,
   .regular ⟨.polynomial 41,[137, 96, 14, 129, 39, 10, 83],⟨areaIndex (2,4,8),true,(161087/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 95, 102, 14, 13, 103, 41],⟨areaIndex (2,3,7),true,(7311/50000)⟩⟩,
   .regular ⟨.polynomial 43,[138, 7, 133, 24, 41, 96, 44],⟨areaIndex (0,7,9),true,(160491/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 3, 107],⟨areaIndex (0,3,4),true,(165913/500000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 131, 104],⟨areaIndex (0,3,5),true,(200329/500000)⟩⟩, .regular ⟨.polynomial 12,[5, 2, 99],⟨areaIndex (0,4,9),true,(357541/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[133, 9, 97],⟨areaIndex (0,5,9),true,(404289/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 116, 111],⟨areaIndex (2,3,4),true,(16611/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(16611/50000)⟩, ⟨areaIndex (0,5,9),true,(404289/1000000)⟩, ⟨areaIndex (0,4,9),true,(357541/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(200329/500000)⟩, ⟨areaIndex (0,3,4),true,(165913/500000)⟩, ⟨areaIndex (0,7,9),true,(160491/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(7311/50000)⟩, ⟨areaIndex (2,4,8),true,(161087/1000000)⟩, ⟨areaIndex (0,4,7),true,(2081/20000)⟩,
   ⟨areaIndex (0,3,7),true,(16847/125000)⟩, ⟨areaIndex (2,7,8),true,(131741/1000000)⟩, ⟨areaIndex (0,8,9),true,(218289/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[7, 115, 104],⟨areaIndex (2,4,5),true,(347087/1000000)⟩⟩, .regular ⟨.polynomial 17,[116, 11, 101],⟨areaIndex (2,5,7),true,(317741/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[107, 104, 15],⟨areaIndex (4,5,9),true,(29829/100000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,9),false,(652913/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[25],⟨areaIndex (2,4,5),false,(65151/100000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(70171/100000)⟩⟩,
   .regular ⟨.polynomial 21,[25],⟨areaIndex (4,5,9),false,(669987/1000000)⟩⟩, .regular ⟨.polynomial 23,[29],⟨areaIndex (3,4,5),false,(551363/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,3,4),false,(652913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[98, 113, 144, 146, 37, 135, 34],⟨areaIndex (1,7,8),true,(60277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[99, 114, 145, 147, 156, 36, 34],⟨areaIndex (1,8,9),true,(151731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[100, 115, 146, 148, 156, 11, 33],⟨areaIndex (2,3,8),true,(268467/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(268467/1000000)⟩, ⟨areaIndex (1,8,9),true,(151731/1000000)⟩, ⟨areaIndex (1,7,8),true,(60277/500000)⟩,
   ⟨areaIndex (2,3,4),false,(652913/1000000)⟩, ⟨areaIndex (3,4,5),false,(551363/1000000)⟩, ⟨areaIndex (4,5,9),false,(669987/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(70171/100000)⟩, ⟨areaIndex (2,4,5),false,(65151/100000)⟩, ⟨areaIndex (2,4,9),false,(652913/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(29829/100000)⟩, ⟨areaIndex (2,5,7),true,(317741/1000000)⟩, ⟨areaIndex (2,4,5),true,(347087/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[101, 116, 147, 149, 46, 129, 10],⟨areaIndex (2,7,8),true,(13947/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[102, 117, 148, 150, 155, 34, 32],⟨areaIndex (2,8,9),true,(152031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[60, 122, 129, 2, 159, 61],⟨areaIndex (0,2,8),true,(26711/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[61, 123, 130, 3, 6, 7],⟨areaIndex (3,4,8),false,(530883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[62, 124, 131, 4, 12, 126, 9],⟨areaIndex (4,8,9),false,(569369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[12, 121, 132, 24, 136, 127, 32],⟨areaIndex (3,8,9),true,(48503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[14, 120, 48, 135, 3, 155, 29],⟨areaIndex (0,7,8),true,(58311/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[15, 121, 49, 136, 10, 138],⟨areaIndex (2,3,7),false,(453667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[14, 119, 6, 135, 14],⟨areaIndex (2,8,9),false,(51571/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[15, 120, 7, 136, 27, 130, 127],⟨areaIndex (3,7,8),true,(100053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[14, 127, 131, 134, 167, 166, 69],⟨areaIndex (0,2,7),true,(10273/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[15, 128, 132, 135, 163, 25, 24],⟨areaIndex (0,7,9),true,(95063/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(95063/500000)⟩, ⟨areaIndex (0,2,7),true,(10273/40000)⟩, ⟨areaIndex (3,7,8),true,(100053/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(51571/100000)⟩, ⟨areaIndex (2,3,7),false,(453667/1000000)⟩, ⟨areaIndex (0,7,8),true,(58311/500000)⟩,
   ⟨areaIndex (3,8,9),true,(48503/500000)⟩, ⟨areaIndex (4,8,9),false,(569369/1000000)⟩, ⟨areaIndex (3,4,8),false,(530883/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(26711/200000)⟩, ⟨areaIndex (2,8,9),true,(152031/1000000)⟩, ⟨areaIndex (2,7,8),true,(13947/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[16, 129, 133, 136, 151, 50, 48],⟨areaIndex (1,7,9),true,(3513/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[17, 130, 134, 137, 144, 46, 44],⟨areaIndex (2,7,9),true,(176071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[18, 131, 135, 138, 8, 43, 125],⟨areaIndex (7,8,9),true,(4069/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[11, 130, 5, 139, 177, 176, 66],⟨areaIndex (0,1,7),true,(115127/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[36, 4, 130],⟨areaIndex (0,4,9),true,(48397/125000)⟩⟩, .regular ⟨.polynomial 46,[164, 10, 129],⟨areaIndex (0,5,7),true,(151311/500000)⟩⟩,
   .regular ⟨.polynomial 26,[156, 5, 132],⟨areaIndex (1,4,9),true,(7233/20000)⟩⟩, .regular ⟨.polynomial 27,[154, 21, 131],⟨areaIndex (1,5,7),true,(153277/500000)⟩⟩,
   .regular ⟨.polynomial 28,[155, 21, 131],⟨areaIndex (1,5,9),true,(337731/1000000)⟩⟩, .regular ⟨.polynomial 29,[21, 148, 141],⟨areaIndex (2,3,5),true,(454467/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[151, 8, 136],⟨areaIndex (2,4,9),true,(362071/1000000)⟩⟩, .regular ⟨.polynomial 31,[150, 22, 135],⟨areaIndex (2,5,7),true,(32547/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(32547/100000)⟩, ⟨areaIndex (2,4,9),true,(362071/1000000)⟩, ⟨areaIndex (2,3,5),true,(454467/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(337731/1000000)⟩, ⟨areaIndex (1,5,7),true,(153277/500000)⟩, ⟨areaIndex (1,4,9),true,(7233/20000)⟩,
   ⟨areaIndex (0,5,7),true,(151311/500000)⟩, ⟨areaIndex (0,4,9),true,(48397/125000)⟩, ⟨areaIndex (0,1,7),true,(115127/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(4069/31250)⟩, ⟨areaIndex (2,7,9),true,(176071/1000000)⟩, ⟨areaIndex (1,7,9),true,(3513/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[151, 22, 135],⟨areaIndex (2,5,9),true,(338031/1000000)⟩⟩, .regular ⟨.polynomial 33,[149, 15, 140],⟨areaIndex (3,4,8),true,(286053/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[141, 140, 11],⟨areaIndex (4,8,9),true,(19763/62500)⟩⟩, .regular ⟨.polynomial 47,[169, 4, 168, 46, 18],⟨areaIndex (1,2,4),true,(94343/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 146, 159, 149, 20],⟨areaIndex (3,5,9),true,(28057/250000)⟩⟩, .regular ⟨.polynomial 5,[150, 6, 147, 40, 0, 158, 32],⟨areaIndex (5,7,9),true,(116997/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[46, 157, 4, 89, 179, 8, 37],⟨areaIndex (0,3,8),true,(234737/1000000)⟩⟩, .regular ⟨.polynomial 37,[180, 6, 4, 90, 14, 158, 38],⟨areaIndex (0,8,9),true,(238931/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[189, 149, 47, 161, 91, 156, 90],⟨areaIndex (0,4,7),true,(14667/125000)⟩⟩, .regular ⟨.polynomial 41,[190, 149, 11, 182, 92, 7, 136],⟨areaIndex (2,4,8),true,(163003/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[49, 148, 155, 17, 16, 156, 39],⟨areaIndex (0,3,7),true,(37841/250000)⟩⟩, .regular ⟨.polynomial 42,[13, 149, 156, 12, 11, 157, 40],⟨areaIndex (2,3,7),true,(3963/25000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(3963/25000)⟩, ⟨areaIndex (0,3,7),true,(37841/250000)⟩, ⟨areaIndex (2,4,8),true,(163003/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(14667/125000)⟩, ⟨areaIndex (0,8,9),true,(238931/1000000)⟩, ⟨areaIndex (0,3,8),true,(234737/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(116997/1000000)⟩, ⟨areaIndex (3,5,9),true,(28057/250000)⟩, ⟨areaIndex (1,2,4),true,(94343/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(19763/62500)⟩, ⟨areaIndex (3,4,8),true,(286053/1000000)⟩, ⟨areaIndex (2,5,9),true,(338031/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 11,[1, 3, 160],⟨areaIndex (0,3,4),true,(3617/10000)⟩⟩, .regular ⟨.polynomial 12,[4, 25, 151],⟨areaIndex (0,4,9),true,(200231/500000)⟩⟩,
   .regular ⟨.polynomial 45,[185, 6, 149],⟨areaIndex (0,5,9),true,(424931/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 168, 163],⟨areaIndex (2,3,4),true,(8613/25000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 167, 156],⟨areaIndex (2,4,5),true,(349003/1000000)⟩⟩, .regular ⟨.polynomial 19,[158, 155, 11],⟨areaIndex (4,5,9),true,(302997/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (2,4,9),false,(650997/1000000)⟩⟩, .regular ⟨.polynomial 20,[20],⟨areaIndex (2,4,5),false,(637929/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(697003/1000000)⟩⟩, .regular ⟨.polynomial 21,[20],⟨areaIndex (4,5,9),false,(661969/1000000)⟩⟩,
   .support 49 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [27, 41] ⟨areaIndex (1,8,9),true,(160367/1000000)⟩, .support 50 ⟨areaIndex (2,4,9), areaIndex (4,8,9), areaIndex (2,8,9), (1023/1000)⟩ [24, 42] ⟨areaIndex (2,8,9),true,(160553/1000000)⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(160553/1000000)⟩, ⟨areaIndex (1,8,9),true,(160367/1000000)⟩, ⟨areaIndex (4,5,9),false,(661969/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(697003/1000000)⟩, ⟨areaIndex (2,4,5),false,(637929/1000000)⟩, ⟨areaIndex (2,4,9),false,(650997/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(302997/1000000)⟩, ⟨areaIndex (2,4,5),true,(349003/1000000)⟩, ⟨areaIndex (2,3,4),true,(8613/25000)⟩,
   ⟨areaIndex (0,5,9),true,(424931/1000000)⟩, ⟨areaIndex (0,4,9),true,(200231/500000)⟩, ⟨areaIndex (0,3,4),true,(3617/10000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[26],⟨areaIndex (3,4,5),false,(545533/1000000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,4),false,(650997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[151, 166, 197, 199, 213, 22, 193],⟨areaIndex (1,2,8),true,(2329/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[152, 167, 198, 200, 35, 189, 31],⟨areaIndex (1,7,8),true,(3789/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[153, 168, 199, 201, 209, 12, 30],⟨areaIndex (2,3,8),true,(3383/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[154, 169, 200, 202, 42, 182, 29],⟨areaIndex (2,7,8),true,(140499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[112, 174, 181, 1, 211, 113],⟨areaIndex (0,2,8),true,(33599/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[113, 175, 182, 2, 5, 6],⟨areaIndex (3,4,8),false,(527439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[114, 176, 183, 3, 13, 178, 10],⟨areaIndex (4,8,9),false,(563173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[13, 173, 184, 23, 188, 179, 28],⟨areaIndex (3,8,9),true,(97913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[15, 172, 44, 187, 3, 207, 26],⟨areaIndex (0,7,8),true,(119761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[16, 173, 45, 188, 9, 190],⟨areaIndex (2,3,7),false,(7058/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(7058/15625)⟩, ⟨areaIndex (0,7,8),true,(119761/1000000)⟩, ⟨areaIndex (3,8,9),true,(97913/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(563173/1000000)⟩, ⟨areaIndex (3,4,8),false,(527439/1000000)⟩, ⟨areaIndex (0,2,8),true,(33599/250000)⟩,
   ⟨areaIndex (2,7,8),true,(140499/1000000)⟩, ⟨areaIndex (2,3,8),true,(3383/12500)⟩, ⟨areaIndex (1,7,8),true,(3789/31250)⟩,
   ⟨areaIndex (1,2,8),true,(2329/25000)⟩, ⟨areaIndex (2,3,4),false,(650997/1000000)⟩, ⟨areaIndex (3,4,5),false,(545533/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[17, 174, 46, 189, 19, 18],⟨areaIndex (4,5,7),true,(93143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[16, 172, 13, 188, 120, 22],⟨areaIndex (0,5,8),true,(23481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[17, 173, 14, 189, 17],⟨areaIndex (2,8,9),false,(511003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[18, 174, 15, 190, 27, 184, 181],⟨areaIndex (3,7,8),true,(50871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[15, 3, 185, 188, 221, 220, 123],⟨areaIndex (0,2,7),true,(257111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[16, 4, 186, 189, 217, 27, 26],⟨areaIndex (0,7,9),true,(101/500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[17, 5, 187, 190, 205, 47, 45],⟨areaIndex (1,7,9),true,(90259/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[18, 6, 188, 191, 198, 44, 42],⟨areaIndex (2,7,9),true,(180641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[19, 7, 189, 192, 10, 41, 179],⟨areaIndex (7,8,9),true,(13189/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[13, 184, 5, 193, 231, 230, 120],⟨areaIndex (0,1,7),true,(2883/25000)⟩⟩,
   .regular ⟨.polynomial 51,[39, 8, 190],⟨areaIndex (0,3,5),true,(421661/1000000)⟩⟩, .regular ⟨.polynomial 25,[38, 5, 185],⟨areaIndex (0,4,9),true,(25771/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(25771/62500)⟩, ⟨areaIndex (0,3,5),true,(421661/1000000)⟩, ⟨areaIndex (0,1,7),true,(2883/25000)⟩,
   ⟨areaIndex (7,8,9),true,(13189/100000)⟩, ⟨areaIndex (2,7,9),true,(180641/1000000)⟩, ⟨areaIndex (1,7,9),true,(90259/500000)⟩,
   ⟨areaIndex (0,7,9),true,(101/500)⟩, ⟨areaIndex (0,2,7),true,(257111/1000000)⟩, ⟨areaIndex (3,7,8),true,(50871/500000)⟩,
   ⟨areaIndex (2,8,9),false,(511003/1000000)⟩, ⟨areaIndex (0,5,8),true,(23481/250000)⟩, ⟨areaIndex (4,5,7),true,(93143/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 46,[10, 13, 184],⟨areaIndex (0,5,7),true,(61337/200000)⟩⟩, .regular ⟨.polynomial 52,[11, 41, 184],⟨areaIndex (0,5,9),true,(85171/200000)⟩⟩,
   .regular ⟨.polynomial 26,[212, 7, 188],⟨areaIndex (1,4,9),true,(183259/500000)⟩⟩, .regular ⟨.polynomial 27,[210, 23, 187],⟨areaIndex (1,5,7),true,(19203/62500)⟩⟩,
   .regular ⟨.polynomial 28,[211, 29, 187],⟨areaIndex (1,5,9),true,(346367/1000000)⟩⟩, .regular ⟨.polynomial 29,[24, 204, 197],⟨areaIndex (2,3,5),true,(1427/3125)⟩⟩,
   .regular ⟨.polynomial 30,[207, 10, 192],⟨areaIndex (2,4,9),true,(366641/1000000)⟩⟩, .regular ⟨.polynomial 31,[206, 25, 191],⟨areaIndex (2,5,7),true,(326499/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[207, 32, 191],⟨areaIndex (2,5,9),true,(346553/1000000)⟩⟩, .regular ⟨.polynomial 33,[205, 17, 196],⟨areaIndex (3,4,8),true,(143871/500000)⟩⟩,
   .regular ⟨.polynomial 53,[21, 196, 52],⟨areaIndex (4,5,9),true,(15157/50000)⟩⟩, .regular ⟨.polynomial 34,[198, 197, 14],⟨areaIndex (4,8,9),true,(31789/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(31789/100000)⟩, ⟨areaIndex (4,5,9),true,(15157/50000)⟩, ⟨areaIndex (3,4,8),true,(143871/500000)⟩,
   ⟨areaIndex (2,5,9),true,(346553/1000000)⟩, ⟨areaIndex (2,5,7),true,(326499/1000000)⟩, ⟨areaIndex (2,4,9),true,(366641/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(1427/3125)⟩, ⟨areaIndex (1,5,9),true,(346367/1000000)⟩, ⟨areaIndex (1,5,7),true,(19203/62500)⟩,
   ⟨areaIndex (1,4,9),true,(183259/500000)⟩, ⟨areaIndex (0,5,9),true,(85171/200000)⟩, ⟨areaIndex (0,5,7),true,(61337/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[33, 5, 225, 50, 21],⟨areaIndex (1,2,4),true,(96507/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 203, 216, 206, 25],⟨areaIndex (3,5,9),true,(113161/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[242, 4, 235, 46, 190],⟨areaIndex (2,4,8),true,(165169/1000000)⟩⟩, .regular ⟨.polynomial 54,[46, 201, 216, 4, 44],⟨areaIndex (4,5,7),true,(93163/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[147, 199, 14, 215, 43],⟨areaIndex (0,5,8),true,(94047/1000000)⟩⟩, .regular ⟨.polynomial 5,[210, 10, 207, 48, 3, 218, 39],⟨areaIndex (5,7,9),true,(118401/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[53, 217, 8, 149, 239, 12, 46],⟨areaIndex (0,3,8),true,(49029/200000)⟩⟩, .regular ⟨.polynomial 37,[240, 10, 7, 150, 19, 218, 47],⟨areaIndex (0,8,9),true,(3901/15625)⟩⟩,
   .regular ⟨.polynomial 38,[10, 27, 241, 56, 1, 221, 196],⟨areaIndex (2,7,8),true,(35459/250000)⟩⟩, .regular ⟨.polynomial 40,[250, 5, 22, 222, 152, 217, 151],⟨areaIndex (0,4,7),true,(120097/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 208, 215, 22, 21, 216, 48],⟨areaIndex (0,3,7),true,(80127/500000)⟩⟩, .regular ⟨.polynomial 42,[17, 209, 216, 16, 15, 217, 49],⟨areaIndex (2,3,7),true,(40383/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(40383/250000)⟩, ⟨areaIndex (0,3,7),true,(80127/500000)⟩, ⟨areaIndex (0,4,7),true,(120097/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(35459/250000)⟩, ⟨areaIndex (0,8,9),true,(3901/15625)⟩, ⟨areaIndex (0,3,8),true,(49029/200000)⟩,
   ⟨areaIndex (5,7,9),true,(118401/1000000)⟩, ⟨areaIndex (0,5,8),true,(94047/1000000)⟩, ⟨areaIndex (4,5,7),true,(93163/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(165169/1000000)⟩, ⟨areaIndex (3,5,9),true,(113161/1000000)⟩, ⟨areaIndex (1,2,4),true,(96507/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[1, 2, 220],⟨areaIndex (0,3,4),true,(373351/1000000)⟩⟩, .regular ⟨.polynomial 56,[246, 8, 213],⟨areaIndex (0,4,5),true,(280047/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 32, 212],⟨areaIndex (0,4,9),true,(415097/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 7, 210],⟨areaIndex (0,5,9),true,(436711/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 229, 224],⟨areaIndex (2,3,4),true,(86883/250000)⟩⟩, .regular ⟨.polynomial 15,[14, 228, 217],⟨areaIndex (2,4,5),true,(351169/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[229, 9, 214],⟨areaIndex (2,5,7),true,(81959/250000)⟩⟩, .regular ⟨.polynomial 57,[227, 224, 15],⟨areaIndex (3,4,5),true,(279163/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 218, 14],⟨areaIndex (4,5,9),true,(76141/250000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,9),false,(648831/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[27],⟨areaIndex (2,4,5),false,(633359/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(173859/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(173859/250000)⟩, ⟨areaIndex (2,4,5),false,(633359/1000000)⟩, ⟨areaIndex (2,4,9),false,(648831/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(76141/250000)⟩, ⟨areaIndex (3,4,5),true,(279163/1000000)⟩, ⟨areaIndex (2,5,7),true,(81959/250000)⟩,
   ⟨areaIndex (2,4,5),true,(351169/1000000)⟩, ⟨areaIndex (2,3,4),true,(86883/250000)⟩, ⟨areaIndex (0,5,9),true,(436711/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(415097/1000000)⟩, ⟨areaIndex (0,4,5),true,(280047/1000000)⟩, ⟨areaIndex (0,3,4),true,(373351/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 21,[27],⟨areaIndex (4,5,9),false,(653447/1000000)⟩⟩, .support 49 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [34, 52] ⟨areaIndex (1,8,9),true,(32949/200000)⟩,
   .support 50 ⟨areaIndex (2,4,9), areaIndex (4,8,9), areaIndex (2,8,9), (1023/1000)⟩ [31, 53] ⟨areaIndex (2,8,9),true,(164801/1000000)⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (0,2,5),true,(280047/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8],⟨areaIndex (2,3,5),false,(720837/1000000)⟩⟩, .regular ⟨.polynomial 23,[35],⟨areaIndex (3,4,5),false,(1698/3125)⟩⟩,
   .regular ⟨.polynomial 24,[12],⟨areaIndex (2,3,4),false,(648831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[216, 231, 26, 264, 278, 30, 258],⟨areaIndex (1,2,8),true,(3737/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[217, 232, 27, 265, 46, 254, 40],⟨areaIndex (1,7,8),true,(60677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[218, 233, 28, 266, 274, 16, 39],⟨areaIndex (2,3,8),true,(13571/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 238, 245, 0, 281, 280, 278],⟨areaIndex (0,1,8),true,(100503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[6, 239, 246, 1, 276, 7],⟨areaIndex (0,2,8),true,(67561/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(67561/500000)⟩, ⟨areaIndex (0,1,8),true,(100503/1000000)⟩, ⟨areaIndex (2,3,8),true,(13571/50000)⟩,
   ⟨areaIndex (1,7,8),true,(60677/500000)⟩, ⟨areaIndex (1,2,8),true,(3737/40000)⟩, ⟨areaIndex (2,3,4),false,(648831/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(1698/3125)⟩, ⟨areaIndex (2,3,5),false,(720837/1000000)⟩, ⟨areaIndex (0,2,5),true,(280047/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(164801/1000000)⟩, ⟨areaIndex (1,8,9),true,(32949/200000)⟩, ⟨areaIndex (4,5,9),false,(653447/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[7, 240, 247, 2, 5, 6],⟨areaIndex (3,4,8),false,(16419/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[8, 241, 248, 3, 15, 243, 12],⟨areaIndex (4,8,9),false,(139137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[15, 238, 249, 35, 253, 244, 36],⟨areaIndex (3,8,9),true,(98257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[17, 237, 55, 252, 3, 272, 31],⟨areaIndex (0,7,8),true,(30373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[18, 238, 56, 253, 9, 255],⟨areaIndex (2,3,7),false,(449501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[19, 239, 57, 254, 23, 20],⟨areaIndex (4,5,7),true,(93989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[18, 237, 15, 253, 14, 26],⟨areaIndex (0,5,8),true,(95851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[19, 238, 16, 254, 19],⟨areaIndex (2,8,9),false,(127359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[20, 239, 17, 255, 32, 249, 246],⟨areaIndex (3,7,8),true,(25541/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[15, 3, 250, 253, 286, 285, 17],⟨areaIndex (0,2,7),true,(257399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[16, 4, 251, 254, 282, 31, 30],⟨areaIndex (0,7,9),true,(206957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[17, 5, 252, 255, 270, 56, 54],⟨areaIndex (1,7,9),true,(9159/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(9159/50000)⟩, ⟨areaIndex (0,7,9),true,(206957/1000000)⟩, ⟨areaIndex (0,2,7),true,(257399/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(25541/250000)⟩, ⟨areaIndex (2,8,9),false,(127359/250000)⟩, ⟨areaIndex (0,5,8),true,(95851/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(93989/1000000)⟩, ⟨areaIndex (2,3,7),false,(449501/1000000)⟩, ⟨areaIndex (0,7,8),true,(30373/250000)⟩,
   ⟨areaIndex (3,8,9),true,(98257/1000000)⟩, ⟨areaIndex (4,8,9),false,(139137/250000)⟩, ⟨areaIndex (3,4,8),false,(16419/31250)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[18, 6, 253, 256, 263, 53, 51],⟨areaIndex (2,7,9),true,(183233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[19, 7, 254, 257, 10, 49, 244],⟨areaIndex (7,8,9),true,(331/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[13, 249, 5, 258, 296, 295, 15],⟨areaIndex (0,1,7),true,(115403/1000000)⟩⟩, .regular ⟨.polynomial 51,[44, 8, 255],⟨areaIndex (0,3,5),true,(108499/250000)⟩⟩,
   .regular ⟨.polynomial 25,[42, 5, 250],⟨areaIndex (0,4,9),true,(210027/500000)⟩⟩, .regular ⟨.polynomial 46,[10, 13, 249],⟨areaIndex (0,5,7),true,(310343/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 46, 249],⟨areaIndex (0,5,9),true,(87703/200000)⟩⟩, .regular ⟨.polynomial 26,[277, 7, 253],⟨areaIndex (1,4,9),true,(18459/50000)⟩⟩,
   .regular ⟨.polynomial 27,[275, 23, 252],⟨areaIndex (1,5,7),true,(153677/500000)⟩⟩, .regular ⟨.polynomial 28,[276, 31, 252],⟨areaIndex (1,5,9),true,(70149/200000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 269, 262],⟨areaIndex (2,3,5),true,(22871/50000)⟩⟩, .regular ⟨.polynomial 30,[272, 10, 257],⟨areaIndex (2,4,9),true,(369233/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(369233/1000000)⟩, ⟨areaIndex (2,3,5),true,(22871/50000)⟩, ⟨areaIndex (1,5,9),true,(70149/200000)⟩,
   ⟨areaIndex (1,5,7),true,(153677/500000)⟩, ⟨areaIndex (1,4,9),true,(18459/50000)⟩, ⟨areaIndex (0,5,9),true,(87703/200000)⟩,
   ⟨areaIndex (0,5,7),true,(310343/1000000)⟩, ⟨areaIndex (0,4,9),true,(210027/500000)⟩, ⟨areaIndex (0,3,5),true,(108499/250000)⟩,
   ⟨areaIndex (0,1,7),true,(115403/1000000)⟩, ⟨areaIndex (7,8,9),true,(331/2500)⟩, ⟨areaIndex (2,7,9),true,(183233/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 32,[271, 33, 255],⟨areaIndex (2,5,9),true,(350801/1000000)⟩⟩, .regular ⟨.polynomial 33,[269, 16, 260],⟨areaIndex (3,4,8),true,(72041/250000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 260, 56],⟨areaIndex (4,5,9),true,(30539/100000)⟩⟩, .regular ⟨.polynomial 34,[262, 261, 13],⟨areaIndex (4,8,9),true,(199/625)⟩⟩,
   .regular ⟨.polynomial 47,[32, 4, 289, 61, 20],⟨areaIndex (1,2,4),true,(19573/200000)⟩⟩, .regular ⟨.polynomial 2,[6, 267, 280, 270, 24],⟨areaIndex (3,5,9),true,(113879/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[306, 4, 299, 49, 254],⟨areaIndex (2,4,8),true,(41427/250000)⟩⟩, .regular ⟨.polynomial 54,[49, 265, 280, 4, 45],⟨areaIndex (4,5,7),true,(94107/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 263, 13, 279, 44],⟨areaIndex (0,5,8),true,(24023/250000)⟩⟩, .regular ⟨.polynomial 5,[274, 9, 271, 51, 3, 282, 38],⟨areaIndex (5,7,9),true,(119581/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[57, 281, 8, 42, 303, 11, 47],⟨areaIndex (0,3,8),true,(124701/500000)⟩⟩, .regular ⟨.polynomial 37,[304, 10, 7, 43, 18, 282, 48],⟨areaIndex (0,8,9),true,(253973/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(253973/1000000)⟩, ⟨areaIndex (0,3,8),true,(124701/500000)⟩, ⟨areaIndex (5,7,9),true,(119581/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(24023/250000)⟩, ⟨areaIndex (4,5,7),true,(94107/1000000)⟩, ⟨areaIndex (2,4,8),true,(41427/250000)⟩,
   ⟨areaIndex (3,5,9),true,(113879/1000000)⟩, ⟨areaIndex (1,2,4),true,(19573/200000)⟩, ⟨areaIndex (4,8,9),true,(199/625)⟩,
   ⟨areaIndex (4,5,9),true,(30539/100000)⟩, ⟨areaIndex (3,4,8),true,(72041/250000)⟩, ⟨areaIndex (2,5,9),true,(350801/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[10, 26, 305, 60, 1, 285, 260],⟨areaIndex (2,7,8),true,(7147/50000)⟩⟩, .regular ⟨.polynomial 40,[314, 5, 21, 286, 45, 281, 44],⟨areaIndex (0,4,7),true,(15269/125000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 272, 279, 21, 20, 280, 49],⟨areaIndex (0,3,7),true,(82859/500000)⟩⟩, .regular ⟨.polynomial 42,[16, 273, 280, 15, 56, 281, 50],⟨areaIndex (2,3,7),true,(164309/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 2, 284],⟨areaIndex (0,3,4),true,(38087/100000)⟩⟩, .regular ⟨.polynomial 56,[310, 8, 277],⟨areaIndex (0,4,5),true,(70523/250000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 31, 276],⟨areaIndex (0,4,9),true,(422109/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 7, 274],⟨areaIndex (0,5,9),true,(88613/200000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 293, 288],⟨areaIndex (2,3,4),true,(350309/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 292, 281],⟨areaIndex (2,4,5),true,(87927/250000)⟩⟩,
   .regular ⟨.polynomial 17,[293, 9, 278],⟨areaIndex (2,5,7),true,(16447/50000)⟩⟩, .regular ⟨.polynomial 57,[291, 288, 15],⟨areaIndex (3,4,5),true,(280107/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(280107/1000000)⟩, ⟨areaIndex (2,5,7),true,(16447/50000)⟩, ⟨areaIndex (2,4,5),true,(87927/250000)⟩,
   ⟨areaIndex (2,3,4),true,(350309/1000000)⟩, ⟨areaIndex (0,5,9),true,(88613/200000)⟩, ⟨areaIndex (0,4,9),true,(422109/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(70523/250000)⟩, ⟨areaIndex (0,3,4),true,(38087/100000)⟩, ⟨areaIndex (2,3,7),true,(164309/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(82859/500000)⟩, ⟨areaIndex (0,4,7),true,(15269/125000)⟩, ⟨areaIndex (2,7,8),true,(7147/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 19,[16, 282, 14],⟨areaIndex (4,5,9),true,(4792/15625)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,9),false,(162073/250000)⟩⟩,
   .regular ⟨.polynomial 20,[26],⟨areaIndex (2,4,5),false,(630767/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(10833/15625)⟩⟩,
   .regular ⟨.polynomial 21,[27],⟨areaIndex (4,5,9),false,(649199/1000000)⟩⟩, .support 49 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [33, 51] ⟨areaIndex (1,8,9),true,(168333/1000000)⟩,
   .support 50 ⟨areaIndex (2,4,9), areaIndex (4,8,9), areaIndex (2,8,9), (1023/1000)⟩ [30, 52] ⟨areaIndex (2,8,9),true,(168357/1000000)⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (0,2,5),true,(70523/250000)⟩⟩,
   .regular ⟨.polynomial 23,[8],⟨areaIndex (2,3,5),false,(719893/1000000)⟩⟩, .regular ⟨.polynomial 23,[34],⟨areaIndex (3,4,5),false,(27129/50000)⟩⟩,
   .regular ⟨.polynomial 24,[12],⟨areaIndex (2,3,4),false,(162073/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[280, 295, 26, 328, 342, 30, 322],⟨areaIndex (1,2,8),true,(46801/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(46801/500000)⟩, ⟨areaIndex (2,3,4),false,(162073/250000)⟩, ⟨areaIndex (3,4,5),false,(27129/50000)⟩,
   ⟨areaIndex (2,3,5),false,(719893/1000000)⟩, ⟨areaIndex (0,2,5),true,(70523/250000)⟩, ⟨areaIndex (2,8,9),true,(168357/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(168333/1000000)⟩, ⟨areaIndex (4,5,9),false,(649199/1000000)⟩, ⟨areaIndex (2,5,9),false,(10833/15625)⟩,
   ⟨areaIndex (2,4,5),false,(630767/1000000)⟩, ⟨areaIndex (2,4,9),false,(162073/250000)⟩, ⟨areaIndex (4,5,9),true,(4792/15625)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[281, 296, 27, 329, 45, 318, 39],⟨areaIndex (1,7,8),true,(121377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[282, 297, 28, 330, 338, 16, 38],⟨areaIndex (2,3,8),true,(272167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 302, 309, 0, 345, 344, 342],⟨areaIndex (0,1,8),true,(100513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[6, 303, 310, 1, 340, 7],⟨areaIndex (0,2,8),true,(136363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[7, 304, 311, 2, 5, 6],⟨areaIndex (3,4,8),false,(16393/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[8, 305, 312, 3, 15, 307, 12],⟨areaIndex (4,8,9),false,(553201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[15, 302, 313, 35, 317, 308, 36],⟨areaIndex (3,8,9),true,(19697/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[17, 301, 54, 316, 3, 336, 31],⟨areaIndex (0,7,8),true,(15289/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[18, 302, 55, 317, 9, 319],⟨areaIndex (2,3,7),false,(448951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[19, 303, 56, 318, 23, 20],⟨areaIndex (4,5,7),true,(94449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[18, 301, 15, 317, 14, 26],⟨areaIndex (0,5,8),true,(97271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[19, 302, 16, 318, 19],⟨areaIndex (2,8,9),false,(31707/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(31707/62500)⟩, ⟨areaIndex (0,5,8),true,(97271/1000000)⟩, ⟨areaIndex (4,5,7),true,(94449/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(448951/1000000)⟩, ⟨areaIndex (0,7,8),true,(15289/125000)⟩, ⟨areaIndex (3,8,9),true,(19697/200000)⟩,
   ⟨areaIndex (4,8,9),false,(553201/1000000)⟩, ⟨areaIndex (3,4,8),false,(16393/31250)⟩, ⟨areaIndex (0,2,8),true,(136363/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(100513/1000000)⟩, ⟨areaIndex (2,3,8),true,(272167/1000000)⟩, ⟨areaIndex (1,7,8),true,(121377/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[20, 303, 17, 319, 32, 313, 310],⟨areaIndex (3,7,8),true,(20513/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[15, 3, 314, 317, 350, 349, 17],⟨areaIndex (0,2,7),true,(257789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[16, 4, 315, 318, 346, 31, 30],⟨areaIndex (0,7,9),true,(52353/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[17, 5, 316, 319, 334, 55, 53],⟨areaIndex (1,7,9),true,(46129/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[18, 6, 317, 320, 327, 52, 51],⟨areaIndex (2,7,9),true,(36907/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[19, 7, 318, 321, 10, 49, 308],⟨areaIndex (7,8,9),true,(132589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[13, 313, 5, 322, 360, 359, 15],⟨areaIndex (0,1,7),true,(115457/1000000)⟩⟩, .regular ⟨.polynomial 51,[44, 8, 319],⟨areaIndex (0,3,5),true,(439673/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[42, 5, 314],⟨areaIndex (0,4,9),true,(106141/250000)⟩⟩, .regular ⟨.polynomial 46,[10, 13, 313],⟨areaIndex (0,5,7),true,(312583/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 46, 313],⟨areaIndex (0,5,9),true,(111061/250000)⟩⟩, .regular ⟨.polynomial 26,[341, 7, 317],⟨areaIndex (1,4,9),true,(92629/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(92629/250000)⟩, ⟨areaIndex (0,5,9),true,(111061/250000)⟩, ⟨areaIndex (0,5,7),true,(312583/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(106141/250000)⟩, ⟨areaIndex (0,3,5),true,(439673/1000000)⟩, ⟨areaIndex (0,1,7),true,(115457/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(132589/1000000)⟩, ⟨areaIndex (2,7,9),true,(36907/200000)⟩, ⟨areaIndex (1,7,9),true,(46129/250000)⟩,
   ⟨areaIndex (0,7,9),true,(52353/250000)⟩, ⟨areaIndex (0,2,7),true,(257789/1000000)⟩, ⟨areaIndex (3,7,8),true,(20513/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 27,[339, 23, 316],⟨areaIndex (1,5,7),true,(307377/1000000)⟩⟩, .regular ⟨.polynomial 28,[340, 31, 316],⟨areaIndex (1,5,9),true,(354333/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 333, 326],⟨areaIndex (2,3,5),true,(458167/1000000)⟩⟩, .regular ⟨.polynomial 30,[336, 10, 321],⟨areaIndex (2,4,9),true,(74107/200000)⟩⟩,
   .regular ⟨.polynomial 32,[335, 33, 319],⟨areaIndex (2,5,9),true,(354357/1000000)⟩⟩, .regular ⟨.polynomial 33,[333, 16, 324],⟨areaIndex (3,4,8),true,(57713/200000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 324, 56],⟨areaIndex (4,5,9),true,(30703/100000)⟩⟩, .regular ⟨.polynomial 34,[326, 325, 13],⟨areaIndex (4,8,9),true,(318589/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[32, 4, 353, 61, 20],⟨areaIndex (1,2,4),true,(98743/1000000)⟩⟩, .regular ⟨.polynomial 58,[370, 63, 13, 344, 36],⟨areaIndex (0,3,9),true,(18637/200000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 332, 345, 335, 25],⟨areaIndex (3,5,9),true,(114173/1000000)⟩⟩, .regular ⟨.polynomial 3,[371, 5, 364, 50, 319],⟨areaIndex (2,4,8),true,(166209/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(166209/1000000)⟩, ⟨areaIndex (3,5,9),true,(114173/1000000)⟩, ⟨areaIndex (0,3,9),true,(18637/200000)⟩,
   ⟨areaIndex (1,2,4),true,(98743/1000000)⟩, ⟨areaIndex (4,8,9),true,(318589/1000000)⟩, ⟨areaIndex (4,5,9),true,(30703/100000)⟩,
   ⟨areaIndex (3,4,8),true,(57713/200000)⟩, ⟨areaIndex (2,5,9),true,(354357/1000000)⟩, ⟨areaIndex (2,4,9),true,(74107/200000)⟩,
   ⟨areaIndex (2,3,5),true,(458167/1000000)⟩, ⟨areaIndex (1,5,9),true,(354333/1000000)⟩, ⟨areaIndex (1,5,7),true,(307377/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 54,[50, 330, 345, 5, 46],⟨areaIndex (4,5,7),true,(47249/500000)⟩⟩, .regular ⟨.polynomial 55,[41, 328, 14, 344, 45],⟨areaIndex (0,5,8),true,(97429/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[339, 10, 336, 52, 3, 347, 39],⟨areaIndex (5,7,9),true,(119987/1000000)⟩⟩, .regular ⟨.polynomial 36,[58, 346, 9, 43, 368, 12, 48],⟨areaIndex (0,3,8),true,(252759/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[369, 11, 8, 44, 19, 347, 49],⟨areaIndex (0,8,9),true,(257323/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 27, 370, 61, 1, 350, 325],⟨areaIndex (2,7,8),true,(143939/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[379, 5, 22, 351, 46, 346, 45],⟨areaIndex (0,4,7),true,(61717/500000)⟩⟩, .regular ⟨.polynomial 48,[23, 337, 344, 22, 21, 345, 50],⟨areaIndex (0,3,7),true,(168583/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 338, 345, 16, 57, 346, 51],⟨areaIndex (2,3,7),true,(41459/250000)⟩⟩, .regular ⟨.polynomial 11,[1, 2, 349],⟨areaIndex (0,3,4),true,(385017/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[375, 8, 342],⟨areaIndex (0,4,5),true,(283429/1000000)⟩⟩, .regular ⟨.polynomial 12,[4, 32, 341],⟨areaIndex (0,4,9),true,(212923/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(212923/500000)⟩, ⟨areaIndex (0,4,5),true,(283429/1000000)⟩, ⟨areaIndex (0,3,4),true,(385017/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(41459/250000)⟩, ⟨areaIndex (0,3,7),true,(168583/1000000)⟩, ⟨areaIndex (0,4,7),true,(61717/500000)⟩,
   ⟨areaIndex (2,7,8),true,(143939/1000000)⟩, ⟨areaIndex (0,8,9),true,(257323/1000000)⟩, ⟨areaIndex (0,3,8),true,(252759/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(119987/1000000)⟩, ⟨areaIndex (0,5,8),true,(97429/1000000)⟩, ⟨areaIndex (4,5,7),true,(47249/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 45,[10, 7, 339],⟨areaIndex (0,5,9),true,(55969/125000)⟩⟩, .regular ⟨.polynomial 14,[4, 358, 353],⟨areaIndex (2,3,4),true,(87959/250000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 357, 346],⟨areaIndex (2,4,5),true,(352209/1000000)⟩⟩, .regular ⟨.polynomial 17,[358, 9, 343],⟨areaIndex (2,5,7),true,(329939/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[356, 353, 15],⟨areaIndex (3,4,5),true,(140249/500000)⟩⟩, .regular ⟨.polynomial 19,[16, 347, 14],⟨areaIndex (4,5,9),true,(61497/200000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,9),false,(647791/1000000)⟩⟩, .regular ⟨.polynomial 20,[27],⟨areaIndex (2,4,5),false,(125893/200000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(138503/200000)⟩⟩, .regular ⟨.polynomial 21,[28],⟨areaIndex (4,5,9),false,(645643/1000000)⟩⟩,
   .support 49 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [34, 52] ⟨areaIndex (1,8,9),true,(85077/500000)⟩, .support 50 ⟨areaIndex (2,4,9), areaIndex (4,8,9), areaIndex (2,8,9), (1023/1000)⟩ [31, 53] ⟨areaIndex (2,8,9),true,(170163/1000000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(170163/1000000)⟩, ⟨areaIndex (1,8,9),true,(85077/500000)⟩, ⟨areaIndex (4,5,9),false,(645643/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(138503/200000)⟩, ⟨areaIndex (2,4,5),false,(125893/200000)⟩, ⟨areaIndex (2,4,9),false,(647791/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(61497/200000)⟩, ⟨areaIndex (3,4,5),true,(140249/500000)⟩, ⟨areaIndex (2,5,7),true,(329939/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(352209/1000000)⟩, ⟨areaIndex (2,3,4),true,(87959/250000)⟩, ⟨areaIndex (0,5,9),true,(55969/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 22,[13],⟨areaIndex (0,2,5),true,(283429/1000000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (2,3,5),false,(359751/500000)⟩⟩,
   .regular ⟨.polynomial 23,[35],⟨areaIndex (3,4,5),false,(541833/1000000)⟩⟩, .regular ⟨.polynomial 24,[12],⟨areaIndex (2,3,4),false,(647791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[345, 360, 26, 393, 407, 31, 387],⟨areaIndex (1,2,8),true,(93721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[346, 361, 27, 394, 46, 383, 40],⟨areaIndex (1,7,8),true,(60693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[347, 362, 28, 395, 403, 16, 39],⟨areaIndex (2,3,8),true,(17041/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 367, 374, 0, 410, 409, 407],⟨areaIndex (0,1,8),true,(100517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[6, 368, 375, 1, 405, 7],⟨areaIndex (0,2,8),true,(8571/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[7, 369, 376, 2, 5, 6],⟨areaIndex (3,4,8),false,(130977/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[8, 370, 377, 3, 15, 372, 12],⟨areaIndex (4,8,9),false,(275613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[15, 367, 378, 35, 382, 373, 36],⟨areaIndex (3,8,9),true,(9859/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(9859/100000)⟩, ⟨areaIndex (4,8,9),false,(275613/500000)⟩, ⟨areaIndex (3,4,8),false,(130977/250000)⟩,
   ⟨areaIndex (0,2,8),true,(8571/62500)⟩, ⟨areaIndex (0,1,8),true,(100517/1000000)⟩, ⟨areaIndex (2,3,8),true,(17041/62500)⟩,
   ⟨areaIndex (1,7,8),true,(60693/500000)⟩, ⟨areaIndex (1,2,8),true,(93721/1000000)⟩, ⟨areaIndex (2,3,4),false,(647791/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(541833/1000000)⟩, ⟨areaIndex (2,3,5),false,(359751/500000)⟩, ⟨areaIndex (0,2,5),true,(283429/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[17, 366, 55, 381, 3, 401, 31],⟨areaIndex (0,7,8),true,(122927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[18, 367, 56, 382, 9, 384],⟨areaIndex (2,3,7),false,(11211/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[19, 368, 57, 383, 23, 20],⟨areaIndex (4,5,7),true,(23677/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[18, 366, 15, 382, 14, 26],⟨areaIndex (0,5,8),true,(6137/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[19, 367, 16, 383, 19],⟨areaIndex (2,8,9),false,(101303/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[20, 368, 17, 384, 32, 378, 375],⟨areaIndex (3,7,8),true,(102781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[15, 3, 379, 382, 415, 414, 17],⟨areaIndex (0,2,7),true,(32257/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[16, 4, 380, 383, 45, 31, 30],⟨areaIndex (0,7,9),true,(10557/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[17, 5, 381, 384, 399, 56, 54],⟨areaIndex (1,7,9),true,(185487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[18, 6, 382, 385, 392, 53, 52],⟨areaIndex (2,7,9),true,(37099/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[19, 7, 383, 386, 10, 50, 373],⟨areaIndex (7,8,9),true,(132697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[13, 378, 5, 387, 425, 424, 15],⟨areaIndex (0,1,7),true,(115491/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(115491/1000000)⟩, ⟨areaIndex (7,8,9),true,(132697/1000000)⟩, ⟨areaIndex (2,7,9),true,(37099/200000)⟩,
   ⟨areaIndex (1,7,9),true,(185487/1000000)⟩, ⟨areaIndex (0,7,9),true,(10557/50000)⟩, ⟨areaIndex (0,2,7),true,(32257/125000)⟩,
   ⟨areaIndex (3,7,8),true,(102781/1000000)⟩, ⟨areaIndex (2,8,9),false,(101303/200000)⟩, ⟨areaIndex (0,5,8),true,(6137/62500)⟩,
   ⟨areaIndex (4,5,7),true,(23677/250000)⟩, ⟨areaIndex (2,3,7),false,(11211/25000)⟩, ⟨areaIndex (0,7,8),true,(122927/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 51,[44, 8, 384],⟨areaIndex (0,3,5),true,(443951/1000000)⟩⟩, .regular ⟨.polynomial 25,[42, 5, 379],⟨areaIndex (0,4,9),true,(213787/500000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 13, 378],⟨areaIndex (0,5,7),true,(314119/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 46, 378],⟨areaIndex (0,5,9),true,(89703/200000)⟩⟩,
   .regular ⟨.polynomial 26,[406, 7, 382],⟨areaIndex (1,4,9),true,(371487/1000000)⟩⟩, .regular ⟨.polynomial 27,[404, 23, 381],⟨areaIndex (1,5,7),true,(153693/500000)⟩⟩,
   .regular ⟨.polynomial 28,[405, 31, 381],⟨areaIndex (1,5,9),true,(178077/500000)⟩⟩, .regular ⟨.polynomial 29,[24, 398, 391],⟨areaIndex (2,3,5),true,(14333/31250)⟩⟩,
   .regular ⟨.polynomial 30,[401, 10, 386],⟨areaIndex (2,4,9),true,(74299/200000)⟩⟩, .regular ⟨.polynomial 32,[400, 33, 384],⟨areaIndex (2,5,9),true,(356163/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[398, 16, 389],⟨areaIndex (3,4,8),true,(288781/1000000)⟩⟩, .regular ⟨.polynomial 53,[20, 389, 56],⟨areaIndex (4,5,9),true,(61539/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(61539/200000)⟩, ⟨areaIndex (3,4,8),true,(288781/1000000)⟩, ⟨areaIndex (2,5,9),true,(356163/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(74299/200000)⟩, ⟨areaIndex (2,3,5),true,(14333/31250)⟩, ⟨areaIndex (1,5,9),true,(178077/500000)⟩,
   ⟨areaIndex (1,5,7),true,(153693/500000)⟩, ⟨areaIndex (1,4,9),true,(371487/1000000)⟩, ⟨areaIndex (0,5,9),true,(89703/200000)⟩,
   ⟨areaIndex (0,5,7),true,(314119/1000000)⟩, ⟨areaIndex (0,4,9),true,(213787/500000)⟩, ⟨areaIndex (0,3,5),true,(443951/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 34,[391, 390, 13],⟨areaIndex (4,8,9),true,(318697/1000000)⟩⟩, .regular ⟨.polynomial 47,[32, 4, 418, 61, 20],⟨areaIndex (1,2,4),true,(19851/200000)⟩⟩,
   .regular ⟨.polynomial 58,[435, 63, 13, 409, 36],⟨areaIndex (0,3,9),true,(46941/500000)⟩⟩, .regular ⟨.polynomial 2,[7, 397, 410, 400, 25],⟨areaIndex (3,5,9),true,(22881/200000)⟩⟩,
   .regular ⟨.polynomial 3,[436, 5, 429, 50, 384],⟨areaIndex (2,4,8),true,(166483/1000000)⟩⟩, .regular ⟨.polynomial 54,[50, 395, 410, 5, 46],⟨areaIndex (4,5,7),true,(94739/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[41, 393, 14, 409, 45],⟨areaIndex (0,5,8),true,(19659/200000)⟩⟩, .regular ⟨.polynomial 5,[404, 10, 401, 52, 3, 412, 39],⟨areaIndex (5,7,9),true,(60161/500000)⟩⟩,
   .regular ⟨.polynomial 36,[58, 411, 9, 43, 433, 12, 48],⟨areaIndex (0,3,8),true,(254677/1000000)⟩⟩, .regular ⟨.polynomial 37,[434, 11, 8, 44, 19, 412, 49],⟨areaIndex (0,8,9),true,(64823/250000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 27, 435, 61, 1, 415, 390],⟨areaIndex (2,7,8),true,(36129/250000)⟩⟩, .regular ⟨.polynomial 40,[444, 5, 22, 416, 46, 411, 45],⟨areaIndex (0,4,7),true,(7769/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(7769/62500)⟩, ⟨areaIndex (2,7,8),true,(36129/250000)⟩, ⟨areaIndex (0,8,9),true,(64823/250000)⟩,
   ⟨areaIndex (0,3,8),true,(254677/1000000)⟩, ⟨areaIndex (5,7,9),true,(60161/500000)⟩, ⟨areaIndex (0,5,8),true,(19659/200000)⟩,
   ⟨areaIndex (4,5,7),true,(94739/1000000)⟩, ⟨areaIndex (2,4,8),true,(166483/1000000)⟩, ⟨areaIndex (3,5,9),true,(22881/200000)⟩,
   ⟨areaIndex (0,3,9),true,(46941/500000)⟩, ⟨areaIndex (1,2,4),true,(19851/200000)⟩, ⟨areaIndex (4,8,9),true,(318697/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 48,[23, 402, 409, 22, 21, 410, 50],⟨areaIndex (0,3,7),true,(170783/1000000)⟩⟩, .regular ⟨.polynomial 42,[17, 403, 410, 16, 57, 411, 51],⟨areaIndex (2,3,7),true,(83551/500000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 2, 414],⟨areaIndex (0,3,4),true,(388087/1000000)⟩⟩, .regular ⟨.polynomial 56,[440, 8, 407],⟨areaIndex (0,4,5),true,(56859/200000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 32, 406],⟨areaIndex (0,4,9),true,(107111/250000)⟩⟩, .regular ⟨.polynomial 45,[10, 7, 404],⟨areaIndex (0,5,9),true,(450587/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 423, 418],⟨areaIndex (2,3,4),true,(176551/500000)⟩⟩, .regular ⟨.polynomial 15,[14, 422, 411],⟨areaIndex (2,4,5),true,(352483/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[423, 9, 408],⟨areaIndex (2,5,7),true,(82629/250000)⟩⟩, .regular ⟨.polynomial 57,[421, 418, 15],⟨areaIndex (3,4,5),true,(280739/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 412, 14],⟨areaIndex (4,5,9),true,(308061/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,9),false,(647517/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(647517/1000000)⟩, ⟨areaIndex (4,5,9),true,(308061/1000000)⟩, ⟨areaIndex (3,4,5),true,(280739/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(82629/250000)⟩, ⟨areaIndex (2,4,5),true,(352483/1000000)⟩, ⟨areaIndex (2,3,4),true,(176551/500000)⟩,
   ⟨areaIndex (0,5,9),true,(450587/1000000)⟩, ⟨areaIndex (0,4,9),true,(107111/250000)⟩, ⟨areaIndex (0,4,5),true,(56859/200000)⟩,
   ⟨areaIndex (0,3,4),true,(388087/1000000)⟩, ⟨areaIndex (2,3,7),true,(83551/500000)⟩, ⟨areaIndex (0,3,7),true,(170783/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 20,[27],⟨areaIndex (2,4,5),false,(125701/200000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(691939/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[28],⟨areaIndex (4,5,9),false,(643837/1000000)⟩⟩, .support 49 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [34, 52] ⟨areaIndex (1,8,9),true,(171317/1000000)⟩,
   .support 50 ⟨areaIndex (2,4,9), areaIndex (4,8,9), areaIndex (2,8,9), (1023/1000)⟩ [31, 53] ⟨areaIndex (2,8,9),true,(171321/1000000)⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (0,2,5),true,(56859/200000)⟩⟩,
   .regular ⟨.polynomial 23,[8],⟨areaIndex (2,3,5),false,(719261/1000000)⟩⟩, .regular ⟨.polynomial 23,[35],⟨areaIndex (3,4,5),false,(16917/31250)⟩⟩,
   .regular ⟨.polynomial 24,[12],⟨areaIndex (2,3,4),false,(647517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[410, 425, 26, 458, 472, 31, 452],⟨areaIndex (1,2,8),true,(2931/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[411, 426, 27, 459, 46, 448, 40],⟨areaIndex (1,7,8),true,(121391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[412, 427, 28, 460, 468, 16, 39],⟨areaIndex (2,3,8),true,(273011/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(273011/1000000)⟩, ⟨areaIndex (1,7,8),true,(121391/1000000)⟩, ⟨areaIndex (1,2,8),true,(2931/31250)⟩,
   ⟨areaIndex (2,3,4),false,(647517/1000000)⟩, ⟨areaIndex (3,4,5),false,(16917/31250)⟩, ⟨areaIndex (2,3,5),false,(719261/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(56859/200000)⟩, ⟨areaIndex (2,8,9),true,(171321/1000000)⟩, ⟨areaIndex (1,8,9),true,(171317/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(643837/1000000)⟩, ⟨areaIndex (2,5,9),false,(691939/1000000)⟩, ⟨areaIndex (2,4,5),false,(125701/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 432, 439, 0, 475, 474, 472],⟨areaIndex (0,1,8),true,(100519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[6, 433, 440, 1, 470, 7],⟨areaIndex (0,2,8),true,(2753/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[7, 434, 441, 2, 5, 6],⟨areaIndex (3,4,8),false,(261747/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[8, 435, 442, 3, 15, 437, 12],⟨areaIndex (4,8,9),false,(137593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[15, 432, 443, 35, 447, 438, 36],⟨areaIndex (3,8,9),true,(98669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[17, 431, 55, 446, 3, 466, 31],⟨areaIndex (0,7,8),true,(3853/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[18, 432, 56, 447, 9, 449],⟨areaIndex (2,3,7),false,(2801/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[19, 433, 57, 448, 23, 20],⟨areaIndex (4,5,7),true,(94871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[18, 431, 15, 447, 14, 26],⟨areaIndex (0,5,8),true,(98771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[19, 432, 16, 448, 19],⟨areaIndex (2,8,9),false,(505939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[20, 433, 17, 449, 32, 443, 440],⟨areaIndex (3,7,8),true,(102959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[15, 3, 444, 447, 480, 479, 17],⟨areaIndex (0,2,7),true,(25823/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(25823/100000)⟩, ⟨areaIndex (3,7,8),true,(102959/1000000)⟩, ⟨areaIndex (2,8,9),false,(505939/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(98771/1000000)⟩, ⟨areaIndex (4,5,7),true,(94871/1000000)⟩, ⟨areaIndex (2,3,7),false,(2801/6250)⟩,
   ⟨areaIndex (0,7,8),true,(3853/31250)⟩, ⟨areaIndex (3,8,9),true,(98669/1000000)⟩, ⟨areaIndex (4,8,9),false,(137593/250000)⟩,
   ⟨areaIndex (3,4,8),false,(261747/500000)⟩, ⟨areaIndex (0,2,8),true,(2753/20000)⟩, ⟨areaIndex (0,1,8),true,(100519/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[16, 4, 445, 448, 45, 31, 30],⟨areaIndex (0,7,9),true,(212637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[17, 5, 446, 449, 464, 56, 54],⟨areaIndex (1,7,9),true,(186051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[18, 6, 447, 450, 457, 53, 52],⟨areaIndex (2,7,9),true,(186053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[19, 7, 448, 451, 10, 50, 438],⟨areaIndex (7,8,9),true,(132767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[13, 443, 5, 452, 490, 489, 15],⟨areaIndex (0,1,7),true,(57757/500000)⟩⟩, .regular ⟨.polynomial 51,[44, 8, 449],⟨areaIndex (0,3,5),true,(27903/62500)⟩⟩,
   .regular ⟨.polynomial 25,[42, 5, 444],⟨areaIndex (0,4,9),true,(429941/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 13, 443],⟨areaIndex (0,5,7),true,(315067/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 46, 443],⟨areaIndex (0,5,9),true,(451063/1000000)⟩⟩, .regular ⟨.polynomial 26,[471, 7, 447],⟨areaIndex (1,4,9),true,(372051/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[469, 23, 446],⟨areaIndex (1,5,7),true,(307391/1000000)⟩⟩, .regular ⟨.polynomial 28,[470, 31, 446],⟨areaIndex (1,5,9),true,(357317/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(357317/1000000)⟩, ⟨areaIndex (1,5,7),true,(307391/1000000)⟩, ⟨areaIndex (1,4,9),true,(372051/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(451063/1000000)⟩, ⟨areaIndex (0,5,7),true,(315067/1000000)⟩, ⟨areaIndex (0,4,9),true,(429941/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(27903/62500)⟩, ⟨areaIndex (0,1,7),true,(57757/500000)⟩, ⟨areaIndex (7,8,9),true,(132767/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(186053/1000000)⟩, ⟨areaIndex (1,7,9),true,(186051/1000000)⟩, ⟨areaIndex (0,7,9),true,(212637/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 29,[24, 463, 456],⟨areaIndex (2,3,5),true,(459011/1000000)⟩⟩, .regular ⟨.polynomial 30,[466, 10, 451],⟨areaIndex (2,4,9),true,(372053/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[465, 33, 449],⟨areaIndex (2,5,9),true,(357321/1000000)⟩⟩, .regular ⟨.polynomial 33,[463, 16, 454],⟨areaIndex (3,4,8),true,(288959/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 454, 56],⟨areaIndex (4,5,9),true,(308193/1000000)⟩⟩, .regular ⟨.polynomial 34,[456, 455, 13],⟨areaIndex (4,8,9),true,(318767/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[32, 4, 483, 61, 20],⟨areaIndex (1,2,4),true,(49787/500000)⟩⟩, .regular ⟨.polynomial 58,[500, 63, 13, 474, 36],⟨areaIndex (0,3,9),true,(94311/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 462, 475, 465, 25],⟨areaIndex (3,5,9),true,(2291/20000)⟩⟩, .regular ⟨.polynomial 3,[501, 5, 494, 50, 449],⟨areaIndex (2,4,8),true,(16671/100000)⟩⟩,
   .regular ⟨.polynomial 54,[50, 460, 475, 5, 46],⟨areaIndex (4,5,7),true,(94889/1000000)⟩⟩, .regular ⟨.polynomial 55,[41, 458, 14, 474, 45],⟨areaIndex (0,5,8),true,(19767/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(19767/200000)⟩, ⟨areaIndex (4,5,7),true,(94889/1000000)⟩, ⟨areaIndex (2,4,8),true,(16671/100000)⟩,
   ⟨areaIndex (3,5,9),true,(2291/20000)⟩, ⟨areaIndex (0,3,9),true,(94311/1000000)⟩, ⟨areaIndex (1,2,4),true,(49787/500000)⟩,
   ⟨areaIndex (4,8,9),true,(318767/1000000)⟩, ⟨areaIndex (4,5,9),true,(308193/1000000)⟩, ⟨areaIndex (3,4,8),true,(288959/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(357321/1000000)⟩, ⟨areaIndex (2,4,9),true,(372053/1000000)⟩, ⟨areaIndex (2,3,5),true,(459011/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 5,[469, 10, 466, 52, 3, 477, 39],⟨areaIndex (5,7,9),true,(60257/500000)⟩⟩, .regular ⟨.polynomial 36,[58, 476, 9, 43, 498, 12, 48],⟨areaIndex (0,3,8),true,(256051/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[499, 11, 8, 44, 19, 477, 49],⟨areaIndex (0,8,9),true,(6517/25000)⟩⟩, .regular ⟨.polynomial 38,[11, 27, 500, 61, 1, 480, 455],⟨areaIndex (2,7,8),true,(2899/20000)⟩⟩,
   .regular ⟨.polynomial 40,[509, 5, 22, 481, 46, 476, 45],⟨areaIndex (0,4,7),true,(124829/1000000)⟩⟩, .regular ⟨.polynomial 48,[23, 467, 474, 22, 21, 475, 50],⟨areaIndex (0,3,7),true,(172101/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 468, 475, 16, 57, 476, 51],⟨areaIndex (2,3,7),true,(83893/500000)⟩⟩, .regular ⟨.polynomial 11,[1, 2, 479],⟨areaIndex (0,3,4),true,(38993/100000)⟩⟩,
   .regular ⟨.polynomial 56,[505, 8, 472],⟨areaIndex (0,4,5),true,(56967/200000)⟩⟩, .regular ⟨.polynomial 12,[4, 32, 471],⟨areaIndex (0,4,9),true,(215233/500000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 7, 469],⟨areaIndex (0,5,9),true,(90503/200000)⟩⟩, .regular ⟨.polynomial 14,[4, 488, 483],⟨areaIndex (2,3,4),true,(176893/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(176893/500000)⟩, ⟨areaIndex (0,5,9),true,(90503/200000)⟩, ⟨areaIndex (0,4,9),true,(215233/500000)⟩,
   ⟨areaIndex (0,4,5),true,(56967/200000)⟩, ⟨areaIndex (0,3,4),true,(38993/100000)⟩, ⟨areaIndex (2,3,7),true,(83893/500000)⟩,
   ⟨areaIndex (0,3,7),true,(172101/1000000)⟩, ⟨areaIndex (0,4,7),true,(124829/1000000)⟩, ⟨areaIndex (2,7,8),true,(2899/20000)⟩,
   ⟨areaIndex (0,8,9),true,(6517/25000)⟩, ⟨areaIndex (0,3,8),true,(256051/1000000)⟩, ⟨areaIndex (5,7,9),true,(60257/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 15,[14, 487, 476],⟨areaIndex (2,4,5),true,(35271/100000)⟩⟩, .regular ⟨.polynomial 17,[488, 9, 473],⟨areaIndex (2,5,7),true,(6619/20000)⟩⟩,
   .regular ⟨.polynomial 57,[486, 483, 15],⟨areaIndex (3,4,5),true,(280889/1000000)⟩⟩, .regular ⟨.polynomial 19,[16, 477, 14],⟨areaIndex (4,5,9),true,(308403/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,9),false,(64729/100000)⟩⟩, .regular ⟨.polynomial 20,[27],⟨areaIndex (2,4,5),false,(627947/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(691597/1000000)⟩⟩, .regular ⟨.polynomial 21,[28],⟨areaIndex (4,5,9),false,(642679/1000000)⟩⟩,
   .support 49 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [34, 52] ⟨areaIndex (1,8,9),true,(10743/62500)⟩, .support 50 ⟨areaIndex (2,4,9), areaIndex (4,8,9), areaIndex (2,8,9), (1023/1000)⟩ [31, 53] ⟨areaIndex (2,8,9),true,(171889/1000000)⟩,
   .regular ⟨.polynomial 22,[13],⟨areaIndex (0,2,5),true,(56967/200000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (2,3,5),false,(719111/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(719111/1000000)⟩, ⟨areaIndex (0,2,5),true,(56967/200000)⟩, ⟨areaIndex (2,8,9),true,(171889/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(10743/62500)⟩, ⟨areaIndex (4,5,9),false,(642679/1000000)⟩, ⟨areaIndex (2,5,9),false,(691597/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(627947/1000000)⟩, ⟨areaIndex (2,4,9),false,(64729/100000)⟩, ⟨areaIndex (4,5,9),true,(308403/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(280889/1000000)⟩, ⟨areaIndex (2,5,7),true,(6619/20000)⟩, ⟨areaIndex (2,4,5),true,(35271/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 23,[35],⟨areaIndex (3,4,5),false,(540989/1000000)⟩⟩, .regular ⟨.polynomial 24,[12],⟨areaIndex (2,3,4),false,(64729/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[475, 490, 26, 523, 537, 31, 517],⟨areaIndex (1,2,8),true,(93837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[476, 491, 27, 524, 46, 513, 40],⟨areaIndex (1,7,8),true,(24279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[477, 492, 28, 525, 533, 16, 39],⟨areaIndex (2,3,8),true,(136613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 497, 504, 0, 540, 539, 537],⟨areaIndex (0,1,8),true,(100521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[6, 498, 505, 1, 535, 7],⟨areaIndex (0,2,8),true,(137969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[7, 499, 506, 2, 5, 6],⟨areaIndex (3,4,8),false,(52319/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[8, 500, 507, 3, 15, 502, 12],⟨areaIndex (4,8,9),false,(2749/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[15, 497, 508, 35, 512, 503, 36],⟨areaIndex (3,8,9),true,(98721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[17, 496, 55, 511, 3, 531, 31],⟨areaIndex (0,7,8),true,(3861/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[18, 497, 56, 512, 9, 514],⟨areaIndex (2,3,7),false,(447929/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(447929/1000000)⟩, ⟨areaIndex (0,7,8),true,(3861/31250)⟩, ⟨areaIndex (3,8,9),true,(98721/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(2749/5000)⟩, ⟨areaIndex (3,4,8),false,(52319/100000)⟩, ⟨areaIndex (0,2,8),true,(137969/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(100521/1000000)⟩, ⟨areaIndex (2,3,8),true,(136613/500000)⟩, ⟨areaIndex (1,7,8),true,(24279/200000)⟩,
   ⟨areaIndex (1,2,8),true,(93837/1000000)⟩, ⟨areaIndex (2,3,4),false,(64729/100000)⟩, ⟨areaIndex (3,4,5),false,(540989/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[19, 498, 57, 513, 23, 20],⟨areaIndex (4,5,7),true,(47493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[18, 496, 15, 512, 14, 26],⟨areaIndex (0,5,8),true,(6197/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[19, 497, 16, 513, 19],⟨areaIndex (2,8,9),false,(505597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[20, 498, 17, 514, 32, 508, 505],⟨areaIndex (3,7,8),true,(6441/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[15, 3, 509, 512, 545, 544, 17],⟨areaIndex (0,2,7),true,(129171/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[16, 4, 510, 513, 45, 31, 30],⟨areaIndex (0,7,9),true,(53419/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[17, 5, 511, 514, 529, 56, 54],⟨areaIndex (1,7,9),true,(23301/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[18, 6, 512, 515, 522, 53, 52],⟨areaIndex (2,7,9),true,(186409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[19, 7, 513, 516, 10, 50, 503],⟨areaIndex (7,8,9),true,(26563/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[13, 508, 5, 517, 555, 554, 15],⟨areaIndex (0,1,7),true,(11553/100000)⟩⟩,
   .regular ⟨.polynomial 51,[44, 8, 514],⟨areaIndex (0,3,5),true,(448203/1000000)⟩⟩, .regular ⟨.polynomial 25,[42, 5, 509],⟨areaIndex (0,4,9),true,(86301/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(86301/200000)⟩, ⟨areaIndex (0,3,5),true,(448203/1000000)⟩, ⟨areaIndex (0,1,7),true,(11553/100000)⟩,
   ⟨areaIndex (7,8,9),true,(26563/200000)⟩, ⟨areaIndex (2,7,9),true,(186409/1000000)⟩, ⟨areaIndex (1,7,9),true,(23301/125000)⟩,
   ⟨areaIndex (0,7,9),true,(53419/250000)⟩, ⟨areaIndex (0,2,7),true,(129171/500000)⟩, ⟨areaIndex (3,7,8),true,(6441/62500)⟩,
   ⟨areaIndex (2,8,9),false,(505597/1000000)⟩, ⟨areaIndex (0,5,8),true,(6197/62500)⟩, ⟨areaIndex (4,5,7),true,(47493/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 46,[10, 13, 508],⟨areaIndex (0,5,7),true,(39463/125000)⟩⟩, .regular ⟨.polynomial 52,[11, 46, 508],⟨areaIndex (0,5,9),true,(14151/31250)⟩⟩,
   .regular ⟨.polynomial 26,[536, 7, 512],⟨areaIndex (1,4,9),true,(46551/125000)⟩⟩, .regular ⟨.polynomial 27,[534, 23, 511],⟨areaIndex (1,5,7),true,(61479/200000)⟩⟩,
   .regular ⟨.polynomial 28,[535, 31, 511],⟨areaIndex (1,5,9),true,(5592/15625)⟩⟩, .regular ⟨.polynomial 29,[24, 528, 521],⟨areaIndex (2,3,5),true,(229613/500000)⟩⟩,
   .regular ⟨.polynomial 30,[531, 10, 516],⟨areaIndex (2,4,9),true,(372409/1000000)⟩⟩, .regular ⟨.polynomial 32,[530, 33, 514],⟨areaIndex (2,5,9),true,(357889/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[528, 16, 519],⟨areaIndex (3,4,8),true,(9033/31250)⟩⟩, .regular ⟨.polynomial 53,[20, 519, 56],⟨areaIndex (4,5,9),true,(617/2000)⟩⟩,
   .regular ⟨.polynomial 34,[521, 520, 13],⟨areaIndex (4,8,9),true,(63763/200000)⟩⟩, .regular ⟨.polynomial 47,[32, 4, 548, 61, 20],⟨areaIndex (1,2,4),true,(49891/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(49891/500000)⟩, ⟨areaIndex (4,8,9),true,(63763/200000)⟩, ⟨areaIndex (4,5,9),true,(617/2000)⟩,
   ⟨areaIndex (3,4,8),true,(9033/31250)⟩, ⟨areaIndex (2,5,9),true,(357889/1000000)⟩, ⟨areaIndex (2,4,9),true,(372409/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(229613/500000)⟩, ⟨areaIndex (1,5,9),true,(5592/15625)⟩, ⟨areaIndex (1,5,7),true,(61479/200000)⟩,
   ⟨areaIndex (1,4,9),true,(46551/125000)⟩, ⟨areaIndex (0,5,9),true,(14151/31250)⟩, ⟨areaIndex (0,5,7),true,(39463/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 58,[565, 63, 13, 539, 36],⟨areaIndex (0,3,9),true,(23651/250000)⟩⟩, .regular ⟨.polynomial 2,[7, 527, 540, 530, 25],⟨areaIndex (3,5,9),true,(57327/500000)⟩⟩,
   .regular ⟨.polynomial 3,[566, 5, 559, 50, 514],⟨areaIndex (2,4,8),true,(166833/1000000)⟩⟩, .regular ⟨.polynomial 54,[50, 525, 540, 5, 46],⟨areaIndex (4,5,7),true,(94999/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[41, 523, 14, 539, 45],⟨areaIndex (0,5,8),true,(19839/200000)⟩⟩, .regular ⟨.polynomial 5,[534, 10, 531, 52, 3, 542, 39],⟨areaIndex (5,7,9),true,(24131/200000)⟩⟩,
   .regular ⟨.polynomial 36,[58, 541, 9, 43, 563, 12, 48],⟨areaIndex (0,3,8),true,(64219/250000)⟩⟩, .regular ⟨.polynomial 37,[564, 11, 8, 44, 19, 542, 49],⟨areaIndex (0,8,9),true,(65381/250000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 27, 565, 61, 1, 545, 520],⟨areaIndex (2,7,8),true,(72601/500000)⟩⟩, .regular ⟨.polynomial 40,[574, 5, 22, 546, 46, 541, 45],⟨areaIndex (0,4,7),true,(125187/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 532, 539, 22, 21, 540, 50],⟨areaIndex (0,3,7),true,(21623/125000)⟩⟩, .regular ⟨.polynomial 42,[17, 533, 540, 16, 57, 541, 51],⟨areaIndex (2,3,7),true,(168233/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(168233/1000000)⟩, ⟨areaIndex (0,3,7),true,(21623/125000)⟩, ⟨areaIndex (0,4,7),true,(125187/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(72601/500000)⟩, ⟨areaIndex (0,8,9),true,(65381/250000)⟩, ⟨areaIndex (0,3,8),true,(64219/250000)⟩,
   ⟨areaIndex (5,7,9),true,(24131/200000)⟩, ⟨areaIndex (0,5,8),true,(19839/200000)⟩, ⟨areaIndex (4,5,7),true,(94999/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(166833/1000000)⟩, ⟨areaIndex (3,5,9),true,(57327/500000)⟩, ⟨areaIndex (0,3,9),true,(23651/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 11,[1, 2, 544],⟨areaIndex (0,3,4),true,(391171/1000000)⟩⟩, .regular ⟨.polynomial 56,[570, 8, 537],⟨areaIndex (0,4,5),true,(57039/200000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 32, 536],⟨areaIndex (0,4,9),true,(431863/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 7, 534],⟨areaIndex (0,5,9),true,(453719/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 553, 548],⟨areaIndex (2,3,4),true,(354233/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 552, 541],⟨areaIndex (2,4,5),true,(352833/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[553, 9, 538],⟨areaIndex (2,5,7),true,(165601/500000)⟩⟩, .regular ⟨.polynomial 57,[551, 548, 15],⟨areaIndex (3,4,5),true,(280999/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 542, 14],⟨areaIndex (4,5,9),true,(154327/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,9),false,(647167/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[27],⟨areaIndex (2,4,5),false,(627591/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(345673/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(345673/500000)⟩, ⟨areaIndex (2,4,5),false,(627591/1000000)⟩, ⟨areaIndex (2,4,9),false,(647167/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(154327/500000)⟩, ⟨areaIndex (3,4,5),true,(280999/1000000)⟩, ⟨areaIndex (2,5,7),true,(165601/500000)⟩,
   ⟨areaIndex (2,4,5),true,(352833/1000000)⟩, ⟨areaIndex (2,3,4),true,(354233/1000000)⟩, ⟨areaIndex (0,5,9),true,(453719/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(431863/1000000)⟩, ⟨areaIndex (0,4,5),true,(57039/200000)⟩, ⟨areaIndex (0,3,4),true,(391171/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 21,[28],⟨areaIndex (4,5,9),false,(642111/1000000)⟩⟩, .support 49 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [34, 52] ⟨areaIndex (1,8,9),true,(172261/1000000)⟩,
   .support 50 ⟨areaIndex (2,4,9), areaIndex (4,8,9), areaIndex (2,8,9), (1023/1000)⟩ [31, 53] ⟨areaIndex (2,8,9),true,(172261/1000000)⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (0,2,5),true,(57039/200000)⟩⟩,
   .regular ⟨.polynomial 23,[8],⟨areaIndex (2,3,5),false,(719001/1000000)⟩⟩, .regular ⟨.polynomial 23,[35],⟨areaIndex (3,4,5),false,(270387/500000)⟩⟩,
   .regular ⟨.polynomial 24,[12],⟨areaIndex (2,3,4),false,(647167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[540, 555, 26, 588, 602, 31, 582],⟨areaIndex (1,2,8),true,(93867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[541, 556, 27, 589, 46, 578, 40],⟨areaIndex (1,7,8),true,(121397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[542, 557, 28, 590, 598, 16, 39],⟨areaIndex (2,3,8),true,(273367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 562, 569, 0, 605, 604, 602],⟨areaIndex (0,1,8),true,(50261/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[6, 563, 570, 1, 600, 7],⟨areaIndex (0,2,8),true,(138183/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(138183/1000000)⟩, ⟨areaIndex (0,1,8),true,(50261/500000)⟩, ⟨areaIndex (2,3,8),true,(273367/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(121397/1000000)⟩, ⟨areaIndex (1,2,8),true,(93867/1000000)⟩, ⟨areaIndex (2,3,4),false,(647167/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(270387/500000)⟩, ⟨areaIndex (2,3,5),false,(719001/1000000)⟩, ⟨areaIndex (0,2,5),true,(57039/200000)⟩,
   ⟨areaIndex (2,8,9),true,(172261/1000000)⟩, ⟨areaIndex (1,8,9),true,(172261/1000000)⟩, ⟨areaIndex (4,5,9),false,(642111/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[7, 564, 571, 2, 14, 566, 11],⟨areaIndex (4,8,9),false,(549507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[14, 561, 572, 34, 6, 7],⟨areaIndex (3,4,8),false,(65373/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[15, 562, 573, 35, 577, 568, 36],⟨areaIndex (3,8,9),true,(24689/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[17, 561, 55, 576, 3, 596, 31],⟨areaIndex (0,7,8),true,(12371/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[18, 562, 56, 577, 9, 579],⟨areaIndex (2,3,7),false,(447803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[19, 563, 57, 578, 23, 20],⟨areaIndex (4,5,7),true,(95057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[18, 561, 15, 577, 14, 26],⟨areaIndex (0,5,8),true,(49699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[19, 562, 16, 578, 19],⟨areaIndex (2,8,9),false,(252673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[20, 563, 17, 579, 32, 573, 570],⟨areaIndex (3,7,8),true,(1289/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[15, 3, 574, 577, 610, 609, 17],⟨areaIndex (0,2,7),true,(51683/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[16, 4, 575, 578, 557, 555],⟨areaIndex (0,5,7),false,(710851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[17, 5, 576, 579, 46, 32, 31],⟨areaIndex (0,7,9),true,(214363/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(214363/1000000)⟩, ⟨areaIndex (0,5,7),false,(710851/1000000)⟩, ⟨areaIndex (0,2,7),true,(51683/200000)⟩,
   ⟨areaIndex (3,7,8),true,(1289/12500)⟩, ⟨areaIndex (2,8,9),false,(252673/500000)⟩, ⟨areaIndex (0,5,8),true,(49699/500000)⟩,
   ⟨areaIndex (4,5,7),true,(95057/1000000)⟩, ⟨areaIndex (2,3,7),false,(447803/1000000)⟩, ⟨areaIndex (0,7,8),true,(12371/100000)⟩,
   ⟨areaIndex (3,8,9),true,(24689/250000)⟩, ⟨areaIndex (3,4,8),false,(65373/125000)⟩, ⟨areaIndex (4,8,9),false,(549507/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[18, 6, 577, 580, 549, 547],⟨areaIndex (1,5,7),false,(80121/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[19, 7, 578, 581, 596, 58, 56],⟨areaIndex (1,7,9),true,(37321/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[20, 8, 579, 582, 589, 55, 54],⟨areaIndex (2,7,9),true,(93303/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[21, 9, 580, 583, 21],⟨areaIndex (4,5,7),false,(177387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[22, 10, 581, 584, 13, 53, 571],⟨areaIndex (7,8,9),true,(66423/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[15, 576, 8, 585, 623, 622, 18],⟨areaIndex (0,1,7),true,(5777/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[17, 1, 576, 577, 54, 22, 603],⟨areaIndex (1,2,7),true,(47393/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,4, false⟩,[18, 2, 577, 578, 52, 33],⟨areaIndex (2,4,7),false,(88237/250000)⟩⟩,
   .regular ⟨.polynomial 51,[49, 13, 584],⟨areaIndex (0,3,5),true,(224637/500000)⟩⟩, .regular ⟨.polynomial 25,[47, 9, 579],⟨areaIndex (0,4,9),true,(8651/20000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 18, 578],⟨areaIndex (0,5,7),true,(79027/250000)⟩⟩, .regular ⟨.polynomial 46,[12, 19, 579],⟨areaIndex (0,5,8),false,(494141/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(494141/1000000)⟩, ⟨areaIndex (0,5,7),true,(79027/250000)⟩, ⟨areaIndex (0,4,9),true,(8651/20000)⟩,
   ⟨areaIndex (0,3,5),true,(224637/500000)⟩, ⟨areaIndex (2,4,7),false,(88237/250000)⟩, ⟨areaIndex (1,2,7),true,(47393/500000)⟩,
   ⟨areaIndex (0,1,7),true,(5777/50000)⟩, ⟨areaIndex (7,8,9),true,(66423/500000)⟩, ⟨areaIndex (4,5,7),false,(177387/500000)⟩,
   ⟨areaIndex (2,7,9),true,(93303/500000)⟩, ⟨areaIndex (1,7,9),true,(37321/200000)⟩, ⟨areaIndex (1,5,7),false,(80121/100000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 52,[17, 52, 579],⟨areaIndex (0,5,9),true,(226961/500000)⟩⟩, .regular ⟨.polynomial 26,[607, 11, 583],⟨areaIndex (1,4,9),true,(74521/200000)⟩⟩,
   .regular ⟨.polynomial 27,[605, 29, 582],⟨areaIndex (1,5,7),true,(307397/1000000)⟩⟩, .regular ⟨.polynomial 28,[606, 37, 582],⟨areaIndex (1,5,9),true,(358261/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[30, 599, 592],⟨areaIndex (2,3,5),true,(459367/1000000)⟩⟩, .regular ⟨.polynomial 30,[602, 14, 587],⟨areaIndex (2,4,9),true,(186303/500000)⟩⟩,
   .regular ⟨.polynomial 32,[601, 39, 585],⟨areaIndex (2,5,9),true,(358261/1000000)⟩⟩, .regular ⟨.polynomial 33,[599, 22, 590],⟨areaIndex (3,4,8),true,(1807/6250)⟩⟩,
   .regular ⟨.polynomial 53,[26, 590, 62],⟨areaIndex (4,5,9),true,(38589/125000)⟩⟩, .regular ⟨.polynomial 34,[592, 591, 16],⟨areaIndex (4,8,9),true,(159423/500000)⟩⟩,
   .regular ⟨.polynomial 47,[38, 4, 619, 67, 26],⟨areaIndex (1,2,4),true,(99913/1000000)⟩⟩, .regular ⟨.polynomial 58,[636, 69, 14, 610, 42],⟨areaIndex (0,3,9),true,(9479/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(9479/100000)⟩, ⟨areaIndex (1,2,4),true,(99913/1000000)⟩, ⟨areaIndex (4,8,9),true,(159423/500000)⟩,
   ⟨areaIndex (4,5,9),true,(38589/125000)⟩, ⟨areaIndex (3,4,8),true,(1807/6250)⟩, ⟨areaIndex (2,5,9),true,(358261/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(186303/500000)⟩, ⟨areaIndex (2,3,5),true,(459367/1000000)⟩, ⟨areaIndex (1,5,9),true,(358261/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(307397/1000000)⟩, ⟨areaIndex (1,4,9),true,(74521/200000)⟩, ⟨areaIndex (0,5,9),true,(226961/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 2,[7, 598, 611, 601, 31],⟨areaIndex (3,5,9),true,(22943/200000)⟩⟩, .regular ⟨.polynomial 3,[637, 5, 630, 56, 585],⟨areaIndex (2,4,8),true,(83457/500000)⟩⟩,
   .regular ⟨.polynomial 54,[56, 596, 611, 5, 52],⟨areaIndex (4,5,7),true,(47533/500000)⟩⟩, .regular ⟨.polynomial 55,[47, 594, 14, 610, 51],⟨areaIndex (0,5,8),true,(49713/500000)⟩⟩,
   .regular ⟨.polynomial 5,[605, 10, 602, 58, 3, 613, 45],⟨areaIndex (5,7,9),true,(30183/250000)⟩⟩, .regular ⟨.polynomial 36,[64, 612, 9, 49, 634, 12, 54],⟨areaIndex (0,3,8),true,(257421/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[635, 11, 8, 50, 20, 613, 55],⟨areaIndex (0,8,9),true,(262079/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 33, 636, 67, 1, 616, 591],⟨areaIndex (2,7,8),true,(145367/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[645, 5, 23, 617, 52, 612, 51],⟨areaIndex (0,4,7),true,(31353/250000)⟩⟩, .regular ⟨.polynomial 59,[651, 605, 629, 638, 649, 13, 592],⟨areaIndex (1,4,8),true,(23939/250000)⟩⟩,
   .regular ⟨.polynomial 48,[25, 604, 611, 24, 23, 612, 57],⟨areaIndex (0,3,7),true,(86751/500000)⟩⟩, .regular ⟨.polynomial 60,[631, 605, 612, 21, 20, 613, 58],⟨areaIndex (1,3,7),true,(41493/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(41493/250000)⟩, ⟨areaIndex (0,3,7),true,(86751/500000)⟩, ⟨areaIndex (1,4,8),true,(23939/250000)⟩,
   ⟨areaIndex (0,4,7),true,(31353/250000)⟩, ⟨areaIndex (2,7,8),true,(145367/1000000)⟩, ⟨areaIndex (0,8,9),true,(262079/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(257421/1000000)⟩, ⟨areaIndex (5,7,9),true,(30183/250000)⟩, ⟨areaIndex (0,5,8),true,(49713/500000)⟩,
   ⟨areaIndex (4,5,7),true,(47533/500000)⟩, ⟨areaIndex (2,4,8),true,(83457/500000)⟩, ⟨areaIndex (3,5,9),true,(22943/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 42,[19, 606, 613, 18, 65, 614, 59],⟨areaIndex (2,3,7),true,(42117/250000)⟩⟩, .regular ⟨.polynomial 11,[2, 4, 617],⟨areaIndex (0,3,4),true,(195957/500000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 10, 614],⟨areaIndex (0,3,5),true,(449847/1000000)⟩⟩, .regular ⟨.polynomial 56,[644, 11, 611],⟨areaIndex (0,4,5),true,(142713/500000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 40, 610],⟨areaIndex (0,4,9),true,(17311/40000)⟩⟩, .regular ⟨.polynomial 61,[13, 49, 609],⟨areaIndex (0,5,7),true,(39517/125000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 11, 609],⟨areaIndex (0,5,9),true,(90901/200000)⟩⟩, .regular ⟨.polynomial 62,[7, 637, 623],⟨areaIndex (1,3,4),true,(87993/250000)⟩⟩,
   .regular ⟨.polynomial 63,[10, 635, 616],⟨areaIndex (1,4,5),true,(70439/250000)⟩⟩, .regular ⟨.polynomial 14,[8, 630, 625],⟨areaIndex (2,3,4),true,(88617/250000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 629, 618],⟨areaIndex (2,4,5),true,(176457/500000)⟩⟩, .regular ⟨.polynomial 17,[630, 15, 615],⟨areaIndex (2,5,7),true,(331367/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(331367/1000000)⟩, ⟨areaIndex (2,4,5),true,(176457/500000)⟩, ⟨areaIndex (2,3,4),true,(88617/250000)⟩,
   ⟨areaIndex (1,4,5),true,(70439/250000)⟩, ⟨areaIndex (1,3,4),true,(87993/250000)⟩, ⟨areaIndex (0,5,9),true,(90901/200000)⟩,
   ⟨areaIndex (0,5,7),true,(39517/125000)⟩, ⟨areaIndex (0,4,9),true,(17311/40000)⟩, ⟨areaIndex (0,4,5),true,(142713/500000)⟩,
   ⟨areaIndex (0,3,5),true,(449847/1000000)⟩, ⟨areaIndex (0,3,4),true,(195957/500000)⟩, ⟨areaIndex (2,3,7),true,(42117/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 57,[628, 625, 21],⟨areaIndex (3,4,5),true,(140533/500000)⟩⟩, .regular ⟨.polynomial 19,[22, 619, 20],⟨areaIndex (4,5,9),true,(154399/500000)⟩⟩,
   .regular ⟨.polynomial 64,[12],⟨areaIndex (0,1,3),false,(304043/500000)⟩⟩, .regular ⟨.polynomial 65,[7],⟨areaIndex (0,1,4),false,(162007/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,9),false,(323543/500000)⟩⟩, .regular ⟨.polynomial 20,[35],⟨areaIndex (2,4,5),false,(313697/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,5,9),false,(345601/500000)⟩⟩, .regular ⟨.polynomial 21,[36],⟨areaIndex (4,5,9),false,(641739/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[7],⟨areaIndex (3,5,9),false,(599071/1000000)⟩⟩, .support 49 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [43, 68] ⟨areaIndex (1,8,9),true,(172459/1000000)⟩,
   .support 50 ⟨areaIndex (2,4,9), areaIndex (4,8,9), areaIndex (2,8,9), (1023/1000)⟩ [40, 69] ⟨areaIndex (2,8,9),true,(172459/1000000)⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (0,2,5),true,(142713/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(142713/500000)⟩, ⟨areaIndex (2,8,9),true,(172459/1000000)⟩, ⟨areaIndex (1,8,9),true,(172459/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(599071/1000000)⟩, ⟨areaIndex (4,5,9),false,(641739/1000000)⟩, ⟨areaIndex (2,5,9),false,(345601/500000)⟩,
   ⟨areaIndex (2,4,5),false,(313697/500000)⟩, ⟨areaIndex (2,4,9),false,(323543/500000)⟩, ⟨areaIndex (0,1,4),false,(162007/250000)⟩,
   ⟨areaIndex (0,1,3),false,(304043/500000)⟩, ⟨areaIndex (4,5,9),true,(154399/500000)⟩, ⟨areaIndex (3,4,5),true,(140533/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 23,[11],⟨areaIndex (2,3,5),false,(359467/500000)⟩⟩, .regular ⟨.polynomial 23,[44],⟨areaIndex (3,4,5),false,(540633/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15],⟨areaIndex (2,3,4),false,(323543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[623, 643, 30, 28, 12, 11],⟨areaIndex (0,1,7),false,(565009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[621, 636, 36, 669, 683, 41, 663],⟨areaIndex (1,2,8),true,(18777/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[622, 637, 37, 670, 683, 21, 661],⟨areaIndex (1,3,8),true,(214621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[623, 638, 38, 671, 60, 660, 51],⟨areaIndex (1,7,8),true,(121399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[624, 639, 39, 672, 680, 21, 50],⟨areaIndex (2,3,8),true,(273451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[624, 638, 68, 35, 8, 14, 13],⟨areaIndex (2,5,7),false,(286233/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[70, 637, 77, 41, 634, 5],⟨areaIndex (0,1,8),false,(48311/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[71, 638, 78, 42, 686, 69],⟨areaIndex (1,5,8),false,(544787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 647, 654, 3, 690, 689, 687],⟨areaIndex (0,1,8),true,(100523/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(100523/1000000)⟩, ⟨areaIndex (1,5,8),false,(544787/1000000)⟩, ⟨areaIndex (0,1,8),false,(48311/100000)⟩,
   ⟨areaIndex (2,5,7),false,(286233/500000)⟩, ⟨areaIndex (2,3,8),true,(273451/1000000)⟩, ⟨areaIndex (1,7,8),true,(121399/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(214621/1000000)⟩, ⟨areaIndex (1,2,8),true,(18777/200000)⟩, ⟨areaIndex (0,1,7),false,(565009/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(323543/500000)⟩, ⟨areaIndex (3,4,5),false,(540633/1000000)⟩, ⟨areaIndex (2,3,5),false,(359467/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[11, 648, 655, 4, 685, 12],⟨areaIndex (0,2,8),true,(138317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[12, 649, 656, 5, 12],⟨areaIndex (3,5,8),false,(352483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[13, 650, 657, 6, 21, 652, 18],⟨areaIndex (4,8,9),false,(549317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[14, 651, 658, 7, 20, 50],⟨areaIndex (5,8,9),false,(20253/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[22, 648, 659, 50, 13, 14],⟨areaIndex (3,4,8),false,(261423/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[23, 649, 660, 51, 664, 655, 52],⟨areaIndex (3,8,9),true,(98777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[24, 650, 661, 52, 24],⟨areaIndex (4,5,8),false,(9187/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, true⟩,[26, 649, 76, 664, 642, 640],⟨areaIndex (0,2,7),false,(727917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,3, true⟩,[27, 650, 77, 665, 693, 640, 56],⟨areaIndex (0,3,7),false,(102717/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[28, 651, 78, 666, 8, 686, 50],⟨areaIndex (0,7,8),true,(123813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,9, true⟩,[29, 652, 79, 667, 692, 638],⟨areaIndex (0,7,9),false,(613783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,2, true⟩,[30, 653, 80, 668, 636, 634],⟨areaIndex (1,2,7),false,(39843/62500)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(39843/62500)⟩, ⟨areaIndex (0,7,9),false,(613783/1000000)⟩, ⟨areaIndex (0,7,8),true,(123813/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(102717/200000)⟩, ⟨areaIndex (0,2,7),false,(727917/1000000)⟩, ⟨areaIndex (4,5,8),false,(9187/25000)⟩,
   ⟨areaIndex (3,8,9),true,(98777/1000000)⟩, ⟨areaIndex (3,4,8),false,(261423/500000)⟩, ⟨areaIndex (5,8,9),false,(20253/62500)⟩,
   ⟨areaIndex (4,8,9),false,(549317/1000000)⟩, ⟨areaIndex (3,5,8),false,(352483/1000000)⟩, ⟨areaIndex (0,2,8),true,(138317/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,3, true⟩,[31, 654, 81, 669, 684, 634, 679],⟨areaIndex (1,3,7),false,(547883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,9, true⟩,[32, 655, 82, 670, 682, 631],⟨areaIndex (1,7,9),false,(605831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[33, 656, 83, 671, 23, 673],⟨areaIndex (2,3,7),false,(11193/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[34, 657, 84, 672, 34],⟨areaIndex (2,7,9),false,(230543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,3,5, false⟩,[35, 658, 85, 673, 71, 26, 63],⟨areaIndex (3,5,7),false,(12109/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,3,8, false⟩,[36, 659, 86, 674, 21, 12, 11],⟨areaIndex (3,7,8),false,(319061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[37, 660, 87, 675, 43, 40],⟨areaIndex (4,5,7),true,(47551/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,8, true⟩,[38, 661, 88, 676, 674, 12, 15],⟨areaIndex (5,7,8),false,(147529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, true⟩,[39, 662, 89, 677, 73, 36],⟨areaIndex (5,7,9),false,(405787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[24, 661, 61, 676, 655, 13],⟨areaIndex (0,2,8),false,(321031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,4, true⟩,[25, 662, 62, 677, 706, 651, 61],⟨areaIndex (0,4,8),false,(224101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,7, true⟩,[26, 663, 63, 678, 97, 96],⟨areaIndex (0,7,8),false,(109477/250000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(109477/250000)⟩, ⟨areaIndex (0,4,8),false,(224101/500000)⟩, ⟨areaIndex (0,2,8),false,(321031/500000)⟩,
   ⟨areaIndex (5,7,9),false,(405787/1000000)⟩, ⟨areaIndex (5,7,8),false,(147529/500000)⟩, ⟨areaIndex (4,5,7),true,(47551/500000)⟩,
   ⟨areaIndex (3,7,8),false,(319061/1000000)⟩, ⟨areaIndex (3,5,7),false,(12109/40000)⟩, ⟨areaIndex (2,7,9),false,(230543/500000)⟩,
   ⟨areaIndex (2,3,7),false,(11193/25000)⟩, ⟨areaIndex (1,7,9),false,(605831/1000000)⟩, ⟨areaIndex (1,3,7),false,(547883/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[27, 664, 64, 679, 648, 12],⟨areaIndex (1,2,8),false,(313677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[28, 665, 65, 680, 74, 644, 691],⟨areaIndex (1,4,8),false,(112761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,7, true⟩,[29, 666, 66, 681, 91, 97],⟨areaIndex (1,7,8),false,(525491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[30, 667, 67, 682, 30],⟨areaIndex (2,5,8),false,(334099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,7, true⟩,[31, 668, 68, 683, 31],⟨areaIndex (2,7,8),false,(193233/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[46, 668, 42, 684, 714, 660, 77],⟨areaIndex (0,3,8),false,(299797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[47, 669, 43, 685, 42, 59],⟨areaIndex (0,5,8),true,(24889/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[48, 670, 44, 686, 713, 658],⟨areaIndex (0,8,9),false,(630783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[49, 671, 45, 687, 704, 653, 699],⟨areaIndex (1,3,8),false,(349347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[50, 672, 46, 688, 702, 650],⟨areaIndex (1,8,9),false,(349883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[51, 673, 47, 689, 45, 693],⟨areaIndex (2,3,8),false,(512959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[52, 674, 48, 690, 53, 89],⟨areaIndex (2,4,8),false,(25527/62500)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(25527/62500)⟩, ⟨areaIndex (2,3,8),false,(512959/1000000)⟩, ⟨areaIndex (1,8,9),false,(349883/500000)⟩,
   ⟨areaIndex (1,3,8),false,(349347/500000)⟩, ⟨areaIndex (0,8,9),false,(630783/1000000)⟩, ⟨areaIndex (0,5,8),true,(24889/250000)⟩,
   ⟨areaIndex (0,3,8),false,(299797/500000)⟩, ⟨areaIndex (2,7,8),false,(193233/500000)⟩, ⟨areaIndex (2,5,8),false,(334099/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(525491/1000000)⟩, ⟨areaIndex (1,4,8),false,(112761/200000)⟩, ⟨areaIndex (1,2,8),false,(313677/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[53, 675, 49, 691, 53],⟨areaIndex (2,8,9),false,(252601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[54, 676, 50, 692, 72, 686, 683],⟨areaIndex (3,7,8),true,(51577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[55, 677, 51, 693, 653, 53],⟨areaIndex (3,8,9),false,(252187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, false⟩,[56, 678, 52, 694, 103, 107, 681],⟨areaIndex (4,7,8),false,(147141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[50, 21, 689, 692, 725, 724, 52],⟨areaIndex (0,2,7),true,(129231/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[51, 22, 690, 693, 673, 73],⟨areaIndex (0,4,7),false,(93333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[52, 23, 691, 694, 673, 671],⟨areaIndex (0,5,7),false,(355403/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[53, 24, 692, 695, 91, 74, 72],⟨areaIndex (0,7,9),true,(26851/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[54, 25, 693, 696, 666, 71],⟨areaIndex (1,4,7),false,(96101/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[55, 26, 694, 697, 666, 664],⟨areaIndex (1,5,7),false,(801161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[56, 27, 695, 698, 713, 104, 102],⟨areaIndex (1,7,9),true,(23341/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[57, 28, 696, 699, 706, 101, 100],⟨areaIndex (2,7,9),true,(23341/125000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(23341/125000)⟩, ⟨areaIndex (1,7,9),true,(23341/125000)⟩, ⟨areaIndex (1,5,7),false,(801161/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(96101/200000)⟩, ⟨areaIndex (0,7,9),true,(26851/125000)⟩, ⟨areaIndex (0,5,7),false,(355403/500000)⟩,
   ⟨areaIndex (0,4,7),false,(93333/200000)⟩, ⟨areaIndex (0,2,7),true,(129231/500000)⟩, ⟨areaIndex (4,7,8),false,(147141/500000)⟩,
   ⟨areaIndex (3,8,9),false,(252187/500000)⟩, ⟨areaIndex (3,7,8),true,(51577/500000)⟩, ⟨areaIndex (2,8,9),false,(252601/500000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[58, 29, 697, 700, 58],⟨areaIndex (4,5,7),false,(354633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[59, 30, 698, 701, 43, 99, 688],⟨areaIndex (7,8,9),true,(66433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[45, 693, 12, 702, 740, 739, 50],⟨areaIndex (0,1,7),true,(115547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[46, 694, 13, 703, 46],⟨areaIndex (3,4,7),false,(81673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, false⟩,[47, 695, 14, 704, 665, 13],⟨areaIndex (3,7,9),false,(453453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[50, 3, 695, 696, 102, 60, 722],⟨areaIndex (1,2,7),true,(94821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,4, false⟩,[51, 4, 696, 697, 100, 73],⟨areaIndex (2,4,7),false,(352761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,4,9, false⟩,[52, 5, 697, 698, 52],⟨areaIndex (4,7,9),false,(323451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,8,9, true⟩,[53, 6, 698, 699, 53],⟨areaIndex (7,8,9),false,(363317/1000000)⟩⟩, .support 67 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [22, 35] ⟨areaIndex (0,2,3),false,(392853/500000)⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(392853/500000)⟩, ⟨areaIndex (7,8,9),false,(363317/1000000)⟩, ⟨areaIndex (4,7,9),false,(323451/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(352761/1000000)⟩, ⟨areaIndex (1,2,7),true,(94821/1000000)⟩, ⟨areaIndex (3,7,9),false,(453453/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(81673/250000)⟩, ⟨areaIndex (0,1,7),true,(115547/1000000)⟩, ⟨areaIndex (7,8,9),true,(66433/500000)⟩,
   ⟨areaIndex (4,5,7),false,(354633/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(225799895227/500000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(304043/500000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(162007/250000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(115547/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(565009/1000000)⟩, ⟨areaIndex (0,1,8),true,(100523/1000000)⟩, ⟨areaIndex (0,1,8),false,(48311/100000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(107760304620197/157000000000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,2,3),false,(392853/500000)⟩, ⟨areaIndex (0,2,4),true,(84996271703/250000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(142713/500000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(129231/500000)⟩,
   ⟨areaIndex (0,2,7),false,(727917/1000000)⟩, ⟨areaIndex (0,2,8),true,(138317/1000000)⟩, ⟨areaIndex (0,2,8),false,(321031/500000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(195957/500000)⟩,
   ⟨areaIndex (0,3,4),false,(98284231301/125000000000)⟩, ⟨areaIndex (0,3,5),true,(449847/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(86751/500000)⟩, ⟨areaIndex (0,3,7),false,(102717/200000)⟩, ⟨areaIndex (0,3,8),true,(257421/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(299797/500000)⟩, ⟨areaIndex (0,3,9),true,(9479/100000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(142713/500000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(31353/250000)⟩,
   ⟨areaIndex (0,4,7),false,(93333/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(224101/500000)⟩,
   ⟨areaIndex (0,4,9),true,(17311/40000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(39517/125000)⟩,
   ⟨areaIndex (0,5,7),false,(355403/500000)⟩, ⟨areaIndex (0,5,8),true,(24889/250000)⟩, ⟨areaIndex (0,5,8),false,(494141/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(90901/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(123813/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(109477/250000)⟩, ⟨areaIndex (0,7,9),true,(26851/125000)⟩, ⟨areaIndex (0,7,9),false,(613783/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(262079/1000000)⟩, ⟨areaIndex (0,8,9),false,(630783/1000000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(99913/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(94821/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(39843/62500)⟩, ⟨areaIndex (1,2,8),true,(18777/200000)⟩, ⟨areaIndex (1,2,8),false,(313677/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,3,4),true,(87993/250000)⟩,
   ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (1,3,5),true,(465941334693/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(41493/250000)⟩, ⟨areaIndex (1,3,7),false,(547883/1000000)⟩, ⟨areaIndex (1,3,8),true,(214621/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(349347/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(70439/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),false,(96101/200000)⟩, ⟨areaIndex (1,4,8),true,(23939/250000)⟩, ⟨areaIndex (1,4,8),false,(112761/200000)⟩,
   ⟨areaIndex (1,4,9),true,(74521/200000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(307397/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(801161/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),false,(544787/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(358261/1000000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,7,8),true,(121399/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(525491/1000000)⟩, ⟨areaIndex (1,7,9),true,(23341/125000)⟩, ⟨areaIndex (1,7,9),false,(605831/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(172459/1000000)⟩, ⟨areaIndex (1,8,9),false,(349883/500000)⟩, ⟨areaIndex (2,3,4),true,(88617/250000)⟩,
   ⟨areaIndex (2,3,4),false,(323543/500000)⟩, ⟨areaIndex (2,3,5),true,(459367/1000000)⟩, ⟨areaIndex (2,3,5),false,(359467/500000)⟩,
   ⟨areaIndex (2,3,7),true,(42117/250000)⟩, ⟨areaIndex (2,3,7),false,(11193/25000)⟩, ⟨areaIndex (2,3,8),true,(273451/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(512959/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (2,4,5),true,(176457/500000)⟩, ⟨areaIndex (2,4,5),false,(313697/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(352761/1000000)⟩, ⟨areaIndex (2,4,8),true,(83457/500000)⟩, ⟨areaIndex (2,4,8),false,(25527/62500)⟩,
   ⟨areaIndex (2,4,9),true,(186303/500000)⟩, ⟨areaIndex (2,4,9),false,(323543/500000)⟩, ⟨areaIndex (2,5,7),true,(331367/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(286233/500000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(334099/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(358261/1000000)⟩, ⟨areaIndex (2,5,9),false,(345601/500000)⟩, ⟨areaIndex (2,7,8),true,(145367/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(193233/500000)⟩, ⟨areaIndex (2,7,9),true,(23341/125000)⟩, ⟨areaIndex (2,7,9),false,(230543/500000)⟩,
   ⟨areaIndex (2,8,9),true,(172459/1000000)⟩, ⟨areaIndex (2,8,9),false,(252601/500000)⟩, ⟨areaIndex (3,4,5),true,(140533/500000)⟩,
   ⟨areaIndex (3,4,5),false,(540633/1000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(81673/250000)⟩,
   ⟨areaIndex (3,4,8),true,(1807/6250)⟩, ⟨areaIndex (3,4,8),false,(261423/500000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(12109/40000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(352483/1000000)⟩, ⟨areaIndex (3,5,9),true,(22943/200000)⟩,
   ⟨areaIndex (3,5,9),false,(599071/1000000)⟩, ⟨areaIndex (3,7,8),true,(51577/500000)⟩, ⟨areaIndex (3,7,8),false,(319061/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(453453/1000000)⟩, ⟨areaIndex (3,8,9),true,(98777/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(252187/500000)⟩, ⟨areaIndex (4,5,7),true,(47551/500000)⟩, ⟨areaIndex (4,5,7),false,(354633/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(9187/25000)⟩, ⟨areaIndex (4,5,9),true,(154399/500000)⟩,
   ⟨areaIndex (4,5,9),false,(641739/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(147141/500000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(323451/1000000)⟩, ⟨areaIndex (4,8,9),true,(159423/500000)⟩,
   ⟨areaIndex (4,8,9),false,(549317/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(147529/500000)⟩,
   ⟨areaIndex (5,7,9),true,(30183/250000)⟩, ⟨areaIndex (5,7,9),false,(405787/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(20253/62500)⟩, ⟨areaIndex (7,8,9),true,(66433/500000)⟩, ⟨areaIndex (7,8,9),false,(363317/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hsub : exported.all (state55.contains) = true := by decide +kernel
  intro e he
  exact hb56 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmppStage0
