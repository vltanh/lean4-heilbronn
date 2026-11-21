module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((3753/31250),(126593/200000)), ((21139/200000),(490707/1000000)), ((62293/125000),(879837/1000000)), ((83193/200000),(893453/1000000)), ((62293/125000),(879837/1000000)), ((487131/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((404489/1000000),(196763/250000)), ((524119/1000000),(907/1000)), ((105693/1000000),(56179/100000)), ((166201/500000),(52881/62500)), ((71/100),(1)), ((3753/31250),(703437/1000000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(287741739971/500000000000)⟩, ⟨areaIndex (2,4,5),false,(879837/1000000)⟩, ⟨areaIndex (2,3,4),false,(62707/125000)⟩,
   ⟨areaIndex (1,8,9),false,(378334645077/500000000000)⟩, ⟨areaIndex (1,5,9),false,(193730954743/200000000000)⟩, ⟨areaIndex (1,4,9),false,(26473419553/31250000000)⟩,
   ⟨areaIndex (1,4,5),false,(879837/1000000)⟩, ⟨areaIndex (1,3,9),false,(138323406377/200000000000)⟩, ⟨areaIndex (1,3,5),false,(197747702967/200000000000)⟩,
   ⟨areaIndex (1,3,4),false,(146195351743/200000000000)⟩, ⟨areaIndex (1,2,9),false,(272280063027/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387071/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387071/500000)⟩, ⟨areaIndex (1,2,3),false,(345829746163/500000000000)⟩, ⟨areaIndex (0,5,9),false,(27497/31250)⟩,
   ⟨areaIndex (0,4,9),false,(27497/31250)⟩, ⟨areaIndex (0,4,5),false,(24192877989/31250000000)⟩, ⟨areaIndex (0,3,9),false,(773357/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(27497/31250)⟩, ⟨areaIndex (0,3,4),false,(91557432383/125000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,5),false,(24192877989/31250000000)⟩, ⟨areaIndex (0,2,4),false,(879837/1000000)⟩, ⟨areaIndex (0,1,9),false,(83443262963/125000000000)⟩,
   ⟨areaIndex (0,1,8),false,(460178280967/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(13492970379/31250000000)⟩, ⟨areaIndex (0,1,4),false,(14740253409/20000000000)⟩,
   ⟨areaIndex (0,1,2),false,(49000479103/100000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(212258260029/500000000000)⟩, ⟨areaIndex (2,3,4),true,(120163/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(296966500019/1000000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(226104672819/500000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(62293/125000)⟩, ⟨areaIndex (0,2,3),true,(33442567617/125000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(4776580447/31250000000)⟩, ⟨areaIndex (0,1,3),true,(30273574791/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (287741739971/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (879837/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (62707/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (378334645077/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (193730954743/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (26473419553/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (879837/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (138323406377/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197747702967/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (146195351743/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (272280063027/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387071/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387071/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (345829746163/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (27497/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (27497/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (24192877989/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (773357/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (27497/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (91557432383/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 5]), ((-1),[0, 2])] (24192877989/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (879837/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (83443262963/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (460178280967/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (13492970379/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (14740253409/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (49000479103/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (212258260029/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (120163/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (296966500019/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (226104672819/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (62293/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (33442567617/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (4776580447/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (30273574791/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 8 1 2 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 0 3 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 0 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 1 2 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 1 4 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 2 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (3,4,5,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((27497/31250),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((27497/31250),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,3,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,4,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 7 2 3 4 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 1 9 0 2 4 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 4 1 3 5 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 4 8 0 2 5 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 7 8 2 3 4 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (4,7,8,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,2,4) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,4,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 4 9 1 3 5 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (2,5,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (0,3,5) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 4 8 0 1 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,4,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 3 7 2 4 5 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 5 7 2 3 4 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def terms62 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation63 : Relation := .fan (4,5,9) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def terms64 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms65 : SignedPoly := [((1),[(1,2,4),(2,4,8)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,8)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation66 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 5 0 4 8 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def terms69 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms70 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms71 : SignedPoly := [((-1),[(1,4,9),(4,8,9)]), ((1023/1000),[(1,4,9)]), ((-1023/1000),[(1,8,9)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 1) (c := 0) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   clause64_holds S hbox hs,
   clause65_holds S hs,
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   clause69_holds S hbox hs,
   clause70_holds S hbox hs,
   clause71_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 51, 43],⟨areaIndex (1,2,7),false,(294071/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 44, 33],⟨areaIndex (2,5,7),false,(693837/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 40, 37],⟨areaIndex (4,5,7),false,(97371/250000)⟩⟩, .regular ⟨.polynomial 3,[77, 65, 74, 69, 29],⟨areaIndex (0,2,5),true,(98089/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[78, 48, 0, 61, 26],⟨areaIndex (1,2,5),true,(104461/1000000)⟩⟩, .regular ⟨.polynomial 5,[60, 40, 59, 43, 5],⟨areaIndex (1,3,7),true,(23633/200000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 42, 51, 45, 8],⟨areaIndex (3,5,9),true,(65211/500000)⟩⟩, .regular ⟨.polynomial 7,[59, 50, 58, 51, 19],⟨areaIndex (4,5,7),true,(119047/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[79, 52, 70, 3, 14],⟨areaIndex (0,2,5),true,(106481/1000000)⟩⟩, .regular ⟨.polynomial 9,[53, 37, 49, 1, 7],⟨areaIndex (4,5,8),true,(54489/500000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 68, 54, 79, 5, 70, 16],⟨areaIndex (0,2,8),true,(113889/1000000)⟩⟩, .regular ⟨.polynomial 11,[74, 54, 46, 77, 70, 58, 12],⟨areaIndex (0,3,7),true,(12027/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(12027/100000)⟩, ⟨areaIndex (0,2,8),true,(113889/1000000)⟩, ⟨areaIndex (4,5,8),true,(54489/500000)⟩,
   ⟨areaIndex (0,2,5),true,(106481/1000000)⟩, ⟨areaIndex (4,5,7),true,(119047/1000000)⟩, ⟨areaIndex (3,5,9),true,(65211/500000)⟩,
   ⟨areaIndex (1,3,7),true,(23633/200000)⟩, ⟨areaIndex (1,2,5),true,(104461/1000000)⟩, ⟨areaIndex (0,2,5),true,(98089/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(97371/250000)⟩, ⟨areaIndex (2,5,7),false,(693837/1000000)⟩, ⟨areaIndex (1,2,7),false,(294071/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[76, 52, 49, 3, 72, 58, 13],⟨areaIndex (0,3,8),true,(3379/31250)⟩⟩, .regular ⟨.polynomial 13,[70, 48, 56, 67, 64, 59, 13],⟨areaIndex (1,2,7),true,(186769/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[65, 7, 44, 68, 64, 49, 14],⟨areaIndex (1,7,9),true,(69621/500000)⟩⟩, .regular ⟨.polynomial 15,[58, 49, 46, 61, 57, 50, 15],⟨areaIndex (2,7,8),true,(128719/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 77, 54],⟨areaIndex (0,3,4),true,(30627/100000)⟩⟩, .regular ⟨.polynomial 17,[4, 75, 51],⟨areaIndex (0,3,5),true,(18383/62500)⟩⟩,
   .regular ⟨.polynomial 18,[78, 76, 8],⟨areaIndex (0,4,5),true,(147489/500000)⟩⟩, .regular ⟨.polynomial 19,[5, 70, 62],⟨areaIndex (1,2,4),true,(372769/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 71, 58],⟨areaIndex (1,3,4),true,(60833/200000)⟩⟩, .regular ⟨.polynomial 21,[72, 6, 51],⟨areaIndex (1,4,9),true,(162621/500000)⟩⟩,
   .regular ⟨.polynomial 22,[65, 6, 53],⟨areaIndex (2,4,8),true,(314719/1000000)⟩⟩, .regular ⟨.polynomial 23,[61, 58, 15],⟨areaIndex (3,4,5),true,(305047/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(305047/1000000)⟩, ⟨areaIndex (2,4,8),true,(314719/1000000)⟩, ⟨areaIndex (1,4,9),true,(162621/500000)⟩,
   ⟨areaIndex (1,3,4),true,(60833/200000)⟩, ⟨areaIndex (1,2,4),true,(372769/1000000)⟩, ⟨areaIndex (0,4,5),true,(147489/500000)⟩,
   ⟨areaIndex (0,3,5),true,(18383/62500)⟩, ⟨areaIndex (0,3,4),true,(30627/100000)⟩, ⟨areaIndex (2,7,8),true,(128719/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(69621/500000)⟩, ⟨areaIndex (1,2,7),true,(186769/1000000)⟩, ⟨areaIndex (0,3,8),true,(3379/31250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[68],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 25,[61],⟨areaIndex (4,5,9),false,(98363/125000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (3,5,9),false,(574857/1000000)⟩⟩, .support 27 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [81, 0] ⟨areaIndex (1,5,9),true,(99049/500000)⟩,
   .regular ⟨.polynomial 28,[9],⟨areaIndex (0,2,5),true,(147489/500000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,5),false,(694953/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[74],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[47, 21, 89, 91, 101, 82, 80],⟨areaIndex (1,7,8),true,(115343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[48, 22, 90, 92, 100, 10, 4],⟨areaIndex (1,8,9),true,(33381/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[49, 23, 91, 93, 100, 80, 79],⟨areaIndex (2,3,8),true,(17747/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,2, true⟩,[46, 77, 85, 20, 108, 56],⟨areaIndex (0,2,7),false,(65727/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,3, true⟩,[47, 78, 86, 21, 108, 102, 54],⟨areaIndex (0,3,7),false,(10123/20000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(10123/20000)⟩, ⟨areaIndex (0,2,7),false,(65727/100000)⟩, ⟨areaIndex (2,3,8),true,(17747/100000)⟩,
   ⟨areaIndex (1,8,9),true,(33381/250000)⟩, ⟨areaIndex (1,7,8),true,(115343/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(694953/1000000)⟩, ⟨areaIndex (0,2,5),true,(147489/500000)⟩, ⟨areaIndex (1,5,9),true,(99049/500000)⟩,
   ⟨areaIndex (3,5,9),false,(574857/1000000)⟩, ⟨areaIndex (4,5,9),false,(98363/125000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[48, 79, 87, 22, 105, 25, 96],⟨areaIndex (0,7,8),true,(95509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,9, true⟩,[49, 80, 88, 23, 105, 102, 52],⟨areaIndex (0,7,9),false,(646149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,1,5, false⟩,[50, 81, 89, 24, 49, 44],⟨areaIndex (1,5,7),false,(761443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,9, true⟩,[51, 82, 90, 25, 95, 44],⟨areaIndex (1,7,9),false,(158109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 74, 80, 6, 114, 113, 111],⟨areaIndex (0,1,8),true,(10081/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 75, 81, 7, 88, 42],⟨areaIndex (2,4,8),false,(314137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[12, 76, 82, 8, 11, 42],⟨areaIndex (3,4,8),false,(462409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[13, 77, 83, 9, 87, 19],⟨areaIndex (4,5,8),true,(66847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[2, 75, 28, 87, 88, 0],⟨areaIndex (4,5,7),true,(122519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[45, 0, 80, 83, 112, 111, 16],⟨areaIndex (0,2,7),true,(309273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[46, 1, 81, 84, 25, 100],⟨areaIndex (1,3,7),true,(15279/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[4, 78, 80, 85, 120, 119, 6],⟨areaIndex (0,1,7),true,(30361/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(30361/250000)⟩, ⟨areaIndex (1,3,7),true,(15279/125000)⟩, ⟨areaIndex (0,2,7),true,(309273/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(122519/1000000)⟩, ⟨areaIndex (4,5,8),true,(66847/500000)⟩, ⟨areaIndex (3,4,8),false,(462409/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(314137/500000)⟩, ⟨areaIndex (0,1,8),true,(10081/100000)⟩, ⟨areaIndex (1,7,9),false,(158109/250000)⟩,
   ⟨areaIndex (1,5,7),false,(761443/1000000)⟩, ⟨areaIndex (0,7,9),false,(646149/1000000)⟩, ⟨areaIndex (0,7,8),true,(95509/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[5, 79, 81, 86, 101, 26, 15],⟨areaIndex (1,7,9),true,(73929/500000)⟩⟩, .regular ⟨.polynomial 31,[109, 107, 5],⟨areaIndex (0,4,5),true,(159847/500000)⟩⟩,
   .regular ⟨.polynomial 32,[108, 13, 78],⟨areaIndex (0,5,7),true,(281509/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 102, 89],⟨areaIndex (1,3,4),true,(38529/125000)⟩⟩,
   .regular ⟨.polynomial 34,[103, 3, 82],⟨areaIndex (1,4,9),true,(166929/500000)⟩⟩, .regular ⟨.polynomial 35,[101, 21, 81],⟨areaIndex (1,5,7),true,(301343/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[92, 89, 9],⟨areaIndex (3,4,5),true,(308519/1000000)⟩⟩, .regular ⟨.polynomial 4,[129, 99, 26, 35, 77],⟨areaIndex (1,2,5),true,(49583/250000)⟩⟩,
   .regular ⟨.polynomial 36,[36, 101, 112, 103, 31],⟨areaIndex (1,2,3),true,(37453/250000)⟩⟩, .regular ⟨.polynomial 37,[1, 98, 113, 101, 69],⟨areaIndex (2,5,9),true,(53599/500000)⟩⟩,
   .regular ⟨.polynomial 38,[105, 0, 103, 102, 28],⟨areaIndex (2,4,9),true,(111407/1000000)⟩⟩, .regular ⟨.polynomial 39,[126, 95, 42, 104, 28],⟨areaIndex (0,3,9),true,(174393/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(174393/1000000)⟩, ⟨areaIndex (2,4,9),true,(111407/1000000)⟩, ⟨areaIndex (2,5,9),true,(53599/500000)⟩,
   ⟨areaIndex (1,2,3),true,(37453/250000)⟩, ⟨areaIndex (1,2,5),true,(49583/250000)⟩, ⟨areaIndex (3,4,5),true,(308519/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(301343/1000000)⟩, ⟨areaIndex (1,4,9),true,(166929/500000)⟩, ⟨areaIndex (1,3,4),true,(38529/125000)⟩,
   ⟨areaIndex (0,5,7),true,(281509/1000000)⟩, ⟨areaIndex (0,4,5),true,(159847/500000)⟩, ⟨areaIndex (1,7,9),true,(73929/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[3, 96, 8, 105, 29],⟨areaIndex (1,3,9),true,(139209/1000000)⟩⟩, .regular ⟨.polynomial 6,[107, 97, 106, 6, 30],⟨areaIndex (3,5,9),true,(44557/200000)⟩⟩,
   .regular ⟨.polynomial 41,[106, 98, 3, 7, 36],⟨areaIndex (2,3,4),true,(125699/1000000)⟩⟩, .regular ⟨.polynomial 42,[107, 97, 103, 8, 33],⟨areaIndex (4,5,8),true,(134159/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[100, 18, 5, 52, 109, 125, 33],⟨areaIndex (0,7,9),true,(83023/500000)⟩⟩, .regular ⟨.polynomial 44,[109, 133, 15, 121, 36, 12, 87],⟨areaIndex (1,5,9),true,(219079/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[48, 109, 101, 132, 15, 3, 67],⟨areaIndex (0,3,7),true,(123983/1000000)⟩⟩, .regular ⟨.polynomial 45,[121, 110, 102, 47, 13, 4, 68],⟨areaIndex (1,3,7),true,(130253/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[51, 108, 105, 39, 128, 114, 69],⟨areaIndex (0,3,8),true,(170783/1000000)⟩⟩, .regular ⟨.polynomial 13,[49, 104, 112, 123, 120, 115, 69],⟨areaIndex (1,2,7),true,(100961/500000)⟩⟩,
   .regular ⟨.polynomial 14,[121, 8, 100, 124, 17, 105, 70],⟨areaIndex (1,7,9),true,(163033/1000000)⟩⟩, .regular ⟨.polynomial 15,[114, 105, 102, 117, 48, 106, 71],⟨areaIndex (2,7,8),true,(134491/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(134491/1000000)⟩, ⟨areaIndex (1,7,9),true,(163033/1000000)⟩, ⟨areaIndex (1,2,7),true,(100961/500000)⟩,
   ⟨areaIndex (0,3,8),true,(170783/1000000)⟩, ⟨areaIndex (1,3,7),true,(130253/1000000)⟩, ⟨areaIndex (0,3,7),true,(123983/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(219079/1000000)⟩, ⟨areaIndex (0,7,9),true,(83023/500000)⟩, ⟨areaIndex (4,5,8),true,(134159/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(125699/1000000)⟩, ⟨areaIndex (3,5,9),true,(44557/200000)⟩, ⟨areaIndex (1,3,9),true,(139209/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[43, 101, 14, 132, 137, 8, 30],⟨areaIndex (0,5,9),true,(83359/500000)⟩⟩, .regular ⟨.polynomial 47,[109, 1, 14, 106, 118, 104, 42],⟨areaIndex (7,8,9),true,(51499/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 135, 112],⟨areaIndex (0,3,4),true,(309983/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 133, 109],⟨areaIndex (0,3,5),true,(356783/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[136, 134, 12],⟨areaIndex (0,4,5),true,(320159/1000000)⟩⟩, .regular ⟨.polynomial 48,[138, 12, 107],⟨areaIndex (0,4,9),true,(176023/500000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 129, 121],⟨areaIndex (1,2,4),true,(193961/500000)⟩⟩, .regular ⟨.polynomial 20,[11, 130, 117],⟨areaIndex (1,3,4),true,(316253/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[131, 9, 110],⟨areaIndex (1,4,9),true,(349033/1000000)⟩⟩, .regular ⟨.polynomial 22,[124, 9, 112],⟨areaIndex (2,4,8),true,(320491/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[113, 112, 8],⟨areaIndex (4,8,9),true,(144499/500000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(320159/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(320159/1000000)⟩, ⟨areaIndex (4,8,9),true,(144499/500000)⟩, ⟨areaIndex (2,4,8),true,(320491/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(349033/1000000)⟩, ⟨areaIndex (1,3,4),true,(316253/1000000)⟩, ⟨areaIndex (1,2,4),true,(193961/500000)⟩,
   ⟨areaIndex (0,4,9),true,(176023/500000)⟩, ⟨areaIndex (0,4,5),true,(320159/1000000)⟩, ⟨areaIndex (0,3,5),true,(356783/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(309983/1000000)⟩, ⟨areaIndex (7,8,9),true,(51499/500000)⟩, ⟨areaIndex (0,5,9),true,(83359/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[29],⟨areaIndex (2,3,5),false,(691481/1000000)⟩⟩, .regular ⟨.polynomial 30,[22],⟨areaIndex (2,4,5),false,(874301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[102, 22, 144, 146, 38, 137, 32],⟨areaIndex (1,7,8),true,(122957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[103, 23, 145, 147, 154, 24, 133],⟨areaIndex (2,3,8),true,(7447/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[97, 126, 139, 20, 47, 19, 148],⟨areaIndex (0,7,8),true,(103889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[4, 123, 129, 1, 163, 162, 160],⟨areaIndex (0,1,8),true,(2017/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 124, 130, 2, 27, 4],⟨areaIndex (2,4,8),false,(622219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[6, 125, 131, 3, 60, 91],⟨areaIndex (3,4,8),false,(461841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[7, 126, 132, 4, 136, 37],⟨areaIndex (4,5,8),true,(8427/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[2, 124, 21, 136, 137, 0],⟨areaIndex (4,5,7),true,(123881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[94, 0, 129, 132, 161, 160, 10],⟨areaIndex (0,2,7),true,(156671/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[95, 1, 130, 133, 35, 17, 22],⟨areaIndex (0,7,9),true,(198319/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(198319/1000000)⟩, ⟨areaIndex (0,2,7),true,(156671/500000)⟩, ⟨areaIndex (4,5,7),true,(123881/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(8427/62500)⟩, ⟨areaIndex (3,4,8),false,(461841/1000000)⟩, ⟨areaIndex (2,4,8),false,(622219/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(2017/20000)⟩, ⟨areaIndex (0,7,8),true,(103889/1000000)⟩, ⟨areaIndex (2,3,8),true,(7447/40000)⟩,
   ⟨areaIndex (1,7,8),true,(122957/1000000)⟩, ⟨areaIndex (2,4,5),false,(874301/1000000)⟩, ⟨areaIndex (2,3,5),false,(691481/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[96, 2, 131, 134, 35, 15, 30],⟨areaIndex (1,7,9),true,(23253/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 128, 130, 135, 170, 169, 7],⟨areaIndex (0,1,7),true,(121493/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[3, 159, 141],⟨areaIndex (0,2,4),true,(249671/500000)⟩⟩, .regular ⟨.polynomial 31,[159, 157, 6],⟨areaIndex (0,4,5),true,(5013/15625)⟩⟩,
   .regular ⟨.polynomial 51,[161, 4, 130],⟨areaIndex (0,4,9),true,(384319/1000000)⟩⟩, .regular ⟨.polynomial 32,[159, 12, 129],⟨areaIndex (0,5,7),true,(289889/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[153, 5, 132],⟨areaIndex (1,4,9),true,(46503/125000)⟩⟩, .regular ⟨.polynomial 35,[151, 16, 131],⟨areaIndex (1,5,7),true,(308957/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[142, 139, 10],⟨areaIndex (3,4,5),true,(309881/1000000)⟩⟩, .regular ⟨.polynomial 4,[179, 149, 21, 26, 127],⟨areaIndex (1,2,5),true,(42903/200000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 151, 162, 43, 81],⟨areaIndex (1,2,3),true,(1561/10000)⟩⟩, .regular ⟨.polynomial 37,[1, 48, 163, 151, 119],⟨areaIndex (2,5,9),true,(114243/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(114243/1000000)⟩, ⟨areaIndex (1,2,3),true,(1561/10000)⟩, ⟨areaIndex (1,2,5),true,(42903/200000)⟩,
   ⟨areaIndex (3,4,5),true,(309881/1000000)⟩, ⟨areaIndex (1,5,7),true,(308957/1000000)⟩, ⟨areaIndex (1,4,9),true,(46503/125000)⟩,
   ⟨areaIndex (0,5,7),true,(289889/1000000)⟩, ⟨areaIndex (0,4,9),true,(384319/1000000)⟩, ⟨areaIndex (0,4,5),true,(5013/15625)⟩,
   ⟨areaIndex (0,2,4),true,(249671/500000)⟩, ⟨areaIndex (0,1,7),true,(121493/1000000)⟩, ⟨areaIndex (1,7,9),true,(23253/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[45, 0, 153, 152, 23],⟨areaIndex (2,4,9),true,(57053/500000)⟩⟩, .regular ⟨.polynomial 39,[176, 145, 34, 154, 78],⟨areaIndex (0,3,9),true,(175521/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 146, 30, 155, 79],⟨areaIndex (1,3,9),true,(71779/500000)⟩⟩, .regular ⟨.polynomial 41,[155, 147, 2, 6, 85],⟨areaIndex (2,3,4),true,(63477/500000)⟩⟩,
   .regular ⟨.polynomial 42,[156, 146, 152, 7, 27],⟨areaIndex (4,5,8),true,(27003/200000)⟩⟩, .regular ⟨.polynomial 44,[157, 181, 13, 169, 29, 10, 135],⟨areaIndex (1,5,9),true,(121321/500000)⟩⟩,
   .regular ⟨.polynomial 11,[38, 157, 149, 15, 12, 2, 28],⟨areaIndex (0,3,7),true,(3329/25000)⟩⟩, .regular ⟨.polynomial 45,[169, 158, 150, 36, 11, 3, 29],⟨areaIndex (1,3,7),true,(134227/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[41, 156, 153, 32, 176, 162, 30],⟨areaIndex (0,3,8),true,(36059/200000)⟩⟩, .regular ⟨.polynomial 13,[38, 152, 160, 171, 168, 163, 117],⟨areaIndex (1,2,7),true,(204371/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[161, 152, 149, 164, 36, 153, 118],⟨areaIndex (2,7,8),true,(2116/15625)⟩⟩, .regular ⟨.polynomial 46,[35, 36, 11, 179, 184, 6, 28],⟨areaIndex (0,5,9),true,(185957/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(185957/1000000)⟩, ⟨areaIndex (2,7,8),true,(2116/15625)⟩, ⟨areaIndex (1,2,7),true,(204371/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(36059/200000)⟩, ⟨areaIndex (1,3,7),true,(134227/1000000)⟩, ⟨areaIndex (0,3,7),true,(3329/25000)⟩,
   ⟨areaIndex (1,5,9),true,(121321/500000)⟩, ⟨areaIndex (4,5,8),true,(27003/200000)⟩, ⟨areaIndex (2,3,4),true,(63477/500000)⟩,
   ⟨areaIndex (1,3,9),true,(71779/500000)⟩, ⟨areaIndex (0,3,9),true,(175521/1000000)⟩, ⟨areaIndex (2,4,9),true,(57053/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[156, 1, 11, 153, 165, 151, 89],⟨areaIndex (7,8,9),true,(52051/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 182, 159],⟨areaIndex (0,3,4),true,(7979/25000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 180, 156],⟨areaIndex (0,3,5),true,(73259/200000)⟩⟩, .regular ⟨.polynomial 18,[183, 181, 10],⟨areaIndex (0,4,5),true,(64203/200000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 175, 167],⟨areaIndex (1,2,4),true,(390371/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 176, 163],⟨areaIndex (1,3,4),true,(320227/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[169, 7, 157],⟨areaIndex (2,4,8),true,(20089/62500)⟩⟩, .regular ⟨.polynomial 49,[158, 157, 6],⟨areaIndex (4,8,9),true,(145051/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(64203/200000)⟩⟩, .regular ⟨.polynomial 29,[24],⟨areaIndex (2,3,5),false,(690119/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18],⟨areaIndex (2,4,5),false,(436523/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[147, 18, 189, 191, 33, 182, 27],⟨areaIndex (1,7,8),true,(123911/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(123911/1000000)⟩, ⟨areaIndex (2,4,5),false,(436523/500000)⟩, ⟨areaIndex (2,3,5),false,(690119/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(64203/200000)⟩, ⟨areaIndex (4,8,9),true,(145051/500000)⟩, ⟨areaIndex (2,4,8),true,(20089/62500)⟩,
   ⟨areaIndex (1,3,4),true,(320227/1000000)⟩, ⟨areaIndex (1,2,4),true,(390371/1000000)⟩, ⟨areaIndex (0,4,5),true,(64203/200000)⟩,
   ⟨areaIndex (0,3,5),true,(73259/200000)⟩, ⟨areaIndex (0,3,4),true,(7979/25000)⟩, ⟨areaIndex (7,8,9),true,(52051/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[148, 19, 190, 192, 199, 20, 178],⟨areaIndex (2,3,8),true,(187217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[142, 171, 184, 17, 43, 16, 193],⟨areaIndex (0,7,8),true,(21021/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[4, 168, 174, 1, 208, 207, 205],⟨areaIndex (0,1,8),true,(20173/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 169, 175, 2, 23, 4],⟨areaIndex (2,4,8),false,(155159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[6, 170, 176, 3, 105, 136],⟨areaIndex (3,4,8),false,(461617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[7, 171, 177, 4, 181, 32],⟨areaIndex (4,5,8),true,(67641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[2, 169, 19, 181, 182, 0],⟨areaIndex (4,5,7),true,(15533/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[139, 0, 174, 177, 206, 40, 10],⟨areaIndex (0,2,7),true,(156821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[140, 1, 175, 178, 30, 39, 20],⟨areaIndex (0,7,9),true,(210949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[141, 2, 176, 179, 30, 38, 27],⟨areaIndex (1,7,9),true,(196491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 173, 175, 180, 215, 214, 7],⟨areaIndex (0,1,7),true,(15189/125000)⟩⟩, .regular ⟨.polynomial 50,[3, 204, 186],⟨areaIndex (0,2,4),true,(249821/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(249821/500000)⟩, ⟨areaIndex (0,1,7),true,(15189/125000)⟩, ⟨areaIndex (1,7,9),true,(196491/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(210949/1000000)⟩, ⟨areaIndex (0,2,7),true,(156821/500000)⟩, ⟨areaIndex (4,5,7),true,(15533/125000)⟩,
   ⟨areaIndex (4,5,8),true,(67641/500000)⟩, ⟨areaIndex (3,4,8),false,(461617/1000000)⟩, ⟨areaIndex (2,4,8),false,(155159/250000)⟩,
   ⟨areaIndex (0,1,8),true,(20173/200000)⟩, ⟨areaIndex (0,7,8),true,(21021/200000)⟩, ⟨areaIndex (2,3,8),true,(187217/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 31,[204, 202, 6],⟨areaIndex (0,4,5),true,(160641/500000)⟩⟩, .regular ⟨.polynomial 51,[206, 4, 175],⟨areaIndex (0,4,9),true,(396949/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[204, 12, 174],⟨areaIndex (0,5,7),true,(58221/200000)⟩⟩, .regular ⟨.polynomial 34,[198, 5, 177],⟨areaIndex (1,4,9),true,(382491/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[196, 16, 176],⟨areaIndex (1,5,7),true,(309911/1000000)⟩⟩, .regular ⟨.polynomial 2,[187, 184, 10],⟨areaIndex (3,4,5),true,(38783/125000)⟩⟩,
   .regular ⟨.polynomial 4,[224, 194, 21, 25, 172],⟨areaIndex (1,2,5),true,(107893/500000)⟩⟩, .regular ⟨.polynomial 36,[26, 196, 207, 39, 126],⟨areaIndex (1,2,3),true,(78613/500000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 43, 208, 196, 164],⟨areaIndex (2,5,9),true,(57589/500000)⟩⟩, .regular ⟨.polynomial 38,[41, 0, 198, 197, 23],⟨areaIndex (2,4,9),true,(114711/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[221, 190, 32, 199, 123],⟨areaIndex (0,3,9),true,(17831/100000)⟩⟩, .regular ⟨.polynomial 40,[3, 191, 29, 200, 124],⟨areaIndex (1,3,9),true,(36277/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(36277/250000)⟩, ⟨areaIndex (0,3,9),true,(17831/100000)⟩, ⟨areaIndex (2,4,9),true,(114711/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(57589/500000)⟩, ⟨areaIndex (1,2,3),true,(78613/500000)⟩, ⟨areaIndex (1,2,5),true,(107893/500000)⟩,
   ⟨areaIndex (3,4,5),true,(38783/125000)⟩, ⟨areaIndex (1,5,7),true,(309911/1000000)⟩, ⟨areaIndex (1,4,9),true,(382491/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(58221/200000)⟩, ⟨areaIndex (0,4,9),true,(396949/1000000)⟩, ⟨areaIndex (0,4,5),true,(160641/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[200, 192, 2, 6, 130],⟨areaIndex (2,3,4),true,(7953/62500)⟩⟩, .regular ⟨.polynomial 42,[201, 191, 197, 7, 27],⟨areaIndex (4,5,8),true,(135333/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[202, 226, 13, 214, 29, 10, 180],⟨areaIndex (1,5,9),true,(246871/1000000)⟩⟩, .regular ⟨.polynomial 11,[36, 202, 194, 15, 12, 2, 28],⟨areaIndex (0,3,7),true,(134671/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[38, 200, 197, 31, 220, 206, 29],⟨areaIndex (0,3,8),true,(90903/500000)⟩⟩, .regular ⟨.polynomial 13,[36, 196, 204, 215, 212, 207, 161],⟨areaIndex (1,2,7),true,(102383/500000)⟩⟩,
   .regular ⟨.polynomial 15,[205, 196, 193, 208, 35, 197, 162],⟨areaIndex (2,7,8),true,(5423/40000)⟩⟩, .regular ⟨.polynomial 46,[34, 35, 10, 223, 228, 5, 27],⟨areaIndex (0,5,9),true,(187589/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[218, 194, 199, 16, 15, 200, 138],⟨areaIndex (1,3,7),true,(5411/40000)⟩⟩, .regular ⟨.polynomial 47,[201, 2, 11, 198, 210, 196, 134],⟨areaIndex (7,8,9),true,(26083/250000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 227, 204],⟨areaIndex (0,3,4),true,(320671/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 225, 201],⟨areaIndex (0,3,5),true,(183903/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(183903/500000)⟩, ⟨areaIndex (0,3,4),true,(320671/1000000)⟩, ⟨areaIndex (7,8,9),true,(26083/250000)⟩,
   ⟨areaIndex (1,3,7),true,(5411/40000)⟩, ⟨areaIndex (0,5,9),true,(187589/1000000)⟩, ⟨areaIndex (2,7,8),true,(5423/40000)⟩,
   ⟨areaIndex (1,2,7),true,(102383/500000)⟩, ⟨areaIndex (0,3,8),true,(90903/500000)⟩, ⟨areaIndex (0,3,7),true,(134671/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(246871/1000000)⟩, ⟨areaIndex (4,5,8),true,(135333/1000000)⟩, ⟨areaIndex (2,3,4),true,(7953/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 18,[228, 226, 10],⟨areaIndex (0,4,5),true,(321333/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 220, 212],⟨areaIndex (1,2,4),true,(195383/500000)⟩⟩,
   .regular ⟨.polynomial 22,[213, 7, 201],⟨areaIndex (2,4,8),true,(12863/40000)⟩⟩, .regular ⟨.polynomial 49,[202, 201, 5],⟨areaIndex (4,8,9),true,(72583/250000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(321333/1000000)⟩⟩, .regular ⟨.polynomial 29,[23],⟨areaIndex (2,3,5),false,(86217/125000)⟩⟩,
   .regular ⟨.polynomial 30,[17],⟨areaIndex (2,4,5),false,(54547/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[191, 17, 233, 235, 32, 226, 26],⟨areaIndex (1,7,8),true,(124041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[192, 18, 234, 236, 243, 19, 222],⟨areaIndex (2,3,8),true,(93741/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[186, 215, 228, 12, 42, 16, 237],⟨areaIndex (0,7,8),true,(105299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[4, 212, 218, 1, 252, 251, 249],⟨areaIndex (0,1,8),true,(100869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 213, 219, 2, 22, 4],⟨areaIndex (2,4,8),false,(620241/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(620241/1000000)⟩, ⟨areaIndex (0,1,8),true,(100869/1000000)⟩, ⟨areaIndex (0,7,8),true,(105299/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(93741/500000)⟩, ⟨areaIndex (1,7,8),true,(124041/1000000)⟩, ⟨areaIndex (2,4,5),false,(54547/62500)⟩,
   ⟨areaIndex (2,3,5),false,(86217/125000)⟩, ⟨areaIndex (0,2,5),true,(321333/1000000)⟩, ⟨areaIndex (4,8,9),true,(72583/250000)⟩,
   ⟨areaIndex (2,4,8),true,(12863/40000)⟩, ⟨areaIndex (1,2,4),true,(195383/500000)⟩, ⟨areaIndex (0,4,5),true,(321333/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[6, 214, 220, 3, 149, 180],⟨areaIndex (3,4,8),false,(230777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[7, 215, 221, 4, 225, 31],⟨areaIndex (4,5,8),true,(135409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[2, 213, 19, 225, 226, 0],⟨areaIndex (4,5,7),true,(124363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[183, 0, 218, 221, 250, 39, 10],⟨areaIndex (0,2,7),true,(313741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[184, 1, 219, 222, 29, 38, 20],⟨areaIndex (0,7,9),true,(107571/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[185, 2, 220, 223, 29, 37, 26],⟨areaIndex (1,7,9),true,(39983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 217, 219, 224, 259, 258, 7],⟨areaIndex (0,1,7),true,(60759/500000)⟩⟩, .regular ⟨.polynomial 50,[3, 248, 230],⟨areaIndex (0,2,4),true,(499741/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[248, 246, 6],⟨areaIndex (0,4,5),true,(321409/1000000)⟩⟩, .regular ⟨.polynomial 51,[250, 4, 219],⟨areaIndex (0,4,9),true,(200571/500000)⟩⟩,
   .regular ⟨.polynomial 32,[248, 12, 218],⟨areaIndex (0,5,7),true,(291299/1000000)⟩⟩, .regular ⟨.polynomial 34,[242, 5, 221],⟨areaIndex (1,4,9),true,(77183/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(77183/200000)⟩, ⟨areaIndex (0,5,7),true,(291299/1000000)⟩, ⟨areaIndex (0,4,9),true,(200571/500000)⟩,
   ⟨areaIndex (0,4,5),true,(321409/1000000)⟩, ⟨areaIndex (0,2,4),true,(499741/1000000)⟩, ⟨areaIndex (0,1,7),true,(60759/500000)⟩,
   ⟨areaIndex (1,7,9),true,(39983/200000)⟩, ⟨areaIndex (0,7,9),true,(107571/500000)⟩, ⟨areaIndex (0,2,7),true,(313741/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(124363/1000000)⟩, ⟨areaIndex (4,5,8),true,(135409/1000000)⟩, ⟨areaIndex (3,4,8),false,(230777/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[240, 16, 220],⟨areaIndex (1,5,7),true,(310041/1000000)⟩⟩, .regular ⟨.polynomial 2,[231, 228, 10],⟨areaIndex (3,4,5),true,(310363/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[268, 238, 21, 24, 216],⟨areaIndex (1,2,5),true,(216071/1000000)⟩⟩, .regular ⟨.polynomial 37,[0, 41, 251, 239, 207],⟨areaIndex (2,5,9),true,(115389/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[39, 0, 241, 240, 22],⟨areaIndex (2,4,9),true,(57431/500000)⟩⟩, .regular ⟨.polynomial 39,[264, 233, 30, 242, 166],⟨areaIndex (0,3,9),true,(17877/100000)⟩⟩,
   .regular ⟨.polynomial 41,[242, 234, 1, 4, 172],⟨areaIndex (2,3,4),true,(63661/500000)⟩⟩, .regular ⟨.polynomial 42,[243, 233, 239, 5, 25],⟨areaIndex (4,5,8),true,(67711/500000)⟩⟩,
   .regular ⟨.polynomial 53,[256, 236, 8, 245, 175],⟨areaIndex (1,3,9),true,(9097/62500)⟩⟩, .regular ⟨.polynomial 44,[245, 269, 12, 257, 28, 9, 223],⟨areaIndex (1,5,9),true,(248273/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[34, 245, 237, 14, 11, 3, 27],⟨areaIndex (0,3,7),true,(134941/1000000)⟩⟩, .regular ⟨.polynomial 12,[36, 243, 240, 30, 263, 249, 28],⟨areaIndex (0,3,8),true,(18213/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(18213/100000)⟩, ⟨areaIndex (0,3,7),true,(134941/1000000)⟩, ⟨areaIndex (1,5,9),true,(248273/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(9097/62500)⟩, ⟨areaIndex (4,5,8),true,(67711/500000)⟩, ⟨areaIndex (2,3,4),true,(63661/500000)⟩,
   ⟨areaIndex (0,3,9),true,(17877/100000)⟩, ⟨areaIndex (2,4,9),true,(57431/500000)⟩, ⟨areaIndex (2,5,9),true,(115389/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(216071/1000000)⟩, ⟨areaIndex (3,4,5),true,(310363/1000000)⟩, ⟨areaIndex (1,5,7),true,(310041/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 13,[34, 239, 247, 258, 255, 250, 204],⟨areaIndex (1,2,7),true,(20483/100000)⟩⟩, .regular ⟨.polynomial 15,[248, 239, 236, 251, 34, 240, 205],⟨areaIndex (2,7,8),true,(135599/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 34, 10, 266, 271, 6, 26],⟨areaIndex (0,5,9),true,(188021/1000000)⟩⟩, .regular ⟨.polynomial 52,[261, 237, 242, 15, 14, 243, 181],⟨areaIndex (1,3,7),true,(27139/200000)⟩⟩,
   .regular ⟨.polynomial 47,[244, 2, 11, 241, 253, 239, 177],⟨areaIndex (7,8,9),true,(20877/200000)⟩⟩, .regular ⟨.polynomial 16,[6, 270, 247],⟨areaIndex (0,3,4),true,(320941/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 268, 244],⟨areaIndex (0,3,5),true,(36813/100000)⟩⟩, .regular ⟨.polynomial 18,[271, 269, 11],⟨areaIndex (0,4,5),true,(160711/500000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 263, 255],⟨areaIndex (1,2,4),true,(39083/100000)⟩⟩, .regular ⟨.polynomial 22,[256, 7, 244],⟨areaIndex (2,4,8),true,(321599/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[245, 244, 5],⟨areaIndex (4,8,9),true,(58077/200000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(160711/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(160711/500000)⟩, ⟨areaIndex (4,8,9),true,(58077/200000)⟩, ⟨areaIndex (2,4,8),true,(321599/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(39083/100000)⟩, ⟨areaIndex (0,4,5),true,(160711/500000)⟩, ⟨areaIndex (0,3,5),true,(36813/100000)⟩,
   ⟨areaIndex (0,3,4),true,(320941/1000000)⟩, ⟨areaIndex (7,8,9),true,(20877/200000)⟩, ⟨areaIndex (1,3,7),true,(27139/200000)⟩,
   ⟨areaIndex (0,5,9),true,(188021/1000000)⟩, ⟨areaIndex (2,7,8),true,(135599/1000000)⟩, ⟨areaIndex (1,2,7),true,(20483/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 29,[22],⟨areaIndex (2,3,5),false,(689637/1000000)⟩⟩, .regular ⟨.polynomial 30,[18],⟨areaIndex (2,4,5),false,(436339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[234, 18, 276, 278, 31, 269, 25],⟨areaIndex (1,7,8),true,(124061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[235, 19, 277, 279, 286, 20, 265],⟨areaIndex (2,3,8),true,(187551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[229, 258, 271, 12, 41, 16, 280],⟨areaIndex (0,7,8),true,(5267/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[4, 255, 261, 1, 295, 294, 292],⟨areaIndex (0,1,8),true,(100871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 256, 262, 2, 23, 4],⟨areaIndex (2,4,8),false,(620141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[6, 257, 263, 3, 192, 223],⟨areaIndex (3,4,8),false,(461537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[7, 258, 264, 4, 268, 30],⟨areaIndex (4,5,8),true,(135441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[2, 256, 19, 268, 269, 0],⟨areaIndex (4,5,7),true,(124387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[226, 0, 261, 264, 293, 38, 10],⟨areaIndex (0,2,7),true,(78443/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[227, 1, 262, 265, 29, 37, 20],⟨areaIndex (0,7,9),true,(216201/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(216201/1000000)⟩, ⟨areaIndex (0,2,7),true,(78443/250000)⟩, ⟨areaIndex (4,5,7),true,(124387/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(135441/1000000)⟩, ⟨areaIndex (3,4,8),false,(461537/1000000)⟩, ⟨areaIndex (2,4,8),false,(620141/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(100871/1000000)⟩, ⟨areaIndex (0,7,8),true,(5267/50000)⟩, ⟨areaIndex (2,3,8),true,(187551/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(124061/1000000)⟩, ⟨areaIndex (2,4,5),false,(436339/500000)⟩, ⟨areaIndex (2,3,5),false,(689637/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[228, 2, 263, 266, 27, 36, 26],⟨areaIndex (1,7,9),true,(40199/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 260, 262, 267, 302, 301, 7],⟨areaIndex (0,1,7),true,(1519/12500)⟩⟩,
   .regular ⟨.polynomial 50,[3, 291, 273],⟨areaIndex (0,2,4),true,(124943/250000)⟩⟩, .regular ⟨.polynomial 31,[291, 289, 6],⟨areaIndex (0,4,5),true,(321441/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[293, 4, 262],⟨areaIndex (0,4,9),true,(402201/1000000)⟩⟩, .regular ⟨.polynomial 32,[291, 12, 261],⟨areaIndex (0,5,7),true,(14567/50000)⟩⟩,
   .regular ⟨.polynomial 34,[285, 5, 264],⟨areaIndex (1,4,9),true,(77399/200000)⟩⟩, .regular ⟨.polynomial 35,[283, 16, 263],⟨areaIndex (1,5,7),true,(310061/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[274, 271, 10],⟨areaIndex (3,4,5),true,(310387/1000000)⟩⟩, .regular ⟨.polynomial 4,[311, 281, 21, 24, 259],⟨areaIndex (1,2,5),true,(108067/500000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 41, 294, 282, 250],⟨areaIndex (2,5,9),true,(1443/12500)⟩⟩, .regular ⟨.polynomial 38,[40, 0, 284, 283, 22],⟨areaIndex (2,4,9),true,(114901/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(114901/1000000)⟩, ⟨areaIndex (2,5,9),true,(1443/12500)⟩, ⟨areaIndex (1,2,5),true,(108067/500000)⟩,
   ⟨areaIndex (3,4,5),true,(310387/1000000)⟩, ⟨areaIndex (1,5,7),true,(310061/1000000)⟩, ⟨areaIndex (1,4,9),true,(77399/200000)⟩,
   ⟨areaIndex (0,5,7),true,(14567/50000)⟩, ⟨areaIndex (0,4,9),true,(402201/1000000)⟩, ⟨areaIndex (0,4,5),true,(321441/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(124943/250000)⟩, ⟨areaIndex (0,1,7),true,(1519/12500)⟩, ⟨areaIndex (1,7,9),true,(40199/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[307, 276, 30, 285, 209],⟨areaIndex (0,3,9),true,(44713/250000)⟩⟩, .regular ⟨.polynomial 41,[285, 277, 1, 4, 215],⟨areaIndex (2,3,4),true,(127341/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[286, 276, 282, 5, 25],⟨areaIndex (4,5,8),true,(27089/200000)⟩⟩, .regular ⟨.polynomial 53,[299, 279, 8, 288, 218],⟨areaIndex (1,3,9),true,(3647/25000)⟩⟩,
   .regular ⟨.polynomial 44,[288, 312, 12, 300, 28, 9, 266],⟨areaIndex (1,5,9),true,(24871/100000)⟩⟩, .regular ⟨.polynomial 11,[34, 288, 280, 14, 11, 3, 27],⟨areaIndex (0,3,7),true,(135003/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[36, 286, 283, 30, 306, 292, 28],⟨areaIndex (0,3,8),true,(91101/500000)⟩⟩, .regular ⟨.polynomial 13,[34, 282, 290, 301, 298, 293, 247],⟨areaIndex (1,2,7),true,(204841/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[291, 282, 279, 294, 34, 283, 248],⟨areaIndex (2,7,8),true,(135603/1000000)⟩⟩, .regular ⟨.polynomial 46,[33, 34, 10, 309, 314, 6, 26],⟨areaIndex (0,5,9),true,(47033/250000)⟩⟩,
   .regular ⟨.polynomial 52,[304, 280, 285, 15, 14, 286, 224],⟨areaIndex (1,3,7),true,(5433/40000)⟩⟩, .regular ⟨.polynomial 47,[287, 2, 11, 284, 296, 282, 220],⟨areaIndex (7,8,9),true,(52199/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(52199/500000)⟩, ⟨areaIndex (1,3,7),true,(5433/40000)⟩, ⟨areaIndex (0,5,9),true,(47033/250000)⟩,
   ⟨areaIndex (2,7,8),true,(135603/1000000)⟩, ⟨areaIndex (1,2,7),true,(204841/1000000)⟩, ⟨areaIndex (0,3,8),true,(91101/500000)⟩,
   ⟨areaIndex (0,3,7),true,(135003/1000000)⟩, ⟨areaIndex (1,5,9),true,(24871/100000)⟩, ⟨areaIndex (1,3,9),true,(3647/25000)⟩,
   ⟨areaIndex (4,5,8),true,(27089/200000)⟩, ⟨areaIndex (2,3,4),true,(127341/1000000)⟩, ⟨areaIndex (0,3,9),true,(44713/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 16,[6, 313, 290],⟨areaIndex (0,3,4),true,(321003/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 311, 287],⟨areaIndex (0,3,5),true,(184101/500000)⟩⟩,
   .regular ⟨.polynomial 18,[314, 312, 11],⟨areaIndex (0,4,5),true,(64289/200000)⟩⟩, .regular ⟨.polynomial 19,[7, 306, 298],⟨areaIndex (1,2,4),true,(390841/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[299, 7, 287],⟨areaIndex (2,4,8),true,(321603/1000000)⟩⟩, .regular ⟨.polynomial 54,[297, 8, 285],⟨areaIndex (2,5,7),true,(321603/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[289, 288, 6],⟨areaIndex (4,8,9),true,(145199/500000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(64289/200000)⟩⟩,
   .regular ⟨.polynomial 29,[23],⟨areaIndex (2,3,5),false,(689613/1000000)⟩⟩, .regular ⟨.polynomial 30,[19],⟨areaIndex (2,4,5),false,(872659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[278, 19, 320, 322, 32, 313, 26],⟨areaIndex (1,7,8),true,(3877/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[279, 20, 321, 323, 330, 21, 309],⟨areaIndex (2,3,8),true,(11723/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(11723/62500)⟩, ⟨areaIndex (1,7,8),true,(3877/31250)⟩, ⟨areaIndex (2,4,5),false,(872659/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(689613/1000000)⟩, ⟨areaIndex (0,2,5),true,(64289/200000)⟩, ⟨areaIndex (4,8,9),true,(145199/500000)⟩,
   ⟨areaIndex (2,5,7),true,(321603/1000000)⟩, ⟨areaIndex (2,4,8),true,(321603/1000000)⟩, ⟨areaIndex (1,2,4),true,(390841/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(64289/200000)⟩, ⟨areaIndex (0,3,5),true,(184101/500000)⟩, ⟨areaIndex (0,3,4),true,(321003/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[273, 302, 315, 13, 42, 17, 324],⟨areaIndex (0,7,8),true,(2107/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[4, 299, 305, 1, 5, 11],⟨areaIndex (0,5,8),true,(23251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 300, 306, 2, 24, 4],⟨areaIndex (2,4,8),false,(155029/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[6, 301, 307, 3, 311, 30],⟨areaIndex (4,5,8),true,(135449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[6, 42, 10, 311, 289, 284],⟨areaIndex (0,5,7),false,(172917/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[2, 300, 20, 312, 313, 1],⟨areaIndex (4,5,7),true,(62197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[270, 0, 305, 308, 337, 39, 10],⟨areaIndex (0,2,7),true,(313781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[271, 1, 306, 309, 30, 38, 21],⟨areaIndex (0,7,9),true,(43289/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[272, 2, 307, 310, 28, 37, 27],⟨areaIndex (1,7,9),true,(100731/500000)⟩⟩, .regular ⟨.polynomial 50,[2, 334, 316],⟨areaIndex (0,2,4),true,(499781/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[27, 8, 308],⟨areaIndex (0,3,5),true,(184103/500000)⟩⟩, .regular ⟨.polynomial 31,[335, 9, 7],⟨areaIndex (0,4,5),true,(321453/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(321453/1000000)⟩, ⟨areaIndex (0,3,5),true,(184103/500000)⟩, ⟨areaIndex (0,2,4),true,(499781/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(100731/500000)⟩, ⟨areaIndex (0,7,9),true,(43289/200000)⟩, ⟨areaIndex (0,2,7),true,(313781/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(62197/500000)⟩, ⟨areaIndex (0,5,7),false,(172917/250000)⟩, ⟨areaIndex (4,5,8),true,(135449/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(155029/250000)⟩, ⟨areaIndex (0,5,8),true,(23251/250000)⟩, ⟨areaIndex (0,7,8),true,(2107/20000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 51,[337, 4, 306],⟨areaIndex (0,4,9),true,(80489/200000)⟩⟩, .regular ⟨.polynomial 32,[11, 12, 305],⟨areaIndex (0,5,7),true,(145677/500000)⟩⟩,
   .regular ⟨.polynomial 34,[329, 5, 308],⟨areaIndex (1,4,9),true,(193731/500000)⟩⟩, .regular ⟨.polynomial 35,[327, 16, 307],⟨areaIndex (1,5,7),true,(19379/62500)⟩⟩,
   .regular ⟨.polynomial 2,[318, 315, 10],⟨areaIndex (3,4,5),true,(155197/500000)⟩⟩, .regular ⟨.polynomial 4,[355, 325, 21, 25, 303],⟨areaIndex (1,2,5),true,(54037/250000)⟩⟩,
   .regular ⟨.polynomial 36,[26, 327, 338, 40, 257],⟨areaIndex (1,2,3),true,(78743/500000)⟩⟩, .regular ⟨.polynomial 37,[1, 43, 339, 327, 295],⟨areaIndex (2,5,9),true,(115453/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[42, 0, 329, 328, 23],⟨areaIndex (2,4,9),true,(11491/100000)⟩⟩, .regular ⟨.polynomial 39,[352, 321, 32, 330, 254],⟨areaIndex (0,3,9),true,(178871/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[332, 322, 331, 5, 255],⟨areaIndex (3,5,9),true,(44671/200000)⟩⟩, .regular ⟨.polynomial 41,[331, 323, 2, 6, 261],⟨areaIndex (2,3,4),true,(63673/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(63673/500000)⟩, ⟨areaIndex (3,5,9),true,(44671/200000)⟩, ⟨areaIndex (0,3,9),true,(178871/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(11491/100000)⟩, ⟨areaIndex (2,5,9),true,(115453/1000000)⟩, ⟨areaIndex (1,2,3),true,(78743/500000)⟩,
   ⟨areaIndex (1,2,5),true,(54037/250000)⟩, ⟨areaIndex (3,4,5),true,(155197/500000)⟩, ⟨areaIndex (1,5,7),true,(19379/62500)⟩,
   ⟨areaIndex (1,4,9),true,(193731/500000)⟩, ⟨areaIndex (0,5,7),true,(145677/500000)⟩, ⟨areaIndex (0,4,9),true,(80489/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 56,[28, 322, 13, 328, 27],⟨areaIndex (0,5,8),true,(18601/200000)⟩⟩, .regular ⟨.polynomial 42,[333, 323, 329, 8, 28],⟨areaIndex (4,5,8),true,(2709/20000)⟩⟩,
   .regular ⟨.polynomial 53,[346, 326, 11, 335, 265],⟨areaIndex (1,3,9),true,(73011/500000)⟩⟩, .regular ⟨.polynomial 44,[335, 359, 15, 347, 31, 12, 313],⟨areaIndex (1,5,9),true,(62223/250000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 335, 327, 18, 14, 4, 30],⟨areaIndex (0,3,7),true,(135019/1000000)⟩⟩, .regular ⟨.polynomial 12,[40, 333, 330, 33, 353, 339, 31],⟨areaIndex (0,3,8),true,(9111/50000)⟩⟩,
   .regular ⟨.polynomial 13,[38, 329, 337, 348, 345, 340, 294],⟨areaIndex (1,2,7),true,(102421/500000)⟩⟩, .regular ⟨.polynomial 15,[338, 329, 326, 341, 38, 330, 295],⟨areaIndex (2,7,8),true,(33901/250000)⟩⟩,
   .regular ⟨.polynomial 57,[369, 6, 350, 356, 367, 333, 314],⟨areaIndex (1,4,8),true,(20117/200000)⟩⟩, .regular ⟨.polynomial 46,[37, 38, 13, 357, 362, 7, 30],⟨areaIndex (0,5,9),true,(188159/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[352, 328, 333, 19, 18, 334, 272],⟨areaIndex (1,3,7),true,(135881/1000000)⟩⟩, .regular ⟨.polynomial 47,[335, 3, 14, 332, 344, 330, 268],⟨areaIndex (7,8,9),true,(104401/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(104401/1000000)⟩, ⟨areaIndex (1,3,7),true,(135881/1000000)⟩, ⟨areaIndex (0,5,9),true,(188159/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(20117/200000)⟩, ⟨areaIndex (2,7,8),true,(33901/250000)⟩, ⟨areaIndex (1,2,7),true,(102421/500000)⟩,
   ⟨areaIndex (0,3,8),true,(9111/50000)⟩, ⟨areaIndex (0,3,7),true,(135019/1000000)⟩, ⟨areaIndex (1,5,9),true,(62223/250000)⟩,
   ⟨areaIndex (1,3,9),true,(73011/500000)⟩, ⟨areaIndex (4,5,8),true,(2709/20000)⟩, ⟨areaIndex (0,5,8),true,(18601/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 16,[7, 361, 338],⟨areaIndex (0,3,4),true,(321019/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 12, 335],⟨areaIndex (0,3,5),true,(14729/40000)⟩⟩,
   .regular ⟨.polynomial 18,[362, 13, 12],⟨areaIndex (0,4,5),true,(64291/200000)⟩⟩, .regular ⟨.polynomial 19,[8, 354, 346],⟨areaIndex (1,2,4),true,(195421/500000)⟩⟩,
   .regular ⟨.polynomial 22,[347, 8, 335],⟨areaIndex (2,4,8),true,(80401/250000)⟩⟩, .regular ⟨.polynomial 54,[345, 9, 333],⟨areaIndex (2,5,7),true,(80401/250000)⟩⟩,
   .regular ⟨.polynomial 49,[337, 336, 6],⟨areaIndex (4,8,9),true,(290401/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(64291/200000)⟩⟩,
   .regular ⟨.polynomial 29,[27],⟨areaIndex (2,3,5),false,(344803/500000)⟩⟩, .regular ⟨.polynomial 30,[21],⟨areaIndex (2,4,5),false,(436327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[326, 20, 21, 370, 80, 361, 30],⟨areaIndex (1,7,8),true,(24813/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[327, 21, 22, 371, 378, 23, 357],⟨areaIndex (2,3,8),true,(187573/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(187573/1000000)⟩, ⟨areaIndex (1,7,8),true,(24813/200000)⟩, ⟨areaIndex (2,4,5),false,(436327/500000)⟩,
   ⟨areaIndex (2,3,5),false,(344803/500000)⟩, ⟨areaIndex (0,2,5),true,(64291/200000)⟩, ⟨areaIndex (4,8,9),true,(290401/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(80401/250000)⟩, ⟨areaIndex (2,4,8),true,(80401/250000)⟩, ⟨areaIndex (1,2,4),true,(195421/500000)⟩,
   ⟨areaIndex (0,4,5),true,(64291/200000)⟩, ⟨areaIndex (0,3,5),true,(14729/40000)⟩, ⟨areaIndex (0,3,4),true,(321019/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,1,3, true⟩,[324, 355, 363, 17, 29, 321],⟨areaIndex (1,3,7),false,(536429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[325, 356, 364, 18, 31, 3],⟨areaIndex (2,5,7),false,(637019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[323, 352, 365, 15, 92, 20, 374],⟨areaIndex (0,7,8),true,(13169/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[6, 349, 355, 3, 7, 13],⟨areaIndex (0,5,8),true,(93009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 350, 356, 4, 28, 6],⟨areaIndex (2,4,8),false,(620109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[8, 351, 357, 5, 286, 317],⟨areaIndex (3,4,8),false,(115383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[9, 352, 358, 6, 362, 37],⟨areaIndex (4,5,8),true,(33863/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[10, 353, 359, 7, 362, 357, 316],⟨areaIndex (4,7,8),false,(259349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[11, 354, 360, 8, 295, 356, 294],⟨areaIndex (4,8,9),false,(301693/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 51, 15, 364, 366, 357, 34],⟨areaIndex (3,7,9),true,(26723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[5, 353, 26, 365, 366, 3],⟨areaIndex (4,5,7),true,(24879/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[9, 351, 27, 363, 344, 288],⟨areaIndex (0,2,8),false,(322041/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(322041/500000)⟩, ⟨areaIndex (4,5,7),true,(24879/200000)⟩, ⟨areaIndex (3,7,9),true,(26723/250000)⟩,
   ⟨areaIndex (4,8,9),false,(301693/500000)⟩, ⟨areaIndex (4,7,8),false,(259349/1000000)⟩, ⟨areaIndex (4,5,8),true,(33863/250000)⟩,
   ⟨areaIndex (3,4,8),false,(115383/250000)⟩, ⟨areaIndex (2,4,8),false,(620109/1000000)⟩, ⟨areaIndex (0,5,8),true,(93009/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(13169/125000)⟩, ⟨areaIndex (2,5,7),false,(637019/1000000)⟩, ⟨areaIndex (1,3,7),false,(536429/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[324, 1, 359, 362, 391, 50, 16],⟨areaIndex (0,2,7),true,(39223/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[325, 2, 360, 363, 39, 48, 27],⟨areaIndex (0,7,9),true,(108251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[326, 3, 361, 364, 35, 47, 34],⟨areaIndex (1,7,9),true,(201663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,4, false⟩,[9, 358, 360, 365, 346, 387],⟨areaIndex (0,4,7),false,(83707/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[10, 359, 361, 366, 10],⟨areaIndex (3,4,7),false,(68883/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,5, false⟩,[11, 360, 362, 367, 329, 363],⟨areaIndex (3,5,7),false,(324821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,8, false⟩,[12, 361, 363, 368, 12],⟨areaIndex (3,7,8),false,(68883/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,9, false⟩,[13, 362, 364, 369, 367, 10],⟨areaIndex (4,7,9),false,(341479/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 393, 375],⟨areaIndex (0,2,4),true,(62473/125000)⟩⟩, .regular ⟨.polynomial 55,[39, 17, 367],⟨areaIndex (0,3,5),true,(368229/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[394, 18, 15],⟨areaIndex (0,4,5),true,(321461/1000000)⟩⟩, .regular ⟨.polynomial 51,[396, 9, 365],⟨areaIndex (0,4,9),true,(201251/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(201251/500000)⟩, ⟨areaIndex (0,4,5),true,(321461/1000000)⟩, ⟨areaIndex (0,3,5),true,(368229/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(62473/125000)⟩, ⟨areaIndex (4,7,9),false,(341479/1000000)⟩, ⟨areaIndex (3,7,8),false,(68883/250000)⟩,
   ⟨areaIndex (3,5,7),false,(324821/1000000)⟩, ⟨areaIndex (3,4,7),false,(68883/250000)⟩, ⟨areaIndex (0,4,7),false,(83707/200000)⟩,
   ⟨areaIndex (1,7,9),true,(201663/1000000)⟩, ⟨areaIndex (0,7,9),true,(108251/500000)⟩, ⟨areaIndex (0,2,7),true,(39223/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 32,[20, 21, 364],⟨areaIndex (0,5,7),true,(291361/1000000)⟩⟩, .regular ⟨.polynomial 58,[40, 385, 18],⟨areaIndex (1,4,5),true,(329037/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[389, 11, 368],⟨areaIndex (1,4,9),true,(387663/1000000)⟩⟩, .regular ⟨.polynomial 35,[387, 28, 367],⟨areaIndex (1,5,7),true,(62013/200000)⟩⟩,
   .regular ⟨.polynomial 2,[378, 375, 17],⟨areaIndex (3,4,5),true,(62079/200000)⟩⟩, .regular ⟨.polynomial 4,[415, 385, 33, 37, 363],⟨areaIndex (1,2,5),true,(216153/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 57, 398, 386, 354],⟨areaIndex (2,5,9),true,(115457/1000000)⟩⟩, .regular ⟨.polynomial 38,[55, 0, 388, 387, 34],⟨areaIndex (2,4,9),true,(114913/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[411, 380, 43, 389, 313],⟨areaIndex (0,3,9),true,(1431/8000)⟩⟩, .regular ⟨.polynomial 59,[33, 381, 390, 382, 314],⟨areaIndex (3,8,9),true,(141801/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[390, 382, 2, 5, 320],⟨areaIndex (2,3,4),true,(127347/1000000)⟩⟩, .regular ⟨.polynomial 56,[39, 381, 13, 387, 38],⟨areaIndex (0,5,8),true,(9301/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(9301/100000)⟩, ⟨areaIndex (2,3,4),true,(127347/1000000)⟩, ⟨areaIndex (3,8,9),true,(141801/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(1431/8000)⟩, ⟨areaIndex (2,4,9),true,(114913/1000000)⟩, ⟨areaIndex (2,5,9),true,(115457/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(216153/1000000)⟩, ⟨areaIndex (3,4,5),true,(62079/200000)⟩, ⟨areaIndex (1,5,7),true,(62013/200000)⟩,
   ⟨areaIndex (1,4,9),true,(387663/1000000)⟩, ⟨areaIndex (1,4,5),true,(329037/1000000)⟩, ⟨areaIndex (0,5,7),true,(291361/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 53,[404, 384, 9, 393, 323],⟨areaIndex (1,3,9),true,(146083/1000000)⟩⟩, .regular ⟨.polynomial 44,[393, 417, 14, 405, 41, 10, 371],⟨areaIndex (1,5,9),true,(248971/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 393, 385, 17, 13, 3, 40],⟨areaIndex (0,3,7),true,(135023/1000000)⟩⟩, .regular ⟨.polynomial 12,[50, 391, 388, 43, 411, 397, 41],⟨areaIndex (0,3,8),true,(91113/500000)⟩⟩,
   .regular ⟨.polynomial 13,[48, 387, 395, 406, 403, 398, 352],⟨areaIndex (1,2,7),true,(204843/1000000)⟩⟩, .regular ⟨.polynomial 60,[397, 31, 10, 391, 9, 388, 327],⟨areaIndex (2,3,7),true,(60749/500000)⟩⟩,
   .regular ⟨.polynomial 46,[46, 47, 11, 414, 419, 35, 37],⟨areaIndex (0,5,9),true,(188169/1000000)⟩⟩, .regular ⟨.polynomial 52,[409, 385, 390, 16, 15, 391, 329],⟨areaIndex (1,3,7),true,(4247/31250)⟩⟩,
   .regular ⟨.polynomial 61,[392, 50, 12, 391, 401, 33, 325],⟨areaIndex (5,7,9),true,(170473/1000000)⟩⟩, .regular ⟨.polynomial 47,[393, 61, 13, 390, 402, 388, 326],⟨areaIndex (7,8,9),true,(52201/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 419, 396],⟨areaIndex (0,3,4),true,(321023/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 11, 393],⟨areaIndex (0,3,5),true,(92059/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(92059/250000)⟩, ⟨areaIndex (0,3,4),true,(321023/1000000)⟩, ⟨areaIndex (7,8,9),true,(52201/500000)⟩,
   ⟨areaIndex (5,7,9),true,(170473/1000000)⟩, ⟨areaIndex (1,3,7),true,(4247/31250)⟩, ⟨areaIndex (0,5,9),true,(188169/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(60749/500000)⟩, ⟨areaIndex (1,2,7),true,(204843/1000000)⟩, ⟨areaIndex (0,3,8),true,(91113/500000)⟩,
   ⟨areaIndex (0,3,7),true,(135023/1000000)⟩, ⟨areaIndex (1,5,9),true,(248971/1000000)⟩, ⟨areaIndex (1,3,9),true,(146083/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 18,[420, 12, 41],⟨areaIndex (0,4,5),true,(160731/500000)⟩⟩, .regular ⟨.polynomial 19,[8, 412, 404],⟨areaIndex (1,2,4),true,(390843/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[393, 392, 4],⟨areaIndex (4,8,9),true,(145201/500000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (0,2,5),true,(160731/500000)⟩⟩,
   .regular ⟨.polynomial 29,[23],⟨areaIndex (2,3,5),false,(137921/200000)⟩⟩, .regular ⟨.polynomial 30,[18],⟨areaIndex (2,4,5),false,(872653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[382, 47, 18, 426, 433, 19, 412],⟨areaIndex (2,3,8),true,(93787/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[383, 48, 19, 427, 432, 23, 24],⟨areaIndex (2,8,9),true,(9833/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[377, 406, 419, 12, 146, 16, 428],⟨areaIndex (0,7,8),true,(105353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[4, 403, 409, 2, 5, 9],⟨areaIndex (0,5,8),true,(23253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 404, 410, 3, 23, 4],⟨areaIndex (2,4,8),false,(155027/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[5, 52, 411, 66, 392, 387],⟨areaIndex (0,5,8),false,(244431/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(244431/500000)⟩, ⟨areaIndex (2,4,8),false,(155027/250000)⟩, ⟨areaIndex (0,5,8),true,(23253/250000)⟩,
   ⟨areaIndex (0,7,8),true,(105353/1000000)⟩, ⟨areaIndex (2,8,9),true,(9833/100000)⟩, ⟨areaIndex (2,3,8),true,(93787/500000)⟩,
   ⟨areaIndex (2,4,5),false,(872653/1000000)⟩, ⟨areaIndex (2,3,5),false,(137921/200000)⟩, ⟨areaIndex (0,2,5),true,(160731/500000)⟩,
   ⟨areaIndex (4,8,9),true,(145201/500000)⟩, ⟨areaIndex (1,2,4),true,(390843/1000000)⟩, ⟨areaIndex (0,4,5),true,(160731/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[1, 403, 76, 415, 416, 53],⟨areaIndex (4,5,7),true,(31099/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,8,9, true⟩,[2, 404, 77, 416, 5, 52],⟨areaIndex (7,8,9),false,(81531/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[374, 1, 409, 412, 441, 41, 10],⟨areaIndex (0,2,7),true,(62757/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[375, 2, 410, 413, 30, 39, 20],⟨areaIndex (0,7,9),true,(43303/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[376, 3, 411, 414, 27, 37, 26],⟨areaIndex (1,7,9),true,(807/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[377, 4, 412, 415, 422, 33, 34],⟨areaIndex (2,7,9),true,(10017/100000)⟩⟩,
   .regular ⟨.polynomial 62,[12, 409],⟨areaIndex (5,7,8),false,(272803/1000000)⟩⟩, .regular ⟨.polynomial 50,[4, 440, 422],⟨areaIndex (0,2,4),true,(99957/200000)⟩⟩,
   .regular ⟨.polynomial 55,[28, 10, 414],⟨areaIndex (0,3,5),true,(184119/500000)⟩⟩, .regular ⟨.polynomial 31,[441, 11, 62],⟨areaIndex (0,4,5),true,(40183/125000)⟩⟩,
   .regular ⟨.polynomial 51,[443, 6, 412],⟨areaIndex (0,4,9),true,(80503/200000)⟩⟩, .regular ⟨.polynomial 32,[13, 14, 411],⟨areaIndex (0,5,7),true,(58273/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(58273/200000)⟩, ⟨areaIndex (0,4,9),true,(80503/200000)⟩, ⟨areaIndex (0,4,5),true,(40183/125000)⟩,
   ⟨areaIndex (0,3,5),true,(184119/500000)⟩, ⟨areaIndex (0,2,4),true,(99957/200000)⟩, ⟨areaIndex (5,7,8),false,(272803/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(10017/100000)⟩, ⟨areaIndex (1,7,9),true,(807/4000)⟩, ⟨areaIndex (0,7,9),true,(43303/200000)⟩,
   ⟨areaIndex (0,2,7),true,(62757/200000)⟩, ⟨areaIndex (7,8,9),false,(81531/200000)⟩, ⟨areaIndex (4,5,7),true,(31099/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 34,[435, 7, 414],⟨areaIndex (1,4,9),true,(1551/4000)⟩⟩, .regular ⟨.polynomial 2,[423, 420, 12],⟨areaIndex (3,4,5),true,(77599/250000)⟩⟩,
   .regular ⟨.polynomial 63,[13, 416, 29],⟨areaIndex (4,5,9),true,(387869/1000000)⟩⟩, .regular ⟨.polynomial 4,[461, 431, 23, 25, 409],⟨areaIndex (1,2,5),true,(216157/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[26, 433, 444, 41, 363],⟨areaIndex (1,2,3),true,(157489/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 45, 445, 433, 401],⟨areaIndex (2,5,9),true,(57729/500000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 365, 43, 0, 434],⟨areaIndex (2,3,9),false,(70719/250000)⟩⟩, .regular ⟨.polynomial 39,[458, 427, 32, 436, 360],⟨areaIndex (0,3,9),true,(178877/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[361, 366, 48, 6, 436],⟨areaIndex (3,4,9),false,(18473/62500)⟩⟩, .regular ⟨.polynomial 53,[449, 429, 8, 438, 368],⟨areaIndex (1,3,9),true,(14611/100000)⟩⟩,
   .regular ⟨.polynomial 44,[438, 462, 12, 450, 30, 9, 416],⟨areaIndex (1,5,9),true,(124503/500000)⟩⟩, .regular ⟨.polynomial 11,[14, 438, 430, 15, 11, 48, 29],⟨areaIndex (0,3,7),true,(5401/40000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(5401/40000)⟩, ⟨areaIndex (1,5,9),true,(124503/500000)⟩, ⟨areaIndex (1,3,9),true,(14611/100000)⟩,
   ⟨areaIndex (3,4,9),false,(18473/62500)⟩, ⟨areaIndex (0,3,9),true,(178877/1000000)⟩, ⟨areaIndex (2,3,9),false,(70719/250000)⟩,
   ⟨areaIndex (2,5,9),true,(57729/500000)⟩, ⟨areaIndex (1,2,3),true,(157489/1000000)⟩, ⟨areaIndex (1,2,5),true,(216157/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(387869/1000000)⟩, ⟨areaIndex (3,4,5),true,(77599/250000)⟩, ⟨areaIndex (1,4,9),true,(1551/4000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 12,[37, 436, 433, 32, 456, 442, 30],⟨areaIndex (0,3,8),true,(182229/1000000)⟩⟩, .regular ⟨.polynomial 46,[33, 34, 7, 457, 462, 78, 26],⟨areaIndex (0,5,9),true,(188173/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[452, 428, 433, 13, 58, 434, 372],⟨areaIndex (1,3,7),true,(27183/200000)⟩⟩, .regular ⟨.polynomial 16,[3, 460, 437],⟨areaIndex (0,3,4),true,(12841/40000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 30, 434],⟨areaIndex (0,3,5),true,(368241/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 452, 439],⟨areaIndex (1,3,4),true,(64383/200000)⟩⟩,
   .regular ⟨.polynomial 64,[15],⟨areaIndex (2,5,9),false,(612131/1000000)⟩⟩, .regular ⟨.polynomial 26,[17],⟨areaIndex (3,5,9),false,(142377/250000)⟩⟩,
   .support 65 ⟨areaIndex (1,2,4), areaIndex (2,4,8), areaIndex (1,2,8), (1023/1000)⟩ [42, 33] ⟨areaIndex (1,2,8),true,(153927/1000000)⟩, .regular ⟨.polynomial 28,[23],⟨areaIndex (0,2,5),true,(40183/125000)⟩⟩,
   .regular ⟨.polynomial 29,[20],⟨areaIndex (2,3,5),false,(172401/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[138, 435, 38, 37, 478, 368],⟨areaIndex (1,5,8),false,(33161/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(33161/62500)⟩, ⟨areaIndex (2,3,5),false,(172401/250000)⟩, ⟨areaIndex (0,2,5),true,(40183/125000)⟩,
   ⟨areaIndex (1,2,8),true,(153927/1000000)⟩, ⟨areaIndex (3,5,9),false,(142377/250000)⟩, ⟨areaIndex (2,5,9),false,(612131/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(64383/200000)⟩, ⟨areaIndex (0,3,5),true,(368241/1000000)⟩, ⟨areaIndex (0,3,4),true,(12841/40000)⟩,
   ⟨areaIndex (1,3,7),true,(27183/200000)⟩, ⟨areaIndex (0,5,9),true,(188173/1000000)⟩, ⟨areaIndex (0,3,8),true,(182229/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[420, 451, 459, 55, 20, 42],⟨areaIndex (2,5,7),false,(637017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[2, 443, 449, 42, 476, 427],⟨areaIndex (0,3,8),false,(18953/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, true⟩,[3, 444, 450, 43, 30, 10, 426],⟨areaIndex (0,4,8),false,(113667/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[4, 445, 451, 44, 5, 10],⟨areaIndex (0,5,8),true,(93013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[5, 446, 452, 45, 23, 420],⟨areaIndex (1,3,8),false,(700817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[6, 447, 453, 46, 51, 11, 419],⟨areaIndex (1,4,8),false,(109281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 448, 454, 47, 7],⟨areaIndex (2,3,8),false,(125901/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[8, 449, 455, 48, 24, 11],⟨areaIndex (3,8,9),false,(454049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[50, 97, 456, 111, 9, 30],⟨areaIndex (3,5,8),false,(328889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,7, true⟩,[8, 445, 121, 457, 64, 378],⟨areaIndex (1,7,8),false,(509207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[418, 45, 453, 456, 485, 38, 12],⟨areaIndex (0,2,7),true,(156893/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[419, 46, 454, 457, 27, 36, 21],⟨areaIndex (0,7,9),true,(216519/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(216519/1000000)⟩, ⟨areaIndex (0,2,7),true,(156893/500000)⟩, ⟨areaIndex (1,7,8),false,(509207/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(328889/1000000)⟩, ⟨areaIndex (3,8,9),false,(454049/1000000)⟩, ⟨areaIndex (2,3,8),false,(125901/250000)⟩,
   ⟨areaIndex (1,4,8),false,(109281/200000)⟩, ⟨areaIndex (1,3,8),false,(700817/1000000)⟩, ⟨areaIndex (0,5,8),true,(93013/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(113667/250000)⟩, ⟨areaIndex (0,3,8),false,(18953/31250)⟩, ⟨areaIndex (2,5,7),false,(637017/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[420, 47, 455, 458, 26, 35, 25],⟨areaIndex (1,7,9),true,(50447/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,3, true⟩,[103, 452, 454, 459, 390, 6],⟨areaIndex (2,3,7),false,(362309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, false⟩,[104, 453, 455, 460, 29, 6],⟨areaIndex (3,7,9),false,(330623/1000000)⟩⟩, .regular ⟨.polynomial 50,[4, 484, 466],⟨areaIndex (0,2,4),true,(249893/500000)⟩⟩,
   .regular ⟨.polynomial 55,[27, 12, 458],⟨areaIndex (0,3,5),true,(184121/500000)⟩⟩, .regular ⟨.polynomial 31,[485, 13, 106],⟨areaIndex (0,4,5),true,(64293/200000)⟩⟩,
   .regular ⟨.polynomial 51,[487, 6, 456],⟨areaIndex (0,4,9),true,(402519/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 58, 455],⟨areaIndex (0,5,7),true,(145683/500000)⟩⟩,
   .regular ⟨.polynomial 34,[479, 7, 458],⟨areaIndex (1,4,9),true,(96947/250000)⟩⟩, .regular ⟨.polynomial 4,[503, 473, 23, 67, 451],⟨areaIndex (1,2,5),true,(108079/500000)⟩⟩,
   .regular ⟨.polynomial 66,[452, 23, 24, 83, 474],⟨areaIndex (0,2,3),false,(815277/1000000)⟩⟩, .regular ⟨.polynomial 67,[7, 471, 25, 126, 65],⟨areaIndex (0,2,8),true,(85867/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(85867/500000)⟩, ⟨areaIndex (0,2,3),false,(815277/1000000)⟩, ⟨areaIndex (1,2,5),true,(108079/500000)⟩,
   ⟨areaIndex (1,4,9),true,(96947/250000)⟩, ⟨areaIndex (0,5,7),true,(145683/500000)⟩, ⟨areaIndex (0,4,9),true,(402519/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(64293/200000)⟩, ⟨areaIndex (0,3,5),true,(184121/500000)⟩, ⟨areaIndex (0,2,4),true,(249893/500000)⟩,
   ⟨areaIndex (3,7,9),false,(330623/1000000)⟩, ⟨areaIndex (2,3,7),false,(362309/1000000)⟩, ⟨areaIndex (1,7,9),true,(50447/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 38,[85, 42, 477, 476, 25],⟨areaIndex (2,4,9),true,(57457/500000)⟩⟩, .regular ⟨.polynomial 41,[477, 469, 0, 47, 407],⟨areaIndex (2,3,4),true,(31837/250000)⟩⟩,
   .regular ⟨.polynomial 53,[490, 470, 5, 479, 409],⟨areaIndex (1,3,9),true,(146121/1000000)⟩⟩, .regular ⟨.polynomial 44,[479, 503, 9, 491, 29, 6, 457],⟨areaIndex (1,5,9),true,(249021/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 479, 471, 12, 8, 2, 70],⟨areaIndex (0,3,7),true,(67513/500000)⟩⟩, .regular ⟨.polynomial 12,[37, 477, 474, 31, 497, 483, 71],⟨areaIndex (0,3,8),true,(18223/100000)⟩⟩,
   .regular ⟨.polynomial 68,[498, 48, 75, 32, 11, 478, 72],⟨areaIndex (0,8,9),true,(81089/500000)⟩⟩, .regular ⟨.polynomial 46,[33, 76, 49, 499, 504, 120, 68],⟨areaIndex (0,5,9),true,(94087/500000)⟩⟩,
   .regular ⟨.polynomial 52,[494, 470, 475, 11, 100, 476, 414],⟨areaIndex (1,3,7),true,(135919/1000000)⟩⟩, .regular ⟨.polynomial 16,[4, 502, 479],⟨areaIndex (0,3,4),true,(160513/500000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 30, 476],⟨areaIndex (0,3,5),true,(368243/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 494, 481],⟨areaIndex (1,3,4),true,(321919/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(321919/1000000)⟩, ⟨areaIndex (0,3,5),true,(368243/1000000)⟩, ⟨areaIndex (0,3,4),true,(160513/500000)⟩,
   ⟨areaIndex (1,3,7),true,(135919/1000000)⟩, ⟨areaIndex (0,5,9),true,(94087/500000)⟩, ⟨areaIndex (0,8,9),true,(81089/500000)⟩,
   ⟨areaIndex (0,3,8),true,(18223/100000)⟩, ⟨areaIndex (0,3,7),true,(67513/500000)⟩, ⟨areaIndex (1,5,9),true,(249021/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(146121/1000000)⟩, ⟨areaIndex (2,3,4),true,(31837/250000)⟩, ⟨areaIndex (2,4,9),true,(57457/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 69,[2],⟨areaIndex (0,1,3),false,(339487/500000)⟩⟩, .regular ⟨.polynomial 70,[1],⟨areaIndex (0,1,4),false,(678081/1000000)⟩⟩,
   .support 71 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [17, 125] ⟨areaIndex (1,8,9),true,(79531/500000)⟩, .regular ⟨.polynomial 28,[21],⟨areaIndex (0,2,5),true,(64293/200000)⟩⟩,
   .regular ⟨.polynomial 30,[14],⟨areaIndex (2,4,5),false,(218163/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[465, 130, 37, 509, 522, 5, 503],⟨areaIndex (1,3,8),true,(103999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,1, true⟩,[462, 493, 501, 97, 477, 4],⟨areaIndex (0,1,7),false,(574027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[463, 494, 502, 98, 21, 2],⟨areaIndex (2,5,7),false,(79627/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,5,9, true⟩,[464, 495, 503, 99, 16, 62, 426],⟨areaIndex (5,7,9),false,(138513/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[46, 487, 493, 86, 5, 10],⟨areaIndex (0,5,8),true,(46507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[47, 488, 494, 87, 20, 5],⟨areaIndex (2,4,8),false,(620107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[6, 82, 149, 498, 467, 117],⟨areaIndex (1,4,7),false,(14851/40000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(14851/40000)⟩, ⟨areaIndex (2,4,8),false,(620107/1000000)⟩, ⟨areaIndex (0,5,8),true,(46507/500000)⟩,
   ⟨areaIndex (5,7,9),false,(138513/250000)⟩, ⟨areaIndex (2,5,7),false,(79627/125000)⟩, ⟨areaIndex (0,1,7),false,(574027/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(103999/500000)⟩, ⟨areaIndex (2,4,5),false,(218163/250000)⟩, ⟨areaIndex (0,2,5),true,(64293/200000)⟩,
   ⟨areaIndex (1,8,9),true,(79531/500000)⟩, ⟨areaIndex (0,1,4),false,(678081/1000000)⟩, ⟨areaIndex (0,1,3),false,(339487/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[7, 137, 496, 151, 431, 53],⟨areaIndex (2,8,9),false,(121123/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[8, 138, 497, 152, 8],⟨areaIndex (4,5,8),false,(7157/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,8, false⟩,[3, 489, 162, 501, 3],⟨areaIndex (2,7,8),false,(434107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, true⟩,[4, 490, 163, 502, 434, 2],⟨areaIndex (2,7,9),false,(372799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,7, true⟩,[8, 488, 164, 500, 41, 191],⟨areaIndex (0,7,8),false,(4439/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[9, 489, 165, 501, 526, 475, 423],⟨areaIndex (0,8,9),false,(35187/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[10, 490, 166, 502, 473, 461],⟨areaIndex (1,2,8),false,(39623/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[11, 491, 167, 503, 11],⟨areaIndex (2,5,8),false,(102103/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[464, 91, 499, 502, 72, 37, 24],⟨areaIndex (0,7,9),true,(5413/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[465, 92, 500, 503, 30, 36, 29],⟨areaIndex (1,7,9),true,(50451/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,4, true⟩,[148, 497, 499, 504, 32, 11],⟨areaIndex (2,4,7),false,(17227/50000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(17227/50000)⟩, ⟨areaIndex (1,7,9),true,(50451/250000)⟩, ⟨areaIndex (0,7,9),true,(5413/25000)⟩,
   ⟨areaIndex (2,5,8),false,(102103/250000)⟩, ⟨areaIndex (1,2,8),false,(39623/62500)⟩, ⟨areaIndex (0,8,9),false,(35187/50000)⟩,
   ⟨areaIndex (0,7,8),false,(4439/10000)⟩, ⟨areaIndex (2,7,9),false,(372799/1000000)⟩, ⟨areaIndex (2,7,8),false,(434107/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(7157/15625)⟩, ⟨areaIndex (2,8,9),false,(121123/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(49000479103/100000000000)⟩, ⟨areaIndex (0,1,3),true,(30273574791/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(339487/500000)⟩, ⟨areaIndex (0,1,4),true,(4776580447/31250000000)⟩, ⟨areaIndex (0,1,4),false,(678081/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(13492970379/31250000000)⟩, ⟨areaIndex (0,1,7),true,(1519/12500)⟩,
   ⟨areaIndex (0,1,7),false,(574027/1000000)⟩, ⟨areaIndex (0,1,8),true,(100871/1000000)⟩, ⟨areaIndex (0,1,8),false,(460178280967/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(83443262963/125000000000)⟩, ⟨areaIndex (0,2,3),true,(33442567617/125000000000)⟩,
   ⟨areaIndex (0,2,3),false,(815277/1000000)⟩, ⟨areaIndex (0,2,4),true,(249893/500000)⟩, ⟨areaIndex (0,2,4),false,(879837/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(64293/200000)⟩, ⟨areaIndex (0,2,5),false,(24192877989/31250000000)⟩, ⟨areaIndex (0,2,7),true,(156893/500000)⟩,
   ⟨areaIndex (0,2,7),false,(65727/100000)⟩, ⟨areaIndex (0,2,8),true,(85867/500000)⟩, ⟨areaIndex (0,2,8),false,(322041/500000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(160513/500000)⟩,
   ⟨areaIndex (0,3,4),false,(91557432383/125000000000)⟩, ⟨areaIndex (0,3,5),true,(368243/1000000)⟩, ⟨areaIndex (0,3,5),false,(27497/31250)⟩,
   ⟨areaIndex (0,3,7),true,(67513/500000)⟩, ⟨areaIndex (0,3,7),false,(10123/20000)⟩, ⟨areaIndex (0,3,8),true,(18223/100000)⟩,
   ⟨areaIndex (0,3,8),false,(18953/31250)⟩, ⟨areaIndex (0,3,9),true,(178877/1000000)⟩, ⟨areaIndex (0,3,9),false,(773357/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(64293/200000)⟩, ⟨areaIndex (0,4,5),false,(24192877989/31250000000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),false,(83707/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(113667/250000)⟩,
   ⟨areaIndex (0,4,9),true,(402519/1000000)⟩, ⟨areaIndex (0,4,9),false,(27497/31250)⟩, ⟨areaIndex (0,5,7),true,(145683/500000)⟩,
   ⟨areaIndex (0,5,7),false,(172917/250000)⟩, ⟨areaIndex (0,5,8),true,(46507/500000)⟩, ⟨areaIndex (0,5,8),false,(244431/500000)⟩,
   ⟨areaIndex (0,5,9),true,(94087/500000)⟩, ⟨areaIndex (0,5,9),false,(27497/31250)⟩, ⟨areaIndex (0,7,8),true,(105353/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(4439/10000)⟩, ⟨areaIndex (0,7,9),true,(5413/25000)⟩, ⟨areaIndex (0,7,9),false,(646149/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(81089/500000)⟩, ⟨areaIndex (0,8,9),false,(35187/50000)⟩, ⟨areaIndex (1,2,3),true,(157489/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(345829746163/500000000000)⟩, ⟨areaIndex (1,2,4),true,(390843/1000000)⟩, ⟨areaIndex (1,2,4),false,(387071/500000)⟩,
   ⟨areaIndex (1,2,5),true,(108079/500000)⟩, ⟨areaIndex (1,2,5),false,(387071/500000)⟩, ⟨areaIndex (1,2,7),true,(204843/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(294071/500000)⟩, ⟨areaIndex (1,2,8),true,(153927/1000000)⟩, ⟨areaIndex (1,2,8),false,(39623/62500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(272280063027/500000000000)⟩, ⟨areaIndex (1,3,4),true,(321919/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(146195351743/200000000000)⟩, ⟨areaIndex (1,3,5),true,(226104672819/500000000000)⟩, ⟨areaIndex (1,3,5),false,(197747702967/200000000000)⟩,
   ⟨areaIndex (1,3,7),true,(135919/1000000)⟩, ⟨areaIndex (1,3,7),false,(536429/1000000)⟩, ⟨areaIndex (1,3,8),true,(103999/500000)⟩,
   ⟨areaIndex (1,3,8),false,(700817/1000000)⟩, ⟨areaIndex (1,3,9),true,(146121/1000000)⟩, ⟨areaIndex (1,3,9),false,(138323406377/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(329037/1000000)⟩, ⟨areaIndex (1,4,5),false,(879837/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),false,(14851/40000)⟩, ⟨areaIndex (1,4,8),true,(20117/200000)⟩, ⟨areaIndex (1,4,8),false,(109281/200000)⟩,
   ⟨areaIndex (1,4,9),true,(96947/250000)⟩, ⟨areaIndex (1,4,9),false,(26473419553/31250000000)⟩, ⟨areaIndex (1,5,7),true,(62013/200000)⟩,
   ⟨areaIndex (1,5,7),false,(761443/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),false,(33161/62500)⟩,
   ⟨areaIndex (1,5,9),true,(249021/1000000)⟩, ⟨areaIndex (1,5,9),false,(193730954743/200000000000)⟩, ⟨areaIndex (1,7,8),true,(24813/200000)⟩,
   ⟨areaIndex (1,7,8),false,(509207/1000000)⟩, ⟨areaIndex (1,7,9),true,(50451/250000)⟩, ⟨areaIndex (1,7,9),false,(158109/250000)⟩,
   ⟨areaIndex (1,8,9),true,(79531/500000)⟩, ⟨areaIndex (1,8,9),false,(378334645077/500000000000)⟩, ⟨areaIndex (2,3,4),true,(31837/250000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),true,(212258260029/500000000000)⟩, ⟨areaIndex (2,3,5),false,(172401/250000)⟩,
   ⟨areaIndex (2,3,7),true,(60749/500000)⟩, ⟨areaIndex (2,3,7),false,(362309/1000000)⟩, ⟨areaIndex (2,3,8),true,(93787/500000)⟩,
   ⟨areaIndex (2,3,8),false,(125901/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(70719/250000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,5),false,(218163/250000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(17227/50000)⟩, ⟨areaIndex (2,4,8),true,(80401/250000)⟩, ⟨areaIndex (2,4,8),false,(620107/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(57457/500000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(80401/250000)⟩,
   ⟨areaIndex (2,5,7),false,(79627/125000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(102103/250000)⟩,
   ⟨areaIndex (2,5,9),true,(57729/500000)⟩, ⟨areaIndex (2,5,9),false,(612131/1000000)⟩, ⟨areaIndex (2,7,8),true,(33901/250000)⟩,
   ⟨areaIndex (2,7,8),false,(434107/1000000)⟩, ⟨areaIndex (2,7,9),true,(10017/100000)⟩, ⟨areaIndex (2,7,9),false,(372799/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(9833/100000)⟩, ⟨areaIndex (2,8,9),false,(121123/250000)⟩, ⟨areaIndex (3,4,5),true,(77599/250000)⟩,
   ⟨areaIndex (3,4,5),false,(287741739971/500000000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(68883/250000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(115383/250000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(18473/62500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(324821/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(328889/1000000)⟩, ⟨areaIndex (3,5,9),true,(44671/200000)⟩,
   ⟨areaIndex (3,5,9),false,(142377/250000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(68883/250000)⟩,
   ⟨areaIndex (3,7,9),true,(26723/250000)⟩, ⟨areaIndex (3,7,9),false,(330623/1000000)⟩, ⟨areaIndex (3,8,9),true,(141801/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(454049/1000000)⟩, ⟨areaIndex (4,5,7),true,(31099/250000)⟩, ⟨areaIndex (4,5,7),false,(97371/250000)⟩,
   ⟨areaIndex (4,5,8),true,(33863/250000)⟩, ⟨areaIndex (4,5,8),false,(7157/15625)⟩, ⟨areaIndex (4,5,9),true,(387869/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(98363/125000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(259349/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(341479/1000000)⟩, ⟨areaIndex (4,8,9),true,(145201/500000)⟩,
   ⟨areaIndex (4,8,9),false,(301693/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(272803/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(170473/1000000)⟩, ⟨areaIndex (5,7,9),false,(138513/250000)⟩, ⟨areaIndex (7,8,9),true,(52201/500000)⟩,
   ⟨areaIndex (7,8,9),false,(81531/200000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmmStage1
