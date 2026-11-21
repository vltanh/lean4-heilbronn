module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmpmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((127249/1000000),(31437/50000)), ((106559/1000000),(76213/250000)), ((271589/500000),(418349/500000)), ((407899/500000),(907/1000)), ((29589/100000),(73611/100000)), ((407899/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((256981/500000),(839669/1000000)), ((295331/1000000),(583387/1000000)), ((127753/500000),(627891/1000000)), ((295499/1000000),(142111/200000)), ((827933/1000000),(1)), ((63683/500000),(213/1000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(4318522997/6250000000)⟩, ⟨areaIndex (3,8,9),false,(145108208799/250000000000)⟩, ⟨areaIndex (3,5,9),false,(795636231/1000000000)⟩,
   ⟨areaIndex (2,5,9),false,(286259457/500000000)⟩, ⟨areaIndex (2,3,5),false,(474742223/500000000)⟩, ⟨areaIndex (1,4,9),false,(434663333927/500000000000)⟩,
   ⟨areaIndex (1,4,7),false,(677194686439/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(348278490297/500000000000)⟩, ⟨areaIndex (1,2,3),false,(662236073/1000000000)⟩,
   ⟨areaIndex (0,5,9),false,(872751/1000000)⟩, ⟨areaIndex (0,4,9),false,(87271638087/100000000000)⟩, ⟨areaIndex (0,3,9),false,(389817/500000)⟩,
   ⟨areaIndex (0,3,7),false,(28352764797/50000000000)⟩, ⟨areaIndex (0,2,3),false,(21538989637/25000000000)⟩, ⟨areaIndex (0,1,3),false,(8919601469/12500000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(12327162057/100000000000)⟩, ⟨areaIndex (3,5,9),true,(301399/500000)⟩,
   ⟨areaIndex (3,4,9),true,(7953618211/50000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(407899/500000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(46555621347/100000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(130507425569/500000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(407899/500000)⟩, ⟨areaIndex (1,3,4),true,(151998497/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93529/500000)⟩,
   ⟨areaIndex (0,3,4),true,(832150157/5000000000)⟩, ⟨areaIndex (0,2,9),true,(12631996421/125000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(130651180419/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (4318522997/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (145108208799/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (795636231/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (286259457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (474742223/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (434663333927/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (677194686439/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (348278490297/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (662236073/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (872751/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (87271638087/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (389817/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (28352764797/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (21538989637/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (8919601469/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (12327162057/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (301399/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (7953618211/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (407899/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (46555621347/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (130507425569/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (407899/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (151998497/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (93529/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (832150157/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (12631996421/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (130651180419/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 2 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 4 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 4 0 7 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 9 0 3 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 9 1 2 3 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 0 1 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 0 2 3 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,3,5)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,3,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,5,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (3,7,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (4,5,7,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((436317/500000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,3) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,5,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 3 0 7 8 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 8 0 1 2 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,2,4,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,4,7) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (0,5,9) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (1,2,4) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,5,9) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,3,5,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 15],⟨areaIndex (1,7,8),false,(269477/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 35, 30],⟨areaIndex (3,5,7),false,(115497/200000)⟩⟩,
   .regular ⟨.polynomial 2,[24, 22, 19],⟨areaIndex (4,5,9),true,(309271/1000000)⟩⟩, .regular ⟨.polynomial 3,[66, 59, 63, 62, 17],⟨areaIndex (0,2,5),true,(114829/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 57, 66, 62, 17],⟨areaIndex (0,1,9),true,(53819/500000)⟩⟩, .regular ⟨.polynomial 5,[59, 52, 58, 53, 17],⟨areaIndex (0,8,9),true,(8067/62500)⟩⟩,
   .regular ⟨.polynomial 6,[69, 39, 65, 51, 14],⟨areaIndex (0,2,9),true,(110521/1000000)⟩⟩, .regular ⟨.polynomial 7,[66, 36, 3, 41, 11],⟨areaIndex (0,2,7),true,(107587/500000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 42, 63, 44, 21],⟨areaIndex (3,4,7),true,(54157/500000)⟩⟩, .regular ⟨.polynomial 9,[64, 42, 62, 43, 22],⟨areaIndex (3,7,9),true,(105029/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[71, 29, 61, 49, 15],⟨areaIndex (0,4,8),true,(58087/500000)⟩⟩, .regular ⟨.polynomial 11,[46, 27, 39, 34, 14],⟨areaIndex (3,5,8),true,(57609/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(57609/250000)⟩, ⟨areaIndex (0,4,8),true,(58087/500000)⟩, ⟨areaIndex (3,7,9),true,(105029/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(54157/500000)⟩, ⟨areaIndex (0,2,7),true,(107587/500000)⟩, ⟨areaIndex (0,2,9),true,(110521/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(8067/62500)⟩, ⟨areaIndex (0,1,9),true,(53819/500000)⟩, ⟨areaIndex (0,2,5),true,(114829/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(309271/1000000)⟩, ⟨areaIndex (3,5,7),false,(115497/200000)⟩, ⟨areaIndex (1,7,8),false,(269477/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 27, 6, 2, 13],⟨areaIndex (0,7,9),true,(134551/1000000)⟩⟩, .regular ⟨.polynomial 13,[51, 30, 50, 33, 13],⟨areaIndex (1,7,9),true,(15607/100000)⟩⟩,
   .regular ⟨.polynomial 14,[49, 62, 43, 68, 48, 63, 12],⟨areaIndex (0,2,8),true,(95643/500000)⟩⟩, .regular ⟨.polynomial 15,[32, 59, 35, 58, 12, 57, 22],⟨areaIndex (4,5,7),true,(477/2500)⟩⟩,
   .regular ⟨.polynomial 16,[64, 54, 31, 77, 3, 55, 22],⟨areaIndex (0,8,9),true,(8233/62500)⟩⟩, .regular ⟨.polynomial 17,[72, 33, 65, 40, 71, 34, 26],⟨areaIndex (3,7,8),true,(51937/500000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 35, 52, 55, 60, 45, 20],⟨areaIndex (1,2,7),true,(119641/1000000)⟩⟩, .regular ⟨.polynomial 19,[80, 34, 57, 67, 14, 40, 29],⟨areaIndex (1,7,8),true,(24837/250000)⟩⟩,
   .regular ⟨.polynomial 20,[79, 35, 53, 68, 13, 2, 31],⟨areaIndex (2,7,8),true,(108603/1000000)⟩⟩, .regular ⟨.polynomial 21,[35, 81, 64],⟨areaIndex (0,3,5),true,(195229/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[35, 7, 76],⟨areaIndex (2,3,8),false,(288637/500000)⟩⟩, .regular ⟨.polynomial 23,[77, 71, 5],⟨areaIndex (0,3,7),true,(144937/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(144937/500000)⟩, ⟨areaIndex (2,3,8),false,(288637/500000)⟩, ⟨areaIndex (0,3,5),true,(195229/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(108603/1000000)⟩, ⟨areaIndex (1,7,8),true,(24837/250000)⟩, ⟨areaIndex (1,2,7),true,(119641/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(51937/500000)⟩, ⟨areaIndex (0,8,9),true,(8233/62500)⟩, ⟨areaIndex (4,5,7),true,(477/2500)⟩,
   ⟨areaIndex (0,2,8),true,(95643/500000)⟩, ⟨areaIndex (1,7,9),true,(15607/100000)⟩, ⟨areaIndex (0,7,9),true,(134551/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[35, 11, 14],⟨areaIndex (0,3,7),false,(270027/500000)⟩⟩, .regular ⟨.polynomial 25,[14, 73, 46],⟨areaIndex (0,4,7),true,(151087/500000)⟩⟩,
   .regular ⟨.polynomial 26,[75, 9, 42],⟨areaIndex (0,5,9),true,(9929/31250)⟩⟩, .regular ⟨.polynomial 27,[8, 69, 61],⟨areaIndex (1,2,3),true,(305641/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[33, 14, 48],⟨areaIndex (1,4,7),false,(620257/1000000)⟩⟩, .regular ⟨.polynomial 29,[63, 61, 20],⟨areaIndex (2,3,4),true,(147157/500000)⟩⟩,
   .regular ⟨.polynomial 30,[64, 9, 12],⟨areaIndex (2,3,8),true,(305477/1000000)⟩⟩, .regular ⟨.polynomial 31,[59, 10, 49],⟨areaIndex (2,5,7),true,(294603/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 22, 47],⟨areaIndex (3,8,9),true,(301903/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 53, 50],⟨areaIndex (4,5,9),true,(471/1250)⟩⟩,
   .regular ⟨.polynomial 34,[59],⟨areaIndex (3,5,9),false,(389817/500000)⟩⟩, .support 35 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [8, 38] ⟨areaIndex (0,2,5),true,(17489/125000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(17489/125000)⟩, ⟨areaIndex (3,5,9),false,(389817/500000)⟩, ⟨areaIndex (4,5,9),true,(471/1250)⟩,
   ⟨areaIndex (3,8,9),true,(301903/1000000)⟩, ⟨areaIndex (2,5,7),true,(294603/1000000)⟩, ⟨areaIndex (2,3,8),true,(305477/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(147157/500000)⟩, ⟨areaIndex (1,4,7),false,(620257/1000000)⟩, ⟨areaIndex (1,2,3),true,(305641/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(9929/31250)⟩, ⟨areaIndex (0,4,7),true,(151087/500000)⟩, ⟨areaIndex (0,3,7),false,(270027/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[8],⟨areaIndex (1,2,5),true,(305641/1000000)⟩⟩, .regular ⟨.polynomial 37,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[51, 72, 14, 30, 95, 8],⟨areaIndex (3,4,7),true,(116987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[52, 73, 15, 31, 17, 74],⟨areaIndex (3,5,7),true,(295551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[53, 74, 16, 32, 93, 73],⟨areaIndex (3,7,9),true,(106203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[16, 23, 89, 95, 94, 28],⟨areaIndex (0,8,9),true,(3567/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[53, 1, 29, 18, 53],⟨areaIndex (0,7,9),false,(383557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[54, 2, 30, 19, 95, 68, 9],⟨areaIndex (4,5,7),true,(198519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[55, 11, 2, 98, 55],⟨areaIndex (3,8,9),false,(271977/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[16, 66, 25, 84, 105, 97, 95],⟨areaIndex (0,5,8),true,(15111/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[17, 67, 26, 85, 91, 76, 72],⟨areaIndex (2,8,9),true,(15349/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[9, 7, 15, 81, 60, 25],⟨areaIndex (0,3,7),false,(236679/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(236679/500000)⟩, ⟨areaIndex (2,8,9),true,(15349/125000)⟩, ⟨areaIndex (0,5,8),true,(15111/125000)⟩,
   ⟨areaIndex (3,8,9),false,(271977/500000)⟩, ⟨areaIndex (4,5,7),true,(198519/1000000)⟩, ⟨areaIndex (0,7,9),false,(383557/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(3567/25000)⟩, ⟨areaIndex (3,7,9),true,(106203/1000000)⟩, ⟨areaIndex (3,5,7),true,(295551/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(116987/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(305641/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[10, 8, 16, 82, 10],⟨areaIndex (3,5,7),false,(519397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 37, 77, 18, 112, 111, 109],⟨areaIndex (0,1,8),true,(112071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[53, 66, 3, 78, 20, 75, 74],⟨areaIndex (3,4,8),true,(68217/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[16, 68, 10, 11, 23, 14, 96],⟨areaIndex (1,2,7),true,(147331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[7, 67, 11, 34, 105, 10],⟨areaIndex (0,7,9),true,(14651/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[53, 70, 73, 9, 93, 58],⟨areaIndex (1,4,7),false,(600183/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[102, 33],⟨areaIndex (0,2,3),true,(708453/1000000)⟩⟩, .regular ⟨.polynomial 0,[35, 70],⟨areaIndex (1,4,9),true,(349599/500000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 110, 97],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 105, 75],⟨areaIndex (0,5,7),true,(38361/125000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 100, 92],⟨areaIndex (1,2,3),true,(333331/1000000)⟩⟩, .regular ⟨.polynomial 42,[100, 98, 8],⟨areaIndex (1,3,4),true,(161217/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(161217/500000)⟩, ⟨areaIndex (1,2,3),true,(333331/1000000)⟩, ⟨areaIndex (0,5,7),true,(38361/125000)⟩,
   ⟨areaIndex (0,1,3),true,(298071/1000000)⟩, ⟨areaIndex (1,4,9),true,(349599/500000)⟩, ⟨areaIndex (0,2,3),true,(708453/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(600183/1000000)⟩, ⟨areaIndex (0,7,9),true,(14651/100000)⟩, ⟨areaIndex (1,2,7),true,(147331/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(68217/500000)⟩, ⟨areaIndex (0,1,8),true,(112071/1000000)⟩, ⟨areaIndex (3,5,7),false,(519397/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 43,[94, 92, 21],⟨areaIndex (2,3,4),true,(302987/1000000)⟩⟩, .regular ⟨.polynomial 2,[17, 81, 78],⟨areaIndex (4,5,9),true,(384519/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[125, 115, 5, 55, 75],⟨areaIndex (0,1,9),true,(113149/1000000)⟩⟩, .regular ⟨.polynomial 5,[117, 10, 116, 111, 15],⟨areaIndex (0,8,9),true,(165133/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[127, 97, 9, 109, 72],⟨areaIndex (0,2,9),true,(2251/20000)⟩⟩, .regular ⟨.polynomial 7,[10, 33, 29, 99, 27],⟨areaIndex (0,2,7),true,(122229/500000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 94, 29, 35, 28],⟨areaIndex (1,2,8),true,(68559/500000)⟩⟩, .regular ⟨.polynomial 8,[124, 101, 43, 6, 80],⟨areaIndex (3,4,7),true,(23981/200000)⟩⟩,
   .regular ⟨.polynomial 45,[42, 83, 116, 88, 25],⟨areaIndex (4,7,8),true,(11977/125000)⟩⟩, .regular ⟨.polynomial 14,[104, 117, 37, 123, 103, 23, 20],⟨areaIndex (0,2,8),true,(110233/500000)⟩⟩,
   .regular ⟨.polynomial 15,[87, 10, 90, 113, 8, 112, 77],⟨areaIndex (4,5,7),true,(50827/250000)⟩⟩, .regular ⟨.polynomial 46,[119, 104, 86, 16, 7, 105, 48],⟨areaIndex (0,7,9),true,(77859/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(77859/500000)⟩, ⟨areaIndex (4,5,7),true,(50827/250000)⟩, ⟨areaIndex (0,2,8),true,(110233/500000)⟩,
   ⟨areaIndex (4,7,8),true,(11977/125000)⟩, ⟨areaIndex (3,4,7),true,(23981/200000)⟩, ⟨areaIndex (1,2,8),true,(68559/500000)⟩,
   ⟨areaIndex (0,2,7),true,(122229/500000)⟩, ⟨areaIndex (0,2,9),true,(2251/20000)⟩, ⟨areaIndex (0,8,9),true,(165133/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(113149/1000000)⟩, ⟨areaIndex (4,5,9),true,(384519/1000000)⟩, ⟨areaIndex (2,3,4),true,(302987/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[48, 88, 120, 95, 126, 89, 81],⟨areaIndex (3,7,8),true,(13129/125000)⟩⟩, .regular ⟨.polynomial 47,[136, 91, 36, 121, 133, 52, 72],⟨areaIndex (0,2,5),true,(10941/62500)⟩⟩,
   .regular ⟨.polynomial 19,[135, 89, 18, 122, 11, 5, 84],⟨areaIndex (1,7,8),true,(50427/500000)⟩⟩, .regular ⟨.polynomial 20,[20, 90, 108, 123, 10, 2, 86],⟨areaIndex (2,7,8),true,(22153/200000)⟩⟩,
   .regular ⟨.polynomial 22,[89, 6, 130],⟨areaIndex (2,3,8),false,(274047/500000)⟩⟩, .regular ⟨.polynomial 23,[131, 125, 4],⟨areaIndex (0,3,7),true,(36379/125000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 117, 109],⟨areaIndex (1,2,4),true,(161559/500000)⟩⟩, .regular ⟨.polynomial 29,[113, 111, 11],⟨areaIndex (2,3,4),true,(61181/200000)⟩⟩,
   .regular ⟨.polynomial 30,[114, 4, 7],⟨areaIndex (2,3,8),true,(308797/1000000)⟩⟩, .regular ⟨.polynomial 31,[109, 5, 99],⟨areaIndex (2,5,7),true,(59353/200000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 41, 97],⟨areaIndex (3,8,9),true,(60847/200000)⟩⟩, .regular ⟨.polynomial 33,[12, 103, 100],⟨areaIndex (4,5,9),true,(97327/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(97327/250000)⟩, ⟨areaIndex (3,8,9),true,(60847/200000)⟩, ⟨areaIndex (2,5,7),true,(59353/200000)⟩,
   ⟨areaIndex (2,3,8),true,(308797/1000000)⟩, ⟨areaIndex (2,3,4),true,(61181/200000)⟩, ⟨areaIndex (1,2,4),true,(161559/500000)⟩,
   ⟨areaIndex (0,3,7),true,(36379/125000)⟩, ⟨areaIndex (2,3,8),false,(274047/500000)⟩, ⟨areaIndex (2,7,8),true,(22153/200000)⟩,
   ⟨areaIndex (1,7,8),true,(50427/500000)⟩, ⟨areaIndex (0,2,5),true,(10941/62500)⟩, ⟨areaIndex (3,7,8),true,(13129/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 36,[25],⟨areaIndex (1,2,5),true,(333331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[98, 119, 7, 19, 11, 47],⟨areaIndex (2,5,7),false,(241909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[99, 120, 8, 20, 143, 6],⟨areaIndex (3,4,7),true,(60649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[100, 121, 9, 21, 65, 122],⟨areaIndex (3,5,7),true,(296647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[101, 122, 10, 22, 141, 121],⟨areaIndex (3,7,9),true,(13291/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[41, 16, 137, 143, 142, 17],⟨areaIndex (0,8,9),true,(83471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[42, 17, 138, 144, 153, 31, 38],⟨areaIndex (1,2,8),true,(150891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[102, 2, 19, 13, 102],⟨areaIndex (0,7,9),false,(191137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[103, 3, 20, 14, 144, 117, 8],⟨areaIndex (4,5,7),true,(203609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[104, 10, 3, 147, 150, 144],⟨areaIndex (0,4,8),true,(59211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[105, 11, 4, 148, 105],⟨areaIndex (3,8,9),false,(129923/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[41, 26, 20, 134, 155, 147, 37],⟨areaIndex (0,5,8),true,(63071/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(63071/500000)⟩, ⟨areaIndex (3,8,9),false,(129923/250000)⟩, ⟨areaIndex (0,4,8),true,(59211/500000)⟩,
   ⟨areaIndex (4,5,7),true,(203609/1000000)⟩, ⟨areaIndex (0,7,9),false,(191137/500000)⟩, ⟨areaIndex (1,2,8),true,(150891/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(83471/500000)⟩, ⟨areaIndex (3,7,9),true,(13291/125000)⟩, ⟨areaIndex (3,5,7),true,(296647/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(60649/500000)⟩, ⟨areaIndex (2,5,7),false,(241909/500000)⟩, ⟨areaIndex (1,2,5),true,(333331/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[42, 27, 21, 135, 141, 126, 122],⟨areaIndex (2,8,9),true,(24851/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[59, 9, 15, 131, 110, 75],⟨areaIndex (0,3,7),false,(58913/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[60, 10, 16, 132, 60],⟨areaIndex (3,5,7),false,(103447/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[61, 87, 127, 18, 162, 42, 159],⟨areaIndex (0,1,8),true,(114027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[14, 118, 24, 128, 20, 125, 13],⟨areaIndex (3,4,8),true,(34841/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[6, 116, 12, 28, 154, 11],⟨areaIndex (0,7,9),true,(39587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[102, 119, 122, 9, 23, 17, 147],⟨areaIndex (1,2,7),true,(156319/1000000)⟩⟩, .regular ⟨.polynomial 38,[151, 27],⟨areaIndex (0,2,3),true,(142123/200000)⟩⟩,
   .regular ⟨.polynomial 0,[29, 119],⟨areaIndex (1,4,9),true,(21897/31250)⟩⟩, .regular ⟨.polynomial 39,[5, 159, 146],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 154, 37],⟨areaIndex (0,4,7),true,(153619/500000)⟩⟩, .regular ⟨.polynomial 40,[11, 155, 125],⟨areaIndex (0,5,7),true,(156071/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(156071/500000)⟩, ⟨areaIndex (0,4,7),true,(153619/500000)⟩, ⟨areaIndex (0,1,3),true,(300027/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(21897/31250)⟩, ⟨areaIndex (0,2,3),true,(142123/200000)⟩, ⟨areaIndex (1,2,7),true,(156319/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(39587/250000)⟩, ⟨areaIndex (3,4,8),true,(34841/250000)⟩, ⟨areaIndex (0,1,8),true,(114027/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(103447/200000)⟩, ⟨areaIndex (0,3,7),false,(58913/125000)⟩, ⟨areaIndex (2,8,9),true,(24851/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 50,[12, 18, 124],⟨areaIndex (0,5,9),true,(96521/250000)⟩⟩, .regular ⟨.polynomial 41,[6, 151, 143],⟨areaIndex (1,2,3),true,(342319/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 149, 141],⟨areaIndex (1,2,4),true,(336891/1000000)⟩⟩, .regular ⟨.polynomial 42,[152, 150, 10],⟨areaIndex (1,3,4),true,(81341/250000)⟩⟩,
   .regular ⟨.polynomial 43,[146, 144, 25],⟨areaIndex (2,3,4),true,(153649/500000)⟩⟩, .regular ⟨.polynomial 52,[141, 16, 129],⟨areaIndex (2,5,9),true,(62051/200000)⟩⟩,
   .regular ⟨.polynomial 2,[21, 134, 131],⟨areaIndex (4,5,9),true,(389609/1000000)⟩⟩, .regular ⟨.polynomial 4,[178, 168, 9, 50, 128],⟨areaIndex (0,1,9),true,(114107/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[170, 14, 169, 164, 18],⟨areaIndex (0,8,9),true,(168189/1000000)⟩⟩, .regular ⟨.polynomial 6,[180, 150, 13, 162, 125],⟨areaIndex (0,2,9),true,(56427/500000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 36, 44, 152, 80],⟨areaIndex (0,2,7),true,(125229/500000)⟩⟩, .regular ⟨.polynomial 8,[176, 153, 41, 6, 132],⟨areaIndex (3,4,7),true,(121769/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(121769/1000000)⟩, ⟨areaIndex (0,2,7),true,(125229/500000)⟩, ⟨areaIndex (0,2,9),true,(56427/500000)⟩,
   ⟨areaIndex (0,8,9),true,(168189/1000000)⟩, ⟨areaIndex (0,1,9),true,(114107/1000000)⟩, ⟨areaIndex (4,5,9),true,(389609/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(62051/200000)⟩, ⟨areaIndex (2,3,4),true,(153649/500000)⟩, ⟨areaIndex (1,3,4),true,(81341/250000)⟩,
   ⟨areaIndex (1,2,4),true,(336891/1000000)⟩, ⟨areaIndex (1,2,3),true,(342319/1000000)⟩, ⟨areaIndex (0,5,9),true,(96521/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[13, 135, 168, 140, 28],⟨areaIndex (4,7,8),true,(9737/100000)⟩⟩, .regular ⟨.polynomial 14,[156, 169, 39, 175, 155, 25, 22],⟨areaIndex (0,2,8),true,(222721/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[139, 10, 142, 165, 7, 164, 129],⟨areaIndex (4,5,7),true,(204379/1000000)⟩⟩, .regular ⟨.polynomial 46,[171, 156, 138, 19, 6, 157, 46],⟨areaIndex (0,7,9),true,(82447/500000)⟩⟩,
   .regular ⟨.polynomial 17,[46, 140, 172, 147, 178, 141, 133],⟨areaIndex (3,7,8),true,(26289/250000)⟩⟩, .regular ⟨.polynomial 47,[188, 143, 40, 173, 185, 49, 124],⟨areaIndex (0,2,5),true,(92679/500000)⟩⟩,
   .regular ⟨.polynomial 19,[187, 141, 21, 174, 10, 5, 136],⟨areaIndex (1,7,8),true,(101323/1000000)⟩⟩, .regular ⟨.polynomial 20,[23, 142, 160, 175, 9, 2, 138],⟨areaIndex (2,7,8),true,(55541/500000)⟩⟩,
   .regular ⟨.polynomial 22,[141, 6, 182],⟨areaIndex (2,3,8),false,(545839/1000000)⟩⟩, .regular ⟨.polynomial 53,[140, 20, 152],⟨areaIndex (0,3,5),true,(6539/31250)⟩⟩,
   .regular ⟨.polynomial 23,[184, 178, 5],⟨areaIndex (0,3,7),true,(72789/250000)⟩⟩, .regular ⟨.polynomial 25,[37, 179, 10],⟨areaIndex (0,4,7),true,(38599/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(38599/125000)⟩, ⟨areaIndex (0,3,7),true,(72789/250000)⟩, ⟨areaIndex (0,3,5),true,(6539/31250)⟩,
   ⟨areaIndex (2,3,8),false,(545839/1000000)⟩, ⟨areaIndex (2,7,8),true,(55541/500000)⟩, ⟨areaIndex (1,7,8),true,(101323/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(92679/500000)⟩, ⟨areaIndex (3,7,8),true,(26289/250000)⟩, ⟨areaIndex (0,7,9),true,(82447/500000)⟩,
   ⟨areaIndex (4,5,7),true,(204379/1000000)⟩, ⟨areaIndex (0,2,8),true,(222721/1000000)⟩, ⟨areaIndex (4,7,8),true,(9737/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[166, 164, 12],⟨areaIndex (2,3,4),true,(307769/1000000)⟩⟩, .regular ⟨.polynomial 30,[167, 5, 8],⟨areaIndex (2,3,8),true,(154619/500000)⟩⟩,
   .regular ⟨.polynomial 31,[162, 6, 152],⟨areaIndex (2,5,7),true,(148541/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 46, 150],⟨areaIndex (3,8,9),true,(76121/250000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 156, 153],⟨areaIndex (4,5,9),true,(390379/1000000)⟩⟩, .regular ⟨.polynomial 54,[23],⟨areaIndex (4,5,9),false,(137949/200000)⟩⟩,
   .regular ⟨.polynomial 36,[28],⟨areaIndex (1,2,5),true,(342319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[152, 173, 8, 20, 13, 101],⟨areaIndex (2,5,7),false,(19303/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[153, 174, 9, 21, 197, 7],⟨areaIndex (3,4,7),true,(30493/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[154, 175, 10, 22, 11, 176],⟨areaIndex (3,5,7),true,(149139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[155, 176, 11, 23, 195, 175],⟨areaIndex (3,7,9),true,(106341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[45, 18, 191, 197, 196, 19],⟨areaIndex (0,8,9),true,(169481/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(169481/1000000)⟩, ⟨areaIndex (3,7,9),true,(106341/1000000)⟩, ⟨areaIndex (3,5,7),true,(149139/500000)⟩,
   ⟨areaIndex (3,4,7),true,(30493/250000)⟩, ⟨areaIndex (2,5,7),false,(19303/40000)⟩, ⟨areaIndex (1,2,5),true,(342319/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(137949/200000)⟩, ⟨areaIndex (4,5,9),true,(390379/1000000)⟩, ⟨areaIndex (3,8,9),true,(76121/250000)⟩,
   ⟨areaIndex (2,5,7),true,(148541/500000)⟩, ⟨areaIndex (2,3,8),true,(154619/500000)⟩, ⟨areaIndex (2,3,4),true,(307769/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[46, 19, 192, 198, 207, 34, 41],⟨areaIndex (1,2,8),true,(154691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[156, 2, 21, 14, 156],⟨areaIndex (0,7,9),false,(382137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[157, 10, 2, 200, 203, 197],⟨areaIndex (0,4,8),true,(29741/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[157, 167, 23, 15, 208, 152],⟨areaIndex (1,4,7),false,(37407/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 27, 21, 187, 208, 200, 40],⟨areaIndex (0,5,8),true,(127051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[1, 28, 22, 188, 194, 179, 175],⟨areaIndex (2,8,9),true,(15561/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[112, 8, 15, 184, 163, 20],⟨areaIndex (0,3,7),false,(234783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[113, 9, 16, 185, 113],⟨areaIndex (3,5,7),false,(258459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[114, 140, 180, 18, 215, 46, 212],⟨areaIndex (0,1,8),true,(114227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 171, 25, 181, 20, 178, 12],⟨areaIndex (3,4,8),true,(34993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[16, 171, 174, 31, 43, 15, 199],⟨areaIndex (1,2,7),true,(319/2000)⟩⟩, .regular ⟨.polynomial 38,[203, 27],⟨areaIndex (0,2,3),true,(177733/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(177733/250000)⟩, ⟨areaIndex (1,2,7),true,(319/2000)⟩, ⟨areaIndex (3,4,8),true,(34993/250000)⟩,
   ⟨areaIndex (0,1,8),true,(114227/1000000)⟩, ⟨areaIndex (3,5,7),false,(258459/500000)⟩, ⟨areaIndex (0,3,7),false,(234783/500000)⟩,
   ⟨areaIndex (2,8,9),true,(15561/125000)⟩, ⟨areaIndex (0,5,8),true,(127051/1000000)⟩, ⟨areaIndex (1,4,7),false,(37407/62500)⟩,
   ⟨areaIndex (0,4,8),true,(29741/250000)⟩, ⟨areaIndex (0,7,9),false,(382137/1000000)⟩, ⟨areaIndex (1,2,8),true,(154691/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 0,[29, 171],⟨areaIndex (1,4,9),true,(701173/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 211, 198],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 206, 37],⟨areaIndex (0,4,7),true,(154667/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 207, 177],⟨areaIndex (0,5,7),true,(313051/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 16, 176],⟨areaIndex (0,5,9),true,(97383/250000)⟩⟩, .regular ⟨.polynomial 41,[6, 203, 195],⟨areaIndex (1,2,3),true,(691/2000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 201, 193],⟨areaIndex (1,2,4),true,(340691/1000000)⟩⟩, .regular ⟨.polynomial 42,[204, 202, 9],⟨areaIndex (1,3,4),true,(81493/250000)⟩⟩,
   .regular ⟨.polynomial 43,[198, 196, 23],⟨areaIndex (2,3,4),true,(76993/250000)⟩⟩, .regular ⟨.polynomial 52,[193, 15, 181],⟨areaIndex (2,5,9),true,(38811/125000)⟩⟩,
   .regular ⟨.polynomial 4,[229, 219, 8, 48, 179],⟨areaIndex (0,1,9),true,(114239/1000000)⟩⟩, .regular ⟨.polynomial 5,[221, 43, 220, 215, 16],⟨areaIndex (0,8,9),true,(42527/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(42527/250000)⟩, ⟨areaIndex (0,1,9),true,(114239/1000000)⟩, ⟨areaIndex (2,5,9),true,(38811/125000)⟩,
   ⟨areaIndex (2,3,4),true,(76993/250000)⟩, ⟨areaIndex (1,3,4),true,(81493/250000)⟩, ⟨areaIndex (1,2,4),true,(340691/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(691/2000)⟩, ⟨areaIndex (0,5,9),true,(97383/250000)⟩, ⟨areaIndex (0,5,7),true,(313051/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(154667/500000)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (1,4,9),true,(701173/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 6,[231, 201, 12, 213, 176],⟨areaIndex (0,2,9),true,(56449/500000)⟩⟩, .regular ⟨.polynomial 7,[13, 34, 43, 203, 131],⟨areaIndex (0,2,7),true,(251867/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[227, 204, 39, 5, 183],⟨areaIndex (3,4,7),true,(122041/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 186, 219, 191, 25],⟨areaIndex (4,7,8),true,(19583/200000)⟩⟩,
   .regular ⟨.polynomial 14,[207, 220, 37, 226, 206, 23, 20],⟨areaIndex (0,2,8),true,(223079/1000000)⟩⟩, .regular ⟨.polynomial 15,[190, 9, 193, 216, 36, 215, 180],⟨areaIndex (4,5,7),true,(204563/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[222, 207, 189, 18, 6, 208, 45],⟨areaIndex (0,7,9),true,(41489/250000)⟩⟩, .regular ⟨.polynomial 17,[44, 191, 223, 198, 229, 192, 184],⟨areaIndex (3,7,8),true,(105169/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[239, 194, 37, 224, 236, 48, 175],⟨areaIndex (0,2,5),true,(18857/100000)⟩⟩, .regular ⟨.polynomial 19,[238, 192, 20, 225, 10, 5, 187],⟨areaIndex (1,7,8),true,(101459/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 193, 211, 226, 9, 2, 189],⟨areaIndex (2,7,8),true,(111127/1000000)⟩⟩, .regular ⟨.polynomial 22,[192, 6, 233],⟨areaIndex (2,3,8),false,(545481/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(545481/1000000)⟩, ⟨areaIndex (2,7,8),true,(111127/1000000)⟩, ⟨areaIndex (1,7,8),true,(101459/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(18857/100000)⟩, ⟨areaIndex (3,7,8),true,(105169/1000000)⟩, ⟨areaIndex (0,7,9),true,(41489/250000)⟩,
   ⟨areaIndex (4,5,7),true,(204563/1000000)⟩, ⟨areaIndex (0,2,8),true,(223079/1000000)⟩, ⟨areaIndex (4,7,8),true,(19583/200000)⟩,
   ⟨areaIndex (3,4,7),true,(122041/1000000)⟩, ⟨areaIndex (0,2,7),true,(251867/1000000)⟩, ⟨areaIndex (0,2,9),true,(56449/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 53,[191, 19, 203],⟨areaIndex (0,3,5),true,(26587/125000)⟩⟩, .regular ⟨.polynomial 23,[235, 229, 5],⟨areaIndex (0,3,7),true,(291169/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[35, 230, 10],⟨areaIndex (0,4,7),true,(309879/1000000)⟩⟩, .regular ⟨.polynomial 29,[217, 215, 12],⟨areaIndex (2,3,4),true,(308041/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[218, 5, 8],⟨areaIndex (2,3,8),true,(19331/62500)⟩⟩, .regular ⟨.polynomial 31,[213, 6, 203],⟨areaIndex (2,5,7),true,(297127/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 43, 201],⟨areaIndex (3,8,9),true,(30451/100000)⟩⟩, .regular ⟨.polynomial 33,[13, 207, 204],⟨areaIndex (4,5,9),true,(390563/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[22],⟨areaIndex (4,5,9),false,(86189/125000)⟩⟩, .regular ⟨.polynomial 36,[27],⟨areaIndex (1,2,5),true,(691/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[203, 224, 8, 20, 13, 152],⟨areaIndex (2,5,7),false,(96443/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[204, 225, 9, 21, 248, 7],⟨areaIndex (3,4,7),true,(122069/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(122069/1000000)⟩, ⟨areaIndex (2,5,7),false,(96443/200000)⟩, ⟨areaIndex (1,2,5),true,(691/2000)⟩,
   ⟨areaIndex (4,5,9),false,(86189/125000)⟩, ⟨areaIndex (4,5,9),true,(390563/1000000)⟩, ⟨areaIndex (3,8,9),true,(30451/100000)⟩,
   ⟨areaIndex (2,5,7),true,(297127/1000000)⟩, ⟨areaIndex (2,3,8),true,(19331/62500)⟩, ⟨areaIndex (2,3,4),true,(308041/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(309879/1000000)⟩, ⟨areaIndex (0,3,7),true,(291169/1000000)⟩, ⟨areaIndex (0,3,5),true,(26587/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[205, 226, 10, 22, 11, 227],⟨areaIndex (3,5,7),true,(149331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[206, 227, 11, 23, 246, 226],⟨areaIndex (3,7,9),true,(53171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[43, 18, 242, 248, 247, 19],⟨areaIndex (0,8,9),true,(85159/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[44, 19, 243, 249, 258, 33, 40],⟨areaIndex (1,2,8),true,(156179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[207, 2, 21, 14, 207],⟨areaIndex (0,7,9),false,(382123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[208, 10, 2, 251, 254, 248],⟨areaIndex (0,4,8),true,(119143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[208, 218, 23, 15, 259, 203],⟨areaIndex (1,4,7),false,(298727/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 27, 21, 238, 259, 251, 39],⟨areaIndex (0,5,8),true,(127253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[1, 28, 22, 239, 245, 230, 226],⟨areaIndex (2,8,9),true,(62293/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[163, 8, 15, 235, 214, 20],⟨areaIndex (0,3,7),false,(469169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[164, 9, 16, 236, 164],⟨areaIndex (3,5,7),false,(516873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[165, 191, 231, 18, 266, 45, 263],⟨areaIndex (0,1,8),true,(14281/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(14281/125000)⟩, ⟨areaIndex (3,5,7),false,(516873/1000000)⟩, ⟨areaIndex (0,3,7),false,(469169/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(62293/500000)⟩, ⟨areaIndex (0,5,8),true,(127253/1000000)⟩, ⟨areaIndex (1,4,7),false,(298727/500000)⟩,
   ⟨areaIndex (0,4,8),true,(119143/1000000)⟩, ⟨areaIndex (0,7,9),false,(382123/1000000)⟩, ⟨areaIndex (1,2,8),true,(156179/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(85159/500000)⟩, ⟨areaIndex (3,7,9),true,(53171/500000)⟩, ⟨areaIndex (3,5,7),true,(149331/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[13, 222, 25, 232, 20, 229, 12],⟨areaIndex (3,4,8),true,(140079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[16, 222, 225, 31, 42, 15, 250],⟨areaIndex (1,2,7),true,(10029/62500)⟩⟩,
   .regular ⟨.polynomial 38,[254, 27],⟨areaIndex (0,2,3),true,(710977/1000000)⟩⟩, .regular ⟨.polynomial 0,[29, 222],⟨areaIndex (1,4,9),true,(701309/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 262, 249],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩, .regular ⟨.polynomial 49,[11, 257, 37],⟨areaIndex (0,4,7),true,(155029/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 258, 228],⟨areaIndex (0,5,7),true,(313253/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 16, 227],⟨areaIndex (0,5,9),true,(390571/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 254, 246],⟨areaIndex (1,2,3),true,(10827/31250)⟩⟩, .regular ⟨.polynomial 51,[17, 252, 244],⟨areaIndex (1,2,4),true,(342179/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[255, 253, 9],⟨areaIndex (1,3,4),true,(326079/1000000)⟩⟩, .regular ⟨.polynomial 43,[249, 247, 23],⟨areaIndex (2,3,4),true,(308069/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(308069/1000000)⟩, ⟨areaIndex (1,3,4),true,(326079/1000000)⟩, ⟨areaIndex (1,2,4),true,(342179/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(10827/31250)⟩, ⟨areaIndex (0,5,9),true,(390571/1000000)⟩, ⟨areaIndex (0,5,7),true,(313253/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(155029/500000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (1,4,9),true,(701309/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(710977/1000000)⟩, ⟨areaIndex (1,2,7),true,(10029/62500)⟩, ⟨areaIndex (3,4,8),true,(140079/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 52,[244, 15, 232],⟨areaIndex (2,5,9),true,(155293/500000)⟩⟩, .regular ⟨.polynomial 4,[280, 270, 8, 48, 230],⟨areaIndex (0,1,9),true,(114257/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[272, 43, 271, 266, 16],⟨areaIndex (0,8,9),true,(85231/500000)⟩⟩, .regular ⟨.polynomial 6,[282, 252, 12, 264, 227],⟨areaIndex (0,2,9),true,(22581/200000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 34, 43, 254, 182],⟨areaIndex (0,2,7),true,(126123/500000)⟩⟩, .regular ⟨.polynomial 8,[278, 255, 39, 5, 234],⟨areaIndex (3,4,7),true,(61039/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 237, 270, 242, 25],⟨areaIndex (4,7,8),true,(19619/200000)⟩⟩, .regular ⟨.polynomial 14,[258, 271, 37, 277, 257, 23, 20],⟨areaIndex (0,2,8),true,(111571/500000)⟩⟩,
   .regular ⟨.polynomial 15,[241, 9, 244, 267, 36, 266, 231],⟨areaIndex (4,5,7),true,(204601/1000000)⟩⟩, .regular ⟨.polynomial 46,[273, 258, 240, 18, 6, 259, 45],⟨areaIndex (0,7,9),true,(166133/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[44, 242, 274, 249, 280, 243, 235],⟨areaIndex (3,7,8),true,(10517/100000)⟩⟩, .regular ⟨.polynomial 47,[290, 245, 37, 275, 287, 48, 226],⟨areaIndex (0,2,5),true,(189683/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(189683/1000000)⟩, ⟨areaIndex (3,7,8),true,(10517/100000)⟩, ⟨areaIndex (0,7,9),true,(166133/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(204601/1000000)⟩, ⟨areaIndex (0,2,8),true,(111571/500000)⟩, ⟨areaIndex (4,7,8),true,(19619/200000)⟩,
   ⟨areaIndex (3,4,7),true,(61039/500000)⟩, ⟨areaIndex (0,2,7),true,(126123/500000)⟩, ⟨areaIndex (0,2,9),true,(22581/200000)⟩,
   ⟨areaIndex (0,8,9),true,(85231/500000)⟩, ⟨areaIndex (0,1,9),true,(114257/1000000)⟩, ⟨areaIndex (2,5,9),true,(155293/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 19,[289, 243, 20, 276, 10, 5, 238],⟨areaIndex (1,7,8),true,(101499/1000000)⟩⟩, .regular ⟨.polynomial 20,[22, 244, 262, 277, 9, 2, 240],⟨areaIndex (2,7,8),true,(55567/500000)⟩⟩,
   .regular ⟨.polynomial 22,[243, 6, 284],⟨areaIndex (2,3,8),false,(272709/500000)⟩⟩, .regular ⟨.polynomial 53,[242, 19, 254],⟨areaIndex (0,3,5),true,(42747/200000)⟩⟩,
   .regular ⟨.polynomial 23,[286, 280, 5],⟨areaIndex (0,3,7),true,(29117/100000)⟩⟩, .regular ⟨.polynomial 24,[0, 244, 39],⟨areaIndex (0,7,9),false,(191061/500000)⟩⟩,
   .regular ⟨.polynomial 25,[36, 282, 11],⟨areaIndex (0,4,7),true,(155119/500000)⟩⟩, .regular ⟨.polynomial 29,[269, 267, 13],⟨areaIndex (2,3,4),true,(154039/500000)⟩⟩,
   .regular ⟨.polynomial 30,[270, 6, 9],⟨areaIndex (2,3,8),true,(38663/125000)⟩⟩, .regular ⟨.polynomial 31,[265, 7, 255],⟨areaIndex (2,5,7),true,(148567/500000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 44, 253],⟨areaIndex (3,8,9),true,(4758/15625)⟩⟩, .regular ⟨.polynomial 33,[14, 259, 256],⟨areaIndex (4,5,9),true,(390601/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(390601/1000000)⟩, ⟨areaIndex (3,8,9),true,(4758/15625)⟩, ⟨areaIndex (2,5,7),true,(148567/500000)⟩,
   ⟨areaIndex (2,3,8),true,(38663/125000)⟩, ⟨areaIndex (2,3,4),true,(154039/500000)⟩, ⟨areaIndex (0,4,7),true,(155119/500000)⟩,
   ⟨areaIndex (0,7,9),false,(191061/500000)⟩, ⟨areaIndex (0,3,7),true,(29117/100000)⟩, ⟨areaIndex (0,3,5),true,(42747/200000)⟩,
   ⟨areaIndex (2,3,8),false,(272709/500000)⟩, ⟨areaIndex (2,7,8),true,(55567/500000)⟩, ⟨areaIndex (1,7,8),true,(101499/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 54,[23],⟨areaIndex (4,5,9),false,(344707/500000)⟩⟩, .regular ⟨.polynomial 36,[28],⟨areaIndex (1,2,5),true,(10827/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[255, 276, 9, 21, 14, 204],⟨areaIndex (2,5,7),false,(482093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[256, 277, 10, 22, 300, 7],⟨areaIndex (3,4,7),true,(61041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[257, 278, 11, 23, 12, 279],⟨areaIndex (3,5,7),true,(11951/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[43, 18, 293, 299, 298, 19],⟨areaIndex (0,8,9),true,(170497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[44, 19, 294, 300, 309, 33, 40],⟨areaIndex (1,2,8),true,(31323/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[258, 8, 1, 301, 304, 298],⟨areaIndex (0,4,8),true,(119181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[258, 268, 22, 13, 309, 253],⟨areaIndex (1,4,7),false,(298639/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 26, 20, 288, 309, 301, 38],⟨areaIndex (0,5,8),true,(63647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[1, 27, 21, 289, 295, 280, 276],⟨areaIndex (2,8,9),true,(1947/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[213, 6, 13, 285, 264, 19],⟨areaIndex (0,3,7),false,(7329/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(7329/15625)⟩, ⟨areaIndex (2,8,9),true,(1947/15625)⟩, ⟨areaIndex (0,5,8),true,(63647/500000)⟩,
   ⟨areaIndex (1,4,7),false,(298639/500000)⟩, ⟨areaIndex (0,4,8),true,(119181/1000000)⟩, ⟨areaIndex (1,2,8),true,(31323/200000)⟩,
   ⟨areaIndex (0,8,9),true,(170497/1000000)⟩, ⟨areaIndex (3,5,7),true,(11951/40000)⟩, ⟨areaIndex (3,4,7),true,(61041/500000)⟩,
   ⟨areaIndex (2,5,7),false,(482093/1000000)⟩, ⟨areaIndex (1,2,5),true,(10827/31250)⟩, ⟨areaIndex (4,5,9),false,(344707/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[214, 7, 14, 286, 214],⟨areaIndex (3,5,7),false,(258433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[215, 241, 281, 16, 316, 44, 313],⟨areaIndex (0,1,8),true,(457/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 272, 24, 282, 18, 279, 10],⟨areaIndex (3,4,8),true,(1401/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[14, 272, 275, 30, 41, 13, 300],⟨areaIndex (1,2,7),true,(32161/200000)⟩⟩,
   .regular ⟨.polynomial 38,[304, 26],⟨areaIndex (0,2,3),true,(88873/125000)⟩⟩, .regular ⟨.polynomial 0,[28, 272],⟨areaIndex (1,4,9),true,(701349/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 312, 299],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩, .regular ⟨.polynomial 49,[11, 307, 36],⟨areaIndex (0,4,7),true,(77569/250000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 308, 278],⟨areaIndex (0,5,7),true,(156647/500000)⟩⟩, .regular ⟨.polynomial 50,[11, 15, 277],⟨areaIndex (0,5,9),true,(390791/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 304, 296],⟨areaIndex (1,2,3),true,(69361/200000)⟩⟩, .regular ⟨.polynomial 51,[16, 302, 294],⟨areaIndex (1,2,4),true,(68523/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(68523/200000)⟩, ⟨areaIndex (1,2,3),true,(69361/200000)⟩, ⟨areaIndex (0,5,9),true,(390791/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(156647/500000)⟩, ⟨areaIndex (0,4,7),true,(77569/250000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩,
   ⟨areaIndex (1,4,9),true,(701349/1000000)⟩, ⟨areaIndex (0,2,3),true,(88873/125000)⟩, ⟨areaIndex (1,2,7),true,(32161/200000)⟩,
   ⟨areaIndex (3,4,8),true,(1401/10000)⟩, ⟨areaIndex (0,1,8),true,(457/4000)⟩, ⟨areaIndex (3,5,7),false,(258433/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[305, 303, 9],⟨areaIndex (1,3,4),true,(3261/10000)⟩⟩, .regular ⟨.polynomial 43,[299, 297, 21],⟨areaIndex (2,3,4),true,(154041/500000)⟩⟩,
   .regular ⟨.polynomial 52,[294, 15, 282],⟨areaIndex (2,5,9),true,(19413/62500)⟩⟩, .regular ⟨.polynomial 4,[330, 320, 8, 47, 280],⟨areaIndex (0,1,9),true,(114259/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[322, 42, 321, 316, 16],⟨areaIndex (0,8,9),true,(170539/1000000)⟩⟩, .regular ⟨.polynomial 6,[332, 302, 12, 314, 277],⟨areaIndex (0,2,9),true,(56453/500000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 32, 42, 304, 232],⟨areaIndex (0,2,7),true,(15773/62500)⟩⟩, .regular ⟨.polynomial 8,[328, 305, 38, 5, 284],⟨areaIndex (3,4,7),true,(122083/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 287, 320, 292, 38],⟨areaIndex (4,7,8),true,(24537/250000)⟩⟩, .regular ⟨.polynomial 14,[308, 321, 35, 327, 307, 23, 20],⟨areaIndex (0,2,8),true,(111577/500000)⟩⟩,
   .regular ⟨.polynomial 15,[291, 9, 294, 317, 34, 316, 281],⟨areaIndex (4,5,7),true,(204609/1000000)⟩⟩, .regular ⟨.polynomial 46,[323, 308, 290, 18, 6, 309, 44],⟨areaIndex (0,7,9),true,(166167/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(166167/1000000)⟩, ⟨areaIndex (4,5,7),true,(204609/1000000)⟩, ⟨areaIndex (0,2,8),true,(111577/500000)⟩,
   ⟨areaIndex (4,7,8),true,(24537/250000)⟩, ⟨areaIndex (3,4,7),true,(122083/1000000)⟩, ⟨areaIndex (0,2,7),true,(15773/62500)⟩,
   ⟨areaIndex (0,2,9),true,(56453/500000)⟩, ⟨areaIndex (0,8,9),true,(170539/1000000)⟩, ⟨areaIndex (0,1,9),true,(114259/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(19413/62500)⟩, ⟨areaIndex (2,3,4),true,(154041/500000)⟩, ⟨areaIndex (1,3,4),true,(3261/10000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 47,[339, 294, 34, 324, 336, 46, 275],⟨areaIndex (0,2,5),true,(95009/500000)⟩⟩, .regular ⟨.polynomial 19,[338, 292, 19, 325, 9, 4, 287],⟨areaIndex (1,7,8),true,(10151/100000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 293, 311, 326, 8, 51, 289],⟨areaIndex (2,7,8),true,(22227/200000)⟩⟩, .regular ⟨.polynomial 22,[292, 5, 333],⟨areaIndex (2,3,8),false,(272703/500000)⟩⟩,
   .regular ⟨.polynomial 53,[291, 18, 303],⟨areaIndex (0,3,5),true,(42791/200000)⟩⟩, .regular ⟨.polynomial 25,[33, 329, 8],⟨areaIndex (0,4,7),true,(310329/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[316, 314, 10],⟨areaIndex (2,3,4),true,(308083/1000000)⟩⟩, .regular ⟨.polynomial 30,[317, 4, 56],⟨areaIndex (2,3,8),true,(61861/200000)⟩⟩,
   .regular ⟨.polynomial 31,[312, 5, 302],⟨areaIndex (2,5,7),true,(59427/200000)⟩⟩, .regular ⟨.polynomial 33,[10, 305, 302],⟨areaIndex (4,5,9),true,(390609/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[19],⟨areaIndex (4,5,9),false,(43087/62500)⟩⟩, .regular ⟨.polynomial 36,[24],⟨areaIndex (1,2,5),true,(69361/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(69361/200000)⟩, ⟨areaIndex (4,5,9),false,(43087/62500)⟩, ⟨areaIndex (4,5,9),true,(390609/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(59427/200000)⟩, ⟨areaIndex (2,3,8),true,(61861/200000)⟩, ⟨areaIndex (2,3,4),true,(308083/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(310329/1000000)⟩, ⟨areaIndex (0,3,5),true,(42791/200000)⟩, ⟨areaIndex (2,3,8),false,(272703/500000)⟩,
   ⟨areaIndex (2,7,8),true,(22227/200000)⟩, ⟨areaIndex (1,7,8),true,(10151/100000)⟩, ⟨areaIndex (0,2,5),true,(95009/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[301, 322, 55, 17, 11, 250],⟨areaIndex (2,5,7),false,(482057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[302, 323, 56, 18, 8, 324],⟨areaIndex (3,5,7),true,(298799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[38, 63, 338, 344, 343, 14],⟨areaIndex (0,8,9),true,(34109/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[39, 64, 339, 345, 354, 28, 35],⟨areaIndex (1,2,8),true,(31353/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[303, 53, 1, 346, 349, 343],⟨areaIndex (0,4,8),true,(119191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[303, 313, 17, 11, 354, 298],⟨areaIndex (1,4,7),false,(149311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 21, 16, 333, 354, 346, 33],⟨areaIndex (0,5,8),true,(127303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[1, 22, 17, 334, 340, 325, 321],⟨areaIndex (2,8,9),true,(124613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[258, 6, 11, 330, 39, 19],⟨areaIndex (0,2,7),true,(252403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[259, 7, 12, 331, 310, 16],⟨areaIndex (0,3,7),false,(469033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[260, 8, 13, 332, 260],⟨areaIndex (3,5,7),false,(103373/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[261, 287, 327, 15, 261],⟨areaIndex (3,5,8),false,(100939/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(100939/200000)⟩, ⟨areaIndex (3,5,7),false,(103373/200000)⟩, ⟨areaIndex (0,3,7),false,(469033/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(252403/1000000)⟩, ⟨areaIndex (2,8,9),true,(124613/1000000)⟩, ⟨areaIndex (0,5,8),true,(127303/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(149311/250000)⟩, ⟨areaIndex (0,4,8),true,(119191/1000000)⟩, ⟨areaIndex (1,2,8),true,(31353/200000)⟩,
   ⟨areaIndex (0,8,9),true,(34109/200000)⟩, ⟨areaIndex (3,5,7),true,(298799/1000000)⟩, ⟨areaIndex (2,5,7),false,(482057/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 318, 21, 328, 17, 325, 28],⟨areaIndex (3,4,8),true,(28021/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[14, 318, 321, 26, 37, 13, 346],⟨areaIndex (1,2,7),true,(10057/62500)⟩⟩,
   .regular ⟨.polynomial 38,[350, 23],⟨areaIndex (0,2,3),true,(142197/200000)⟩⟩, .regular ⟨.polynomial 0,[25, 318],⟨areaIndex (1,4,9),true,(8767/12500)⟩⟩,
   .regular ⟨.polynomial 49,[11, 352, 31],⟨areaIndex (0,4,7),true,(310339/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 353, 323],⟨areaIndex (0,5,7),true,(313303/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 15, 322],⟨areaIndex (0,5,9),true,(6107/15625)⟩⟩, .regular ⟨.polynomial 41,[5, 349, 341],⟨areaIndex (1,2,3),true,(10841/31250)⟩⟩,
   .regular ⟨.polynomial 51,[16, 347, 339],⟨areaIndex (1,2,4),true,(68553/200000)⟩⟩, .regular ⟨.polynomial 42,[350, 348, 8],⟨areaIndex (1,3,4),true,(65221/200000)⟩⟩,
   .regular ⟨.polynomial 52,[338, 14, 326],⟨areaIndex (2,5,9),true,(310613/1000000)⟩⟩, .regular ⟨.polynomial 4,[374, 364, 52, 41, 324],⟨areaIndex (0,1,9),true,(5713/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(5713/50000)⟩, ⟨areaIndex (2,5,9),true,(310613/1000000)⟩, ⟨areaIndex (1,3,4),true,(65221/200000)⟩,
   ⟨areaIndex (1,2,4),true,(68553/200000)⟩, ⟨areaIndex (1,2,3),true,(10841/31250)⟩, ⟨areaIndex (0,5,9),true,(6107/15625)⟩,
   ⟨areaIndex (0,5,7),true,(313303/1000000)⟩, ⟨areaIndex (0,4,7),true,(310339/1000000)⟩, ⟨areaIndex (1,4,9),true,(8767/12500)⟩,
   ⟨areaIndex (0,2,3),true,(142197/200000)⟩, ⟨areaIndex (1,2,7),true,(10057/62500)⟩, ⟨areaIndex (3,4,8),true,(28021/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 5,[366, 36, 365, 360, 14],⟨areaIndex (0,8,9),true,(85277/500000)⟩⟩, .regular ⟨.polynomial 45,[8, 328, 361, 333, 79],⟨areaIndex (4,7,8),true,(98163/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[349, 362, 29, 368, 348, 19, 15],⟨areaIndex (0,2,8),true,(55789/250000)⟩⟩, .regular ⟨.polynomial 15,[332, 5, 335, 358, 29, 357, 322],⟨areaIndex (4,5,7),true,(204611/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[364, 349, 331, 13, 3, 350, 36],⟨areaIndex (0,7,9),true,(166173/1000000)⟩⟩, .regular ⟨.polynomial 47,[380, 335, 29, 365, 377, 38, 316],⟨areaIndex (0,2,5),true,(23767/125000)⟩⟩,
   .regular ⟨.polynomial 19,[379, 333, 14, 366, 6, 4, 328],⟨areaIndex (1,7,8),true,(50757/500000)⟩⟩, .regular ⟨.polynomial 22,[332, 4, 373],⟨areaIndex (2,3,8),false,(136351/250000)⟩⟩,
   .regular ⟨.polynomial 53,[331, 13, 343],⟨areaIndex (0,3,5),true,(53503/250000)⟩⟩, .regular ⟨.polynomial 25,[28, 369, 7],⟨areaIndex (0,4,7),true,(155177/500000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 342, 339],⟨areaIndex (4,5,9),true,(390611/1000000)⟩⟩, .regular ⟨.polynomial 54,[12],⟨areaIndex (4,5,9),false,(689387/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(689387/1000000)⟩, ⟨areaIndex (4,5,9),true,(390611/1000000)⟩, ⟨areaIndex (0,4,7),true,(155177/500000)⟩,
   ⟨areaIndex (0,3,5),true,(53503/250000)⟩, ⟨areaIndex (2,3,8),false,(136351/250000)⟩, ⟨areaIndex (1,7,8),true,(50757/500000)⟩,
   ⟨areaIndex (0,2,5),true,(23767/125000)⟩, ⟨areaIndex (0,7,9),true,(166173/1000000)⟩, ⟨areaIndex (4,5,7),true,(204611/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(55789/250000)⟩, ⟨areaIndex (4,7,8),true,(98163/1000000)⟩, ⟨areaIndex (0,8,9),true,(85277/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[16],⟨areaIndex (1,2,5),true,(10841/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[338, 359, 92, 28, 4, 360],⟨areaIndex (3,5,7),true,(59761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[28, 99, 374, 380, 379, 9],⟨areaIndex (0,8,9),true,(34111/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[338, 88, 0, 381, 384, 378],⟨areaIndex (0,4,8),true,(119193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[338, 348, 11, 6, 389, 333],⟨areaIndex (1,4,7),false,(298619/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 15, 10, 368, 389, 381, 23],⟨areaIndex (0,5,8),true,(15913/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[292, 4, 45, 364, 27, 12],⟨areaIndex (0,2,7),true,(50483/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[293, 5, 46, 365, 344, 10],⟨areaIndex (0,3,7),false,(469027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[8, 349, 352, 16, 23, 7, 377],⟨areaIndex (1,2,7),true,(160947/1000000)⟩⟩, .regular ⟨.polynomial 0,[14, 348],⟨areaIndex (1,4,9),true,(175341/250000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 382, 20],⟨areaIndex (0,4,7),true,(77589/250000)⟩⟩, .regular ⟨.polynomial 40,[5, 383, 353],⟨areaIndex (0,5,7),true,(39163/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(39163/125000)⟩, ⟨areaIndex (0,4,7),true,(77589/250000)⟩, ⟨areaIndex (1,4,9),true,(175341/250000)⟩,
   ⟨areaIndex (1,2,7),true,(160947/1000000)⟩, ⟨areaIndex (0,3,7),false,(469027/1000000)⟩, ⟨areaIndex (0,2,7),true,(50483/200000)⟩,
   ⟨areaIndex (0,5,8),true,(15913/125000)⟩, ⟨areaIndex (1,4,7),false,(298619/500000)⟩, ⟨areaIndex (0,4,8),true,(119193/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(34111/200000)⟩, ⟨areaIndex (3,5,7),true,(59761/200000)⟩, ⟨areaIndex (1,2,5),true,(10841/31250)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 50,[6, 9, 352],⟨areaIndex (0,5,9),true,(390859/1000000)⟩⟩, .regular ⟨.polynomial 41,[4, 379, 371],⟨areaIndex (1,2,3),true,(346947/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[392, 21, 391, 386, 6],⟨areaIndex (0,8,9),true,(170557/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 354, 387, 359, 105],⟨areaIndex (4,7,8),true,(98167/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[388, 373, 355, 37, 1, 374, 20],⟨areaIndex (0,7,9),true,(83087/500000)⟩⟩, .regular ⟨.polynomial 47,[404, 359, 16, 389, 401, 62, 340],⟨areaIndex (0,2,5),true,(190173/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[403, 357, 8, 390, 30, 2, 352],⟨areaIndex (1,7,8),true,(20303/200000)⟩⟩, .regular ⟨.polynomial 53,[354, 6, 366],⟨areaIndex (0,3,5),true,(214023/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 392, 4],⟨areaIndex (0,4,7),true,(7759/25000)⟩⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (1,2,5),true,(346947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[359, 380, 113, 15, 2, 381],⟨areaIndex (3,5,7),true,(298807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[357, 367, 6, 2, 408, 352],⟨areaIndex (1,4,7),false,(597237/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(597237/1000000)⟩, ⟨areaIndex (3,5,7),true,(298807/1000000)⟩, ⟨areaIndex (1,2,5),true,(346947/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(7759/25000)⟩, ⟨areaIndex (0,3,5),true,(214023/1000000)⟩, ⟨areaIndex (1,7,8),true,(20303/200000)⟩,
   ⟨areaIndex (0,2,5),true,(190173/1000000)⟩, ⟨areaIndex (0,7,9),true,(83087/500000)⟩, ⟨areaIndex (4,7,8),true,(98167/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(170557/1000000)⟩, ⟨areaIndex (1,2,3),true,(346947/1000000)⟩, ⟨areaIndex (0,5,9),true,(390859/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 8, 5, 387, 408, 400, 12],⟨areaIndex (0,5,8),true,(25461/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[311, 2, 64, 383, 46, 7],⟨areaIndex (0,2,7),true,(252419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[312, 3, 65, 384, 363, 6],⟨areaIndex (0,3,7),false,(234513/500000)⟩⟩, .regular ⟨.polynomial 0,[8, 366],⟨areaIndex (1,4,9),true,(140273/200000)⟩⟩,
   .regular ⟨.polynomial 5,[406, 11, 405, 400, 1],⟨areaIndex (0,8,9),true,(85279/500000)⟩⟩, .regular ⟨.polynomial 47,[416, 371, 7, 401, 413, 74, 352],⟨areaIndex (0,2,5),true,(38037/200000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 1, 370],⟨areaIndex (0,5,9),true,(390863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[368, 389, 122, 5, 1, 317],⟨areaIndex (2,5,7),false,(482039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[0, 374, 77, 384, 73, 381, 84],⟨areaIndex (3,4,8),true,(140107/1000000)⟩⟩, .regular ⟨.polynomial 42,[398, 396, 0],⟨areaIndex (1,3,4),true,(326107/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[375, 0, 378, 401, 35, 400, 365],⟨areaIndex (4,5,7),true,(51153/250000)⟩⟩, .regular ⟨.polynomial 33,[0, 379, 376],⟨areaIndex (4,5,9),true,(97653/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(97653/250000)⟩, ⟨areaIndex (4,5,7),true,(51153/250000)⟩, ⟨areaIndex (1,3,4),true,(326107/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(140107/1000000)⟩, ⟨areaIndex (2,5,7),false,(482039/1000000)⟩, ⟨areaIndex (0,5,9),true,(390863/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(38037/200000)⟩, ⟨areaIndex (0,8,9),true,(85279/500000)⟩, ⟨areaIndex (1,4,9),true,(140273/200000)⟩,
   ⟨areaIndex (0,3,7),false,(234513/500000)⟩, ⟨areaIndex (0,2,7),true,(252419/1000000)⟩, ⟨areaIndex (0,5,8),true,(25461/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(29117/100000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,5,9),true,(390863/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(140273/200000)⟩,
   ⟨areaIndex (2,3,4),true,(308083/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(59427/200000)⟩, ⟨areaIndex (3,5,7),false,(103373/200000)⟩, ⟨areaIndex (3,5,8),false,(100939/200000)⟩,
   ⟨areaIndex (3,8,9),true,(4758/15625)⟩, ⟨areaIndex (4,5,9),true,(97653/250000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmpmStage1
