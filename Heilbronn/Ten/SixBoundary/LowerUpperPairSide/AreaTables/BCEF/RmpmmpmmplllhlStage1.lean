module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLLHL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhlStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((3187/20000),(6543/25000)), ((55311/500000),(10589/40000)), ((544553/1000000),(1388479/2000000)), ((663527/1000000),(907/1000)), ((55311/500000),(10589/40000)), ((17067/20000),(497659/500000)), ((27989/200000),(335227/1000000)), ((76427/200000),(161367/250000)), ((469663/1000000),(588993/1000000)), ((5047/20000),(191641/500000)), ((114751/200000),(352143/500000)), ((308309/500000),(423519/500000)), ((825551/1000000),(1)), ((3187/20000),(680741/2000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,7) false,
   Bracket.fact (0,6,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,6) true, Bracket.fact (2,4,8) false, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true, Bracket.fact (4,6,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (5,6,7) true, Bracket.fact (1,4,6) false, Bracket.fact (0,6,8) false,
   Bracket.fact (0,3,6) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(54678849897/100000000000)⟩, ⟨areaIndex (2,6,8),false,(475993198953/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(263644523189/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(473612084073/500000000000)⟩, ⟨areaIndex (2,3,4),false,(849022417/1000000000)⟩, ⟨areaIndex (1,5,7),false,(259265344191/500000000000)⟩,
   ⟨areaIndex (1,4,8),false,(9276/15625)⟩, ⟨areaIndex (1,4,7),false,(478371/1000000)⟩, ⟨areaIndex (1,3,5),false,(246387021551/250000000000)⟩,
   ⟨areaIndex (1,3,4),false,(444689/500000)⟩, ⟨areaIndex (1,2,8),false,(98869239993/200000000000)⟩, ⟨areaIndex (1,2,7),false,(44738016527/200000000000)⟩,
   ⟨areaIndex (1,2,5),false,(116177000573/200000000000)⟩, ⟨areaIndex (1,2,4),false,(233447/400000)⟩, ⟨areaIndex (1,2,3),false,(211736429/400000000)⟩,
   ⟨areaIndex (0,5,8),false,(2299845933/3906250000)⟩, ⟨areaIndex (0,4,9),false,(16813/20000)⟩, ⟨areaIndex (0,4,8),false,(135368531301/250000000000)⟩,
   ⟨areaIndex (0,4,7),false,(9696982389/20000000000)⟩, ⟨areaIndex (0,3,5),false,(13062/15625)⟩, ⟨areaIndex (0,3,4),false,(392438465953/500000000000)⟩,
   ⟨areaIndex (0,2,8),false,(590676607581/1000000000000)⟩, ⟨areaIndex (0,2,7),false,(31164809283/125000000000)⟩, ⟨areaIndex (0,2,5),false,(9068156349/15625000000)⟩,
   ⟨areaIndex (0,2,4),false,(25031854577/40000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(172174950343/500000000000)⟩, ⟨areaIndex (3,4,6),true,(118478248427/500000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(56326832471/500000000000)⟩, ⟨areaIndex (2,3,8),true,(67979493623/500000000000)⟩,
   ⟨areaIndex (2,3,6),true,(312935692147/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(1443134750783/2000000000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(30903/100000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(55311/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(32123964253/40000000000)⟩, ⟨areaIndex (1,3,4),true,(29411/40000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,6),true,(5346603639/50000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(2631031037/20000000000)⟩,
   ⟨areaIndex (0,2,8),true,(170217260227/500000000000)⟩, ⟨areaIndex (0,2,4),true,(10774614467/25000000000)⟩, ⟨areaIndex (0,2,3),true,(433901097881/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(71005879973/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(55311/500000)⟩, ⟨areaIndex (0,1,3),true,(107561534047/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (54678849897/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,8) false false
      [((-1),[6, 11]), ((1),[2, 11]), ((1),[7, 10]), ((-1),[2, 7])] (475993198953/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (263644523189/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (473612084073/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (849022417/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (259265344191/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (9276/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (478371/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (246387021551/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (444689/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (98869239993/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (44738016527/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (116177000573/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (233447/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (211736429/400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (2299845933/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (16813/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false false
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (135368531301/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (9696982389/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (13062/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (392438465953/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (590676607581/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (31164809283/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (9068156349/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (25031854577/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (172174950343/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (118478248427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (56326832471/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (67979493623/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,6) true true
      [((-1),[7]), ((1),[2, 7]), ((1),[3, 6]), ((-1),[2, 3])] (312935692147/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (1443134750783/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (30903/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (55311/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (32123964253/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (29411/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,6) true true
      [((-1),[2, 7]), ((1),[1, 7])] (5346603639/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (2631031037/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (170217260227/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (10774614467/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (433901097881/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (71005879973/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (55311/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (107561534047/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,8) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,6⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 1 4 5 6

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 2 4 5 6

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 2 4 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 4 5 6 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 4 2 3 5 6

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 8 1 2 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 8 1 2 4 6

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 8 1 3 5 6

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 8 1 4 6 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 9 2 4 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 2 4 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 3 2 5 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 3 2 6 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 4 0 3 5 6

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 7 0 3 4 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 7 0 3 4 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 4 1 2 5 6

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 4 6 0 1 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 6 1 2 3 4

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 6 1 2 4 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 8 0 1 3 4

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 9 0 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,4,6,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,4,6,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,5,6,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,2,4,6)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,4,6,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,5,6,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,4,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,5,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,6,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,4,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((-1),[(2,6,8),(1,2,8)]), ((1023/1000),[(2,6,8)]), ((-1023/1000),[(1,6,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((1),[(2,4,8),(2,6,8)]), ((1023/1000),[(2,4,8)]), ((1023/1000),[(4,6,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 6) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,2,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,4,8) 6

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (1,2,3) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,2,5) 6

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,2,8) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,2,5,6,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 6 1 2 4 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 5 0 1 6 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 7 0 1 3 4

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 3 4 0 2 5 6

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 5 6 0 2 3 4

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 5 6 0 2 4 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,2,3,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,2,4,6)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,2,5,6)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,2,3) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (0,5,7) 6

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (1,4,7) 6

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 8 2 4 5 6

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 1 6 0 4 5 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 4 0 1 6 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 7 0 4 5 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 3 8 0 1 4 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (1,4,6,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def terms75 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation76 : Relation := .six 3 7 0 1 2 4

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 3 8 1 2 4 7

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 4 6 0 1 5 7

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (1,4,8) 6

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨1,0,2,6,8⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,2,5,6)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (1,2,3,7)

def clause82 : Clause := [(relation82.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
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
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   clause75_holds S hs,
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[58, 51, 42],⟨areaIndex (1,2,4),true,(73233/250000)⟩⟩, .regular ⟨.polynomial 1,[3, 42, 38],⟨areaIndex (4,7,8),false,(34129/100000)⟩⟩,
   .regular ⟨.polynomial 2,[69, 62, 67, 65, 19],⟨areaIndex (0,3,6),true,(135169/1000000)⟩⟩, .regular ⟨.polynomial 3,[73, 40, 72, 44, 5],⟨areaIndex (0,2,7),true,(68029/500000)⟩⟩,
   .regular ⟨.polynomial 3,[74, 41, 73, 45, 26],⟨areaIndex (2,4,8),true,(35969/125000)⟩⟩, .regular ⟨.polynomial 4,[52, 45, 50, 48, 8],⟨areaIndex (2,4,6),true,(21071/200000)⟩⟩,
   .regular ⟨.polynomial 5,[53, 43, 50, 47, 8],⟨areaIndex (2,3,7),true,(146383/1000000)⟩⟩, .regular ⟨.polynomial 6,[84, 40, 74, 60, 16],⟨areaIndex (0,3,7),true,(155861/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[85, 39, 73, 62, 27],⟨areaIndex (1,3,8),true,(4531/40000)⟩⟩, .regular ⟨.polynomial 8,[85, 43, 76, 60, 18],⟨areaIndex (0,4,6),true,(51021/500000)⟩⟩,
   .regular ⟨.polynomial 9,[57, 39, 4, 45, 10],⟨areaIndex (2,4,5),true,(135957/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 47, 70, 4, 33],⟨areaIndex (3,7,9),true,(56371/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(56371/500000)⟩, ⟨areaIndex (2,4,5),true,(135957/1000000)⟩, ⟨areaIndex (0,4,6),true,(51021/500000)⟩,
   ⟨areaIndex (1,3,8),true,(4531/40000)⟩, ⟨areaIndex (0,3,7),true,(155861/1000000)⟩, ⟨areaIndex (2,3,7),true,(146383/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(21071/200000)⟩, ⟨areaIndex (2,4,8),true,(35969/125000)⟩, ⟨areaIndex (0,2,7),true,(68029/500000)⟩,
   ⟨areaIndex (0,3,6),true,(135169/1000000)⟩, ⟨areaIndex (4,7,8),false,(34129/100000)⟩, ⟨areaIndex (1,2,4),true,(73233/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[62, 49, 60, 53, 10],⟨areaIndex (1,2,7),true,(12671/125000)⟩⟩, .regular ⟨.polynomial 12,[65, 10, 42, 90, 64, 79, 33],⟨areaIndex (1,5,6),true,(31693/250000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 11, 43, 85, 54, 81, 33],⟨areaIndex (2,4,6),true,(7373/50000)⟩⟩, .regular ⟨.polynomial 14,[4, 80, 42, 86, 10, 81, 35],⟨areaIndex (2,5,8),true,(321957/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[45, 8, 42, 83, 44, 13, 35],⟨areaIndex (4,6,7),true,(54791/500000)⟩⟩, .regular ⟨.polynomial 16,[63, 7, 57, 84, 62, 81, 41],⟨areaIndex (3,5,6),true,(267299/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 90, 71, 87, 5, 83, 32],⟨areaIndex (0,7,8),true,(29223/250000)⟩⟩, .regular ⟨.polynomial 18,[18, 79, 4, 91, 70, 88, 36],⟨areaIndex (1,2,6),true,(2304/15625)⟩⟩,
   .regular ⟨.polynomial 19,[74, 80, 2, 92, 6, 85, 35],⟨areaIndex (1,3,6),true,(42271/200000)⟩⟩, .regular ⟨.polynomial 20,[72, 2, 4, 93, 71, 81, 38],⟨areaIndex (1,6,7),true,(19347/200000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 81, 50, 90, 63, 84, 38],⟨areaIndex (2,5,7),true,(10637/100000)⟩⟩, .regular ⟨.polynomial 22,[64, 14, 60, 78, 18, 76, 37],⟨areaIndex (4,7,8),true,(199637/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(199637/1000000)⟩, ⟨areaIndex (2,5,7),true,(10637/100000)⟩, ⟨areaIndex (1,6,7),true,(19347/200000)⟩,
   ⟨areaIndex (1,3,6),true,(42271/200000)⟩, ⟨areaIndex (1,2,6),true,(2304/15625)⟩, ⟨areaIndex (0,7,8),true,(29223/250000)⟩,
   ⟨areaIndex (3,5,6),true,(267299/1000000)⟩, ⟨areaIndex (4,6,7),true,(54791/500000)⟩, ⟨areaIndex (2,5,8),true,(321957/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(7373/50000)⟩, ⟨areaIndex (1,5,6),true,(31693/250000)⟩, ⟨areaIndex (1,2,7),true,(12671/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[65, 15, 61, 79, 19, 77, 22],⟨areaIndex (1,2,3),true,(309637/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 16, 62, 79, 9, 78, 39],⟨areaIndex (5,7,8),true,(220423/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[65, 17, 63, 5, 64, 79, 40],⟨areaIndex (6,7,8),true,(106051/1000000)⟩⟩, .regular ⟨.polynomial 25,[93, 78, 9, 103, 24, 79, 36],⟨areaIndex (0,5,6),true,(122629/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[63, 24, 92, 21, 94, 69, 48],⟨areaIndex (2,5,7),true,(57849/500000)⟩⟩, .regular ⟨.polynomial 27,[96, 66, 61, 25, 94, 70, 46],⟨areaIndex (2,3,7),true,(79269/500000)⟩⟩,
   .regular ⟨.polynomial 28,[70, 85, 16, 77, 10, 65, 42],⟨areaIndex (3,4,6),true,(292783/1000000)⟩⟩, .regular ⟨.polynomial 29,[108, 60, 97, 82, 106, 0, 39],⟨areaIndex (0,4,6),true,(14177/125000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 61, 79, 18, 87, 72, 45],⟨areaIndex (3,5,6),true,(39657/125000)⟩⟩, .regular ⟨.polynomial 31,[28, 19, 82, 73, 90, 62, 46],⟨areaIndex (5,6,8),true,(156207/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[111, 10, 101, 82, 110, 64, 43],⟨areaIndex (0,7,8),true,(5297/40000)⟩⟩, .regular ⟨.polynomial 33,[102, 60, 70, 94, 99, 23, 54],⟨areaIndex (4,7,9),true,(50047/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(50047/500000)⟩, ⟨areaIndex (0,7,8),true,(5297/40000)⟩, ⟨areaIndex (5,6,8),true,(156207/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(39657/125000)⟩, ⟨areaIndex (0,4,6),true,(14177/125000)⟩, ⟨areaIndex (3,4,6),true,(292783/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(79269/500000)⟩, ⟨areaIndex (2,5,7),true,(57849/500000)⟩, ⟨areaIndex (0,5,6),true,(122629/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(106051/1000000)⟩, ⟨areaIndex (5,7,8),true,(220423/1000000)⟩, ⟨areaIndex (1,2,3),true,(309637/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[32, 1, 73],⟨areaIndex (0,2,8),true,(361483/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 98, 20],⟨areaIndex (0,4,7),true,(157999/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 55, 98],⟨areaIndex (4,6,8),false,(335059/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 99, 5],⟨areaIndex (0,5,8),true,(92959/250000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 91, 25],⟨areaIndex (1,2,4),true,(96979/250000)⟩⟩, .regular ⟨.polynomial 39,[28, 89, 78],⟨areaIndex (1,2,8),true,(35921/125000)⟩⟩,
   .regular ⟨.polynomial 40,[93, 20, 25],⟨areaIndex (1,4,7),true,(299317/1000000)⟩⟩, .regular ⟨.polynomial 41,[29, 21, 69],⟨areaIndex (1,5,7),true,(316507/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[85, 81, 20],⟨areaIndex (2,4,8),true,(385637/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 82, 19],⟨areaIndex (2,5,8),true,(429121/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[85, 83, 19],⟨areaIndex (2,6,8),true,(292051/1000000)⟩⟩, .regular ⟨.polynomial 45,[79, 77, 23],⟨areaIndex (3,4,7),true,(385637/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(385637/1000000)⟩, ⟨areaIndex (2,6,8),true,(292051/1000000)⟩, ⟨areaIndex (2,5,8),true,(429121/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(385637/1000000)⟩, ⟨areaIndex (1,5,7),true,(316507/1000000)⟩, ⟨areaIndex (1,4,7),true,(299317/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(35921/125000)⟩, ⟨areaIndex (1,2,4),true,(96979/250000)⟩, ⟨areaIndex (0,5,8),true,(92959/250000)⟩,
   ⟨areaIndex (4,6,8),false,(335059/1000000)⟩, ⟨areaIndex (0,4,7),true,(157999/500000)⟩, ⟨areaIndex (0,2,8),true,(361483/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 46 ⟨areaIndex (2,6,8), areaIndex (1,2,8), areaIndex (1,6,8), (1023/1000)⟩ [1, 58] ⟨areaIndex (1,6,8),true,(75461/500000)⟩, .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [4, 50] ⟨areaIndex (4,6,8),true,(206203/1000000)⟩,
   .regular ⟨.polynomial 48,[85],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[70, 82, 11, 116, 124, 104, 7],⟨areaIndex (1,7,8),true,(14733/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[69, 2, 112, 20, 119, 117],⟨areaIndex (0,3,6),true,(34669/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,2, false⟩,[70, 3, 113, 21, 131, 12, 11],⟨areaIndex (1,2,6),true,(46091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[71, 4, 114, 22, 131, 109, 45],⟨areaIndex (1,3,6),true,(258891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[72, 5, 115, 23, 128, 12, 3],⟨areaIndex (1,6,7),true,(133643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[72, 20, 115, 18, 134, 15, 112],⟨areaIndex (1,2,7),true,(62813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[71, 27, 110, 0, 129, 20, 122],⟨areaIndex (0,7,8),true,(4839/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[71, 43, 109, 4, 72, 62],⟨areaIndex (2,3,6),false,(316479/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[71, 99, 45, 5, 114, 106, 94],⟨areaIndex (3,4,6),true,(32699/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(32699/100000)⟩, ⟨areaIndex (2,3,6),false,(316479/500000)⟩, ⟨areaIndex (0,7,8),true,(4839/31250)⟩,
   ⟨areaIndex (1,2,7),true,(62813/500000)⟩, ⟨areaIndex (1,6,7),true,(133643/1000000)⟩, ⟨areaIndex (1,3,6),true,(258891/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(46091/250000)⟩, ⟨areaIndex (0,3,6),true,(34669/250000)⟩, ⟨areaIndex (1,7,8),true,(14733/125000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,6,8),true,(206203/1000000)⟩, ⟨areaIndex (1,6,8),true,(75461/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[70, 97, 8, 3, 112, 49, 87],⟨areaIndex (4,5,7),true,(106557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[70, 1, 112, 6, 136, 127, 125],⟨areaIndex (0,5,6),true,(31169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[68, 12, 13, 113, 72, 64],⟨areaIndex (2,6,8),false,(86649/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[69, 13, 14, 114, 116, 15, 93],⟨areaIndex (3,6,7),true,(83697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[68, 16, 105, 34, 104, 31, 93],⟨areaIndex (5,6,7),true,(29391/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[69, 97, 20, 109, 143, 142, 141],⟨areaIndex (0,1,8),true,(151291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[7, 2, 105, 36, 144, 143, 140],⟨areaIndex (0,1,7),true,(110943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[69, 43, 104, 108, 137, 30],⟨areaIndex (0,2,7),true,(13977/100000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 10, 105],⟨areaIndex (0,2,8),true,(193809/500000)⟩⟩, .regular ⟨.polynomial 50,[37, 129, 19],⟨areaIndex (0,4,8),true,(412619/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 123, 40],⟨areaIndex (1,2,3),true,(94291/250000)⟩⟩, .regular ⟨.polynomial 0,[17, 122, 56],⟨areaIndex (1,2,4),true,(53103/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(53103/125000)⟩, ⟨areaIndex (1,2,3),true,(94291/250000)⟩, ⟨areaIndex (0,4,8),true,(412619/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(193809/500000)⟩, ⟨areaIndex (0,2,7),true,(13977/100000)⟩, ⟨areaIndex (0,1,7),true,(110943/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(151291/1000000)⟩, ⟨areaIndex (5,6,7),true,(29391/250000)⟩, ⟨areaIndex (3,6,7),true,(83697/500000)⟩,
   ⟨areaIndex (2,6,8),false,(86649/200000)⟩, ⟨areaIndex (0,5,6),true,(31169/200000)⟩, ⟨areaIndex (4,5,7),true,(106557/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 52,[18, 58, 112],⟨areaIndex (1,2,5),true,(50517/125000)⟩⟩, .regular ⟨.polynomial 53,[16, 21, 110],⟨areaIndex (1,2,8),true,(33649/100000)⟩⟩,
   .regular ⟨.polynomial 54,[2, 111, 0, 115, 76],⟨areaIndex (1,2,7),true,(5371/40000)⟩⟩, .regular ⟨.polynomial 55,[152, 122, 142, 4, 84],⟨areaIndex (0,2,3),true,(462173/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[153, 28, 143, 129, 85],⟨areaIndex (0,3,7),true,(165847/1000000)⟩⟩, .regular ⟨.polynomial 56,[62, 104, 32, 106, 38],⟨areaIndex (2,4,5),true,(2312/15625)⟩⟩,
   .regular ⟨.polynomial 12,[130, 25, 107, 155, 129, 144, 98],⟨areaIndex (1,5,6),true,(127267/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 26, 108, 3, 119, 146, 98],⟨areaIndex (2,4,6),true,(9573/62500)⟩⟩,
   .regular ⟨.polynomial 15,[109, 3, 15, 147, 19, 27, 99],⟨areaIndex (4,6,7),true,(5349/40000)⟩⟩, .regular ⟨.polynomial 57,[9, 141, 36, 155, 7, 49, 87],⟨areaIndex (0,2,6),true,(95623/500000)⟩⟩,
   .regular ⟨.polynomial 22,[123, 73, 119, 137, 37, 135, 96],⟨areaIndex (4,7,8),true,(108417/500000)⟩⟩, .regular ⟨.polynomial 23,[54, 74, 120, 137, 37, 136, 97],⟨areaIndex (5,7,8),true,(241247/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(241247/1000000)⟩, ⟨areaIndex (4,7,8),true,(108417/500000)⟩, ⟨areaIndex (0,2,6),true,(95623/500000)⟩,
   ⟨areaIndex (4,6,7),true,(5349/40000)⟩, ⟨areaIndex (2,4,6),true,(9573/62500)⟩, ⟨areaIndex (1,5,6),true,(127267/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(2312/15625)⟩, ⟨areaIndex (0,3,7),true,(165847/1000000)⟩, ⟨areaIndex (0,2,3),true,(462173/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(5371/40000)⟩, ⟨areaIndex (1,2,8),true,(33649/100000)⟩, ⟨areaIndex (1,2,5),true,(50517/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 58,[158, 38, 144, 11, 18, 124, 107],⟨areaIndex (1,6,8),true,(19721/125000)⟩⟩, .regular ⟨.polynomial 59,[162, 126, 152, 10, 161, 55, 94],⟨areaIndex (0,2,7),true,(146991/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[121, 0, 150, 56, 152, 127, 106],⟨areaIndex (2,5,7),true,(59217/500000)⟩⟩, .regular ⟨.polynomial 27,[154, 124, 119, 1, 152, 128, 104],⟨areaIndex (2,3,7),true,(5013/31250)⟩⟩,
   .regular ⟨.polynomial 60,[128, 155, 26, 135, 6, 123, 111],⟨areaIndex (3,4,6),true,(41027/125000)⟩⟩, .regular ⟨.polynomial 29,[166, 118, 155, 140, 164, 0, 97],⟨areaIndex (0,4,6),true,(116759/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 119, 137, 28, 157, 130, 114],⟨areaIndex (3,5,6),true,(344649/1000000)⟩⟩, .regular ⟨.polynomial 62,[46, 29, 21, 131, 22, 120, 115],⟨areaIndex (5,6,8),true,(2687/12500)⟩⟩,
   .regular ⟨.polynomial 32,[169, 9, 159, 40, 168, 122, 101],⟨areaIndex (0,7,8),true,(155987/1000000)⟩⟩, .regular ⟨.polynomial 63,[7, 16, 5],⟨areaIndex (0,2,3),true,(236627/500000)⟩⟩,
   .regular ⟨.polynomial 64,[12, 4, 14],⟨areaIndex (0,2,4),true,(461173/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 2, 132],⟨areaIndex (0,2,8),true,(197989/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(197989/500000)⟩, ⟨areaIndex (0,2,4),true,(461173/1000000)⟩, ⟨areaIndex (0,2,3),true,(236627/500000)⟩,
   ⟨areaIndex (0,7,8),true,(155987/1000000)⟩, ⟨areaIndex (5,6,8),true,(2687/12500)⟩, ⟨areaIndex (3,5,6),true,(344649/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(116759/1000000)⟩, ⟨areaIndex (3,4,6),true,(41027/125000)⟩, ⟨areaIndex (2,3,7),true,(5013/31250)⟩,
   ⟨areaIndex (2,5,7),true,(59217/500000)⟩, ⟨areaIndex (0,2,7),true,(146991/1000000)⟩, ⟨areaIndex (1,6,8),true,(19721/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 36,[6, 156, 46],⟨areaIndex (0,4,8),true,(207981/500000)⟩⟩, .regular ⟨.polynomial 36,[7, 114, 157],⟨areaIndex (4,6,8),false,(82929/250000)⟩⟩,
   .regular ⟨.polynomial 37,[36, 158, 6],⟨areaIndex (0,5,8),true,(92761/200000)⟩⟩, .regular ⟨.polynomial 38,[45, 150, 19],⟨areaIndex (1,2,4),true,(107633/250000)⟩⟩,
   .regular ⟨.polynomial 65,[46, 21, 140],⟨areaIndex (1,2,5),true,(404631/1000000)⟩⟩, .regular ⟨.polynomial 39,[26, 49, 138],⟨areaIndex (1,2,8),true,(345139/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[153, 46, 21],⟨areaIndex (1,4,7),true,(22523/62500)⟩⟩, .regular ⟨.polynomial 41,[24, 47, 38],⟨areaIndex (1,5,7),true,(189237/500000)⟩⟩,
   .regular ⟨.polynomial 42,[145, 141, 21],⟨areaIndex (2,4,8),true,(201417/500000)⟩⟩, .regular ⟨.polynomial 43,[18, 142, 21],⟨areaIndex (2,5,8),true,(452681/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[138, 136, 23],⟨areaIndex (3,4,7),true,(201417/500000)⟩⟩, .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [2, 44] ⟨areaIndex (4,6,8),true,(29029/125000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(29029/125000)⟩, ⟨areaIndex (3,4,7),true,(201417/500000)⟩, ⟨areaIndex (2,5,8),true,(452681/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(201417/500000)⟩, ⟨areaIndex (1,5,7),true,(189237/500000)⟩, ⟨areaIndex (1,4,7),true,(22523/62500)⟩,
   ⟨areaIndex (1,2,8),true,(345139/1000000)⟩, ⟨areaIndex (1,2,5),true,(404631/1000000)⟩, ⟨areaIndex (1,2,4),true,(107633/250000)⟩,
   ⟨areaIndex (0,5,8),true,(92761/200000)⟩, ⟨areaIndex (4,6,8),false,(82929/250000)⟩, ⟨areaIndex (0,4,8),true,(207981/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[131, 148, 46, 26, 175, 155, 143],⟨areaIndex (3,4,6),true,(175347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[129, 141, 12, 174, 42, 162, 6],⟨areaIndex (1,7,8),true,(63403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[130, 142, 13, 175, 16, 157],⟨areaIndex (2,3,8),true,(138307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[128, 3, 171, 21, 178, 176],⟨areaIndex (0,3,6),true,(557/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,3,7, true⟩,[129, 4, 172, 22, 35, 5, 142],⟨areaIndex (3,6,7),true,(88729/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[128, 21, 173, 51, 191, 12, 11],⟨areaIndex (1,2,6),true,(104483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[129, 22, 174, 52, 47, 10, 4],⟨areaIndex (1,6,7),true,(787/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[129, 27, 168, 40, 189, 33, 3],⟨areaIndex (0,6,7),true,(15249/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[130, 28, 169, 41, 50, 20, 181],⟨areaIndex (0,7,8),true,(32779/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[131, 29, 170, 42, 169, 39, 152],⟨areaIndex (4,5,7),true,(107997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[131, 38, 169, 4, 132, 122],⟨areaIndex (2,3,6),false,(629831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[131, 159, 40, 5, 16, 160, 1],⟨areaIndex (4,6,7),true,(353/2500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(353/2500)⟩, ⟨areaIndex (2,3,6),false,(629831/1000000)⟩, ⟨areaIndex (4,5,7),true,(107997/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(32779/200000)⟩, ⟨areaIndex (0,6,7),true,(15249/125000)⟩, ⟨areaIndex (1,6,7),true,(787/5000)⟩,
   ⟨areaIndex (1,2,6),true,(104483/500000)⟩, ⟨areaIndex (3,6,7),true,(88729/500000)⟩, ⟨areaIndex (0,3,6),true,(557/4000)⟩,
   ⟨areaIndex (2,3,8),true,(138307/1000000)⟩, ⟨areaIndex (1,7,8),true,(63403/500000)⟩, ⟨areaIndex (3,4,6),true,(175347/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[130, 157, 10, 45, 172, 42, 147],⟨areaIndex (4,5,7),true,(22083/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[127, 13, 36, 172, 131, 123],⟨areaIndex (2,6,8),false,(431801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[126, 15, 163, 34, 162, 31, 151],⟨areaIndex (5,6,7),true,(24113/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[127, 155, 18, 12, 137, 136],⟨areaIndex (1,2,8),false,(493937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[73, 155, 18, 13, 202, 201, 199],⟨areaIndex (0,1,8),true,(153951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[6, 12, 164, 37, 203, 202, 199],⟨areaIndex (0,1,7),true,(13879/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[128, 43, 163, 167, 31, 30],⟨areaIndex (0,2,7),true,(151179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[129, 44, 164, 168, 27, 25],⟨areaIndex (1,2,7),true,(17101/125000)⟩⟩,
   .regular ⟨.polynomial 66,[1, 51, 40],⟨areaIndex (0,2,3),true,(238721/500000)⟩⟩, .regular ⟨.polynomial 49,[2, 12, 166],⟨areaIndex (0,2,8),true,(204037/500000)⟩⟩,
   .regular ⟨.polynomial 50,[40, 190, 22],⟨areaIndex (0,4,8),true,(441991/1000000)⟩⟩, .regular ⟨.polynomial 67,[69, 15, 8],⟨areaIndex (0,5,7),true,(199201/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(199201/500000)⟩, ⟨areaIndex (0,4,8),true,(441991/1000000)⟩, ⟨areaIndex (0,2,8),true,(204037/500000)⟩,
   ⟨areaIndex (0,2,3),true,(238721/500000)⟩, ⟨areaIndex (1,2,7),true,(17101/125000)⟩, ⟨areaIndex (0,2,7),true,(151179/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(13879/125000)⟩, ⟨areaIndex (0,1,8),true,(153951/1000000)⟩, ⟨areaIndex (1,2,8),false,(493937/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(24113/200000)⟩, ⟨areaIndex (2,6,8),false,(431801/1000000)⟩, ⟨areaIndex (4,5,7),true,(22083/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 0,[18, 183, 52],⟨areaIndex (1,2,4),true,(227567/500000)⟩⟩, .regular ⟨.polynomial 53,[5, 23, 170],⟨areaIndex (1,2,8),true,(178307/500000)⟩⟩,
   .regular ⟨.polynomial 68,[185, 19, 14],⟨areaIndex (1,4,7),true,(979/2500)⟩⟩, .regular ⟨.polynomial 54,[2, 172, 1, 176, 137],⟨areaIndex (1,2,7),true,(143171/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[213, 29, 203, 189, 145],⟨areaIndex (0,3,7),true,(170007/1000000)⟩⟩, .regular ⟨.polynomial 56,[57, 164, 32, 166, 39],⟨areaIndex (2,4,5),true,(3897/25000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 198, 33, 212, 4, 48, 144],⟨areaIndex (0,2,6),true,(204541/1000000)⟩⟩, .regular ⟨.polynomial 69,[1, 199, 168, 9, 179, 8, 154],⟨areaIndex (2,4,6),true,(79449/500000)⟩⟩,
   .regular ⟨.polynomial 22,[181, 131, 177, 195, 35, 193, 154],⟨areaIndex (4,7,8),true,(43971/200000)⟩⟩, .regular ⟨.polynomial 23,[54, 132, 178, 195, 35, 194, 155],⟨areaIndex (5,7,8),true,(61493/250000)⟩⟩,
   .regular ⟨.polynomial 70,[206, 27, 21, 216, 10, 193, 160],⟨areaIndex (1,5,6),true,(31947/250000)⟩⟩, .regular ⟨.polynomial 71,[217, 38, 203, 10, 18, 3, 167],⟨areaIndex (1,6,8),true,(166593/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(166593/1000000)⟩, ⟨areaIndex (1,5,6),true,(31947/250000)⟩, ⟨areaIndex (5,7,8),true,(61493/250000)⟩,
   ⟨areaIndex (4,7,8),true,(43971/200000)⟩, ⟨areaIndex (2,4,6),true,(79449/500000)⟩, ⟨areaIndex (0,2,6),true,(204541/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(3897/25000)⟩, ⟨areaIndex (0,3,7),true,(170007/1000000)⟩, ⟨areaIndex (1,2,7),true,(143171/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(979/2500)⟩, ⟨areaIndex (1,2,8),true,(178307/500000)⟩, ⟨areaIndex (1,2,4),true,(227567/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 59,[221, 185, 211, 8, 220, 56, 153],⟨areaIndex (0,2,7),true,(77083/500000)⟩⟩, .regular ⟨.polynomial 27,[212, 182, 177, 0, 210, 186, 162],⟨areaIndex (2,3,7),true,(10103/62500)⟩⟩,
   .regular ⟨.polynomial 72,[210, 183, 173, 1, 47, 187, 163],⟨areaIndex (2,5,7),true,(122111/1000000)⟩⟩, .regular ⟨.polynomial 73,[223, 177, 12, 212, 21, 179, 165],⟨areaIndex (1,3,8),true,(117629/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[225, 177, 214, 199, 223, 39, 156],⟨areaIndex (0,4,6),true,(118881/1000000)⟩⟩, .regular ⟨.polynomial 61,[20, 178, 196, 87, 216, 189, 173],⟨areaIndex (3,5,6),true,(173459/500000)⟩⟩,
   .regular ⟨.polynomial 62,[45, 88, 19, 190, 20, 179, 174],⟨areaIndex (5,6,8),true,(28331/125000)⟩⟩, .regular ⟨.polynomial 63,[6, 14, 5],⟨areaIndex (0,2,3),true,(485821/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 3, 12],⟨areaIndex (0,2,4),true,(6029/12500)⟩⟩, .regular ⟨.polynomial 34,[8, 36, 190],⟨areaIndex (0,2,8),true,(411061/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 214, 46],⟨areaIndex (0,4,8),true,(444113/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 172, 215],⟨areaIndex (4,6,8),false,(164797/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,6,8),false,(164797/500000)⟩, ⟨areaIndex (0,4,8),true,(444113/1000000)⟩, ⟨areaIndex (0,2,8),true,(411061/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(6029/12500)⟩, ⟨areaIndex (0,2,3),true,(485821/1000000)⟩, ⟨areaIndex (5,6,8),true,(28331/125000)⟩,
   ⟨areaIndex (3,5,6),true,(173459/500000)⟩, ⟨areaIndex (0,4,6),true,(118881/1000000)⟩, ⟨areaIndex (1,3,8),true,(117629/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(122111/1000000)⟩, ⟨areaIndex (2,3,7),true,(10103/62500)⟩, ⟨areaIndex (0,2,7),true,(77083/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[94, 216, 5],⟨areaIndex (0,5,8),true,(475493/1000000)⟩⟩, .regular ⟨.polynomial 38,[43, 208, 17],⟨areaIndex (1,2,4),true,(7201/15625)⟩⟩,
   .regular ⟨.polynomial 65,[44, 15, 198],⟨areaIndex (1,2,5),true,(214877/500000)⟩⟩, .regular ⟨.polynomial 39,[23, 49, 196],⟨areaIndex (1,2,8),true,(362977/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[211, 16, 52],⟨areaIndex (1,4,8),true,(19673/40000)⟩⟩, .regular ⟨.polynomial 42,[202, 198, 20],⟨areaIndex (2,4,8),true,(81171/200000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 199, 20],⟨areaIndex (2,5,8),true,(461083/1000000)⟩⟩, .regular ⟨.polynomial 45,[195, 193, 22],⟨areaIndex (3,4,7),true,(81171/200000)⟩⟩,
   .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [2, 42] ⟨areaIndex (4,6,8),true,(117273/500000)⟩, .regular ⟨.polynomial 75,[27],⟨areaIndex (2,3,4),false,(21103/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[187, 203, 49, 21, 230, 28, 193],⟨areaIndex (4,5,7),true,(110447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[187, 199, 12, 232, 41, 220, 32],⟨areaIndex (1,7,8),true,(130517/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(130517/1000000)⟩, ⟨areaIndex (4,5,7),true,(110447/1000000)⟩, ⟨areaIndex (2,3,4),false,(21103/25000)⟩,
   ⟨areaIndex (4,6,8),true,(117273/500000)⟩, ⟨areaIndex (3,4,7),true,(81171/200000)⟩, ⟨areaIndex (2,5,8),true,(461083/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(81171/200000)⟩, ⟨areaIndex (1,4,8),true,(19673/40000)⟩, ⟨areaIndex (1,2,8),true,(362977/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(214877/500000)⟩, ⟨areaIndex (1,2,4),true,(7201/15625)⟩, ⟨areaIndex (0,5,8),true,(475493/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[188, 200, 13, 233, 16, 215],⟨areaIndex (2,3,8),true,(34949/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[186, 4, 229, 20, 236, 234],⟨areaIndex (0,3,6),true,(27923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[187, 5, 230, 21, 44, 35, 2],⟨areaIndex (1,6,7),true,(81749/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[186, 20, 231, 109, 249, 12, 11],⟨areaIndex (1,2,6),true,(27207/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[186, 26, 225, 36, 246, 33, 2],⟨areaIndex (0,6,7),true,(31301/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[187, 27, 226, 37, 48, 19, 238],⟨areaIndex (0,7,8),true,(167493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[187, 34, 225, 2, 188, 8],⟨areaIndex (2,3,6),false,(311953/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[187, 215, 32, 3, 40, 216, 8],⟨areaIndex (4,6,7),true,(147343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[52, 213, 8, 40, 228, 38, 203],⟨areaIndex (4,5,7),true,(112933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[186, 209, 16, 29, 191, 190],⟨areaIndex (1,2,8),false,(15393/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[184, 13, 34, 229, 0, 180],⟨areaIndex (2,6,8),false,(430973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[185, 14, 35, 230, 232, 15, 209],⟨areaIndex (3,6,7),true,(22599/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(22599/125000)⟩, ⟨areaIndex (2,6,8),false,(430973/1000000)⟩, ⟨areaIndex (1,2,8),false,(15393/31250)⟩,
   ⟨areaIndex (4,5,7),true,(112933/1000000)⟩, ⟨areaIndex (4,6,7),true,(147343/1000000)⟩, ⟨areaIndex (2,3,6),false,(311953/500000)⟩,
   ⟨areaIndex (0,7,8),true,(167493/1000000)⟩, ⟨areaIndex (0,6,7),true,(31301/250000)⟩, ⟨areaIndex (1,2,6),true,(27207/125000)⟩,
   ⟨areaIndex (1,6,7),true,(81749/500000)⟩, ⟨areaIndex (0,3,6),true,(27923/200000)⟩, ⟨areaIndex (2,3,8),true,(34949/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[14, 16, 221, 34, 220, 30, 209],⟨areaIndex (5,6,7),true,(4839/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[130, 212, 18, 12, 259, 258, 256],⟨areaIndex (0,1,8),true,(77541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[7, 2, 221, 36, 260, 259, 256],⟨areaIndex (0,1,7),true,(111203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[185, 42, 220, 224, 30, 29],⟨areaIndex (0,2,7),true,(157569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[186, 43, 221, 225, 26, 24],⟨areaIndex (1,2,7),true,(18163/125000)⟩⟩, .regular ⟨.polynomial 66,[1, 48, 39],⟨areaIndex (0,2,3),true,(61153/125000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 12, 223],⟨areaIndex (0,2,8),true,(209031/500000)⟩⟩, .regular ⟨.polynomial 50,[38, 247, 22],⟨areaIndex (0,4,8),true,(446427/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[126, 15, 7],⟨areaIndex (0,5,7),true,(50253/125000)⟩⟩, .regular ⟨.polynomial 0,[17, 240, 49],⟨areaIndex (1,2,4),true,(234777/500000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 22, 227],⟨areaIndex (1,2,8),true,(368821/1000000)⟩⟩, .regular ⟨.polynomial 68,[242, 20, 15],⟨areaIndex (1,4,7),true,(403841/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(403841/1000000)⟩, ⟨areaIndex (1,2,8),true,(368821/1000000)⟩, ⟨areaIndex (1,2,4),true,(234777/500000)⟩,
   ⟨areaIndex (0,5,7),true,(50253/125000)⟩, ⟨areaIndex (0,4,8),true,(446427/1000000)⟩, ⟨areaIndex (0,2,8),true,(209031/500000)⟩,
   ⟨areaIndex (0,2,3),true,(61153/125000)⟩, ⟨areaIndex (1,2,7),true,(18163/125000)⟩, ⟨areaIndex (0,2,7),true,(157569/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(111203/1000000)⟩, ⟨areaIndex (0,1,8),true,(77541/500000)⟩, ⟨areaIndex (5,6,7),true,(4839/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 3,[39, 229, 5, 233, 194],⟨areaIndex (0,2,7),true,(158803/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 230, 2, 234, 195],⟨areaIndex (1,2,7),true,(147867/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[54, 221, 32, 223, 38],⟨areaIndex (2,4,5),true,(159353/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 232, 27, 236, 206],⟨areaIndex (4,7,8),true,(222161/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[6, 256, 34, 270, 5, 47, 202],⟨areaIndex (0,2,6),true,(13187/62500)⟩⟩, .regular ⟨.polynomial 69,[2, 257, 226, 10, 237, 9, 212],⟨areaIndex (2,4,6),true,(6469/40000)⟩⟩,
   .regular ⟨.polynomial 23,[51, 50, 235, 252, 35, 251, 212],⟨areaIndex (5,7,8),true,(249239/1000000)⟩⟩, .regular ⟨.polynomial 70,[263, 28, 22, 273, 10, 250, 217],⟨areaIndex (1,5,6),true,(26027/200000)⟩⟩,
   .regular ⟨.polynomial 71,[274, 38, 260, 10, 18, 2, 224],⟨areaIndex (1,6,8),true,(170173/1000000)⟩⟩, .regular ⟨.polynomial 27,[268, 238, 233, 8, 266, 242, 218],⟨areaIndex (2,3,7),true,(40611/250000)⟩⟩,
   .regular ⟨.polynomial 72,[266, 239, 229, 9, 45, 243, 219],⟨areaIndex (2,5,7),true,(24983/200000)⟩⟩, .regular ⟨.polynomial 76,[281, 39, 50, 256, 279, 1, 216],⟨areaIndex (0,3,7),true,(86161/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(86161/500000)⟩, ⟨areaIndex (2,5,7),true,(24983/200000)⟩, ⟨areaIndex (2,3,7),true,(40611/250000)⟩,
   ⟨areaIndex (1,6,8),true,(170173/1000000)⟩, ⟨areaIndex (1,5,6),true,(26027/200000)⟩, ⟨areaIndex (5,7,8),true,(249239/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(6469/40000)⟩, ⟨areaIndex (0,2,6),true,(13187/62500)⟩, ⟨areaIndex (4,7,8),true,(222161/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(159353/1000000)⟩, ⟨areaIndex (1,2,7),true,(147867/1000000)⟩, ⟨areaIndex (0,2,7),true,(158803/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 73,[280, 234, 12, 269, 21, 236, 222],⟨areaIndex (1,3,8),true,(12001/100000)⟩⟩, .regular ⟨.polynomial 77,[15, 235, 246, 0, 11, 237, 212],⟨areaIndex (2,3,8),true,(143363/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[20, 235, 253, 144, 273, 246, 230],⟨areaIndex (3,5,6),true,(348669/1000000)⟩⟩, .regular ⟨.polynomial 62,[45, 145, 19, 247, 20, 236, 231],⟨areaIndex (5,6,8),true,(28693/125000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 59, 10],⟨areaIndex (0,2,4),true,(245799/500000)⟩⟩, .regular ⟨.polynomial 34,[16, 35, 246],⟨areaIndex (0,2,8),true,(13103/31250)⟩⟩,
   .regular ⟨.polynomial 37,[148, 270, 2],⟨areaIndex (0,5,8),true,(478389/1000000)⟩⟩, .regular ⟨.polynomial 38,[39, 262, 13],⟨areaIndex (1,2,4),true,(472381/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[40, 12, 252],⟨areaIndex (1,2,5),true,(440791/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 45, 250],⟨areaIndex (1,2,8),true,(46423/125000)⟩⟩,
   .regular ⟨.polynomial 74,[265, 13, 49],⟨areaIndex (1,4,8),true,(497719/1000000)⟩⟩, .regular ⟨.polynomial 42,[256, 252, 19],⟨areaIndex (2,4,8),true,(408161/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(408161/1000000)⟩, ⟨areaIndex (1,4,8),true,(497719/1000000)⟩, ⟨areaIndex (1,2,8),true,(46423/125000)⟩,
   ⟨areaIndex (1,2,5),true,(440791/1000000)⟩, ⟨areaIndex (1,2,4),true,(472381/1000000)⟩, ⟨areaIndex (0,5,8),true,(478389/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(13103/31250)⟩, ⟨areaIndex (0,2,4),true,(245799/500000)⟩, ⟨areaIndex (5,6,8),true,(28693/125000)⟩,
   ⟨areaIndex (3,5,6),true,(348669/1000000)⟩, ⟨areaIndex (2,3,8),true,(143363/1000000)⟩, ⟨areaIndex (1,3,8),true,(12001/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[13, 253, 17],⟨areaIndex (2,5,8),true,(233577/500000)⟩⟩, .regular ⟨.polynomial 45,[249, 247, 21],⟨areaIndex (3,4,7),true,(408161/1000000)⟩⟩,
   .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [2, 39] ⟨areaIndex (4,6,8),true,(236209/1000000)⟩, .regular ⟨.polynomial 75,[24],⟨areaIndex (2,3,4),false,(840647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[240, 252, 32, 285, 37, 273, 28],⟨areaIndex (1,7,8),true,(32997/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[238, 2, 281, 72, 38, 29, 0],⟨areaIndex (1,6,7),true,(166027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[237, 14, 282, 160, 300, 9, 8],⟨areaIndex (1,2,6),true,(27703/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[237, 21, 276, 29, 297, 26, 53],⟨areaIndex (0,6,7),true,(126751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[238, 22, 277, 30, 42, 14, 289],⟨areaIndex (0,7,8),true,(84689/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[238, 27, 276, 2, 239, 5],⟨areaIndex (2,3,6),false,(77553/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[238, 266, 26, 3, 34, 267, 49],⟨areaIndex (4,6,7),true,(15037/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[49, 264, 6, 33, 279, 32, 254],⟨areaIndex (4,5,7),true,(57053/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(57053/500000)⟩, ⟨areaIndex (4,6,7),true,(15037/100000)⟩, ⟨areaIndex (2,3,6),false,(77553/125000)⟩,
   ⟨areaIndex (0,7,8),true,(84689/500000)⟩, ⟨areaIndex (0,6,7),true,(126751/1000000)⟩, ⟨areaIndex (1,2,6),true,(27703/125000)⟩,
   ⟨areaIndex (1,6,7),true,(166027/1000000)⟩, ⟨areaIndex (1,7,8),true,(32997/250000)⟩, ⟨areaIndex (2,3,4),false,(840647/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(236209/1000000)⟩, ⟨areaIndex (3,4,7),true,(408161/1000000)⟩, ⟨areaIndex (2,5,8),true,(233577/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[237, 260, 13, 23, 242, 241],⟨areaIndex (1,2,8),false,(61527/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[235, 10, 28, 280, 0, 231],⟨areaIndex (2,6,8),false,(107683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[236, 11, 29, 281, 283, 12, 260],⟨areaIndex (3,6,7),true,(9167/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[11, 13, 272, 29, 271, 24, 260],⟨areaIndex (5,6,7),true,(30321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[181, 263, 15, 26, 310, 309, 307],⟨areaIndex (0,1,8),true,(155899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[7, 2, 272, 31, 311, 310, 307],⟨areaIndex (0,1,7),true,(22261/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[236, 38, 271, 275, 25, 24],⟨areaIndex (0,2,7),true,(160657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[237, 39, 272, 276, 23, 21],⟨areaIndex (1,2,7),true,(74409/500000)⟩⟩,
   .regular ⟨.polynomial 66,[1, 32, 34],⟨areaIndex (0,2,3),true,(495423/1000000)⟩⟩, .regular ⟨.polynomial 49,[2, 12, 274],⟨areaIndex (0,2,8),true,(84607/200000)⟩⟩,
   .regular ⟨.polynomial 50,[89, 298, 19],⟨areaIndex (0,4,8),true,(44809/100000)⟩⟩, .regular ⟨.polynomial 67,[177, 15, 7],⟨areaIndex (0,5,7),true,(10097/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(10097/25000)⟩, ⟨areaIndex (0,4,8),true,(44809/100000)⟩, ⟨areaIndex (0,2,8),true,(84607/200000)⟩,
   ⟨areaIndex (0,2,3),true,(495423/1000000)⟩, ⟨areaIndex (1,2,7),true,(74409/500000)⟩, ⟨areaIndex (0,2,7),true,(160657/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(22261/200000)⟩, ⟨areaIndex (0,1,8),true,(155899/1000000)⟩, ⟨areaIndex (5,6,7),true,(30321/250000)⟩,
   ⟨areaIndex (3,6,7),true,(9167/50000)⟩, ⟨areaIndex (2,6,8),false,(107683/250000)⟩, ⟨areaIndex (1,2,8),false,(61527/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 0,[17, 291, 42],⟨areaIndex (1,2,4),true,(476349/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 20, 278],⟨areaIndex (1,2,8),true,(186903/500000)⟩⟩,
   .regular ⟨.polynomial 68,[293, 20, 15],⟨areaIndex (1,4,7),true,(409397/1000000)⟩⟩, .regular ⟨.polynomial 3,[34, 280, 5, 284, 245],⟨areaIndex (0,2,7),true,(161317/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 281, 2, 285, 246],⟨areaIndex (1,2,7),true,(29989/200000)⟩⟩, .regular ⟨.polynomial 56,[47, 272, 29, 274, 89],⟨areaIndex (2,4,5),true,(80401/500000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 283, 25, 287, 257],⟨areaIndex (4,7,8),true,(112541/500000)⟩⟩, .regular ⟨.polynomial 57,[6, 307, 31, 321, 5, 98, 253],⟨areaIndex (0,2,6),true,(26677/125000)⟩⟩,
   .regular ⟨.polynomial 69,[2, 308, 277, 10, 288, 9, 263],⟨areaIndex (2,4,6),true,(81501/500000)⟩⟩, .regular ⟨.polynomial 23,[46, 44, 286, 303, 32, 302, 263],⟨areaIndex (5,7,8),true,(251491/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[314, 28, 22, 324, 10, 301, 268],⟨areaIndex (1,5,6),true,(65601/500000)⟩⟩, .regular ⟨.polynomial 71,[325, 35, 311, 10, 18, 2, 275],⟨areaIndex (1,6,8),true,(86027/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(86027/500000)⟩, ⟨areaIndex (1,5,6),true,(65601/500000)⟩, ⟨areaIndex (5,7,8),true,(251491/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(81501/500000)⟩, ⟨areaIndex (0,2,6),true,(26677/125000)⟩, ⟨areaIndex (4,7,8),true,(112541/500000)⟩,
   ⟨areaIndex (2,4,5),true,(80401/500000)⟩, ⟨areaIndex (1,2,7),true,(29989/200000)⟩, ⟨areaIndex (0,2,7),true,(161317/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(409397/1000000)⟩, ⟨areaIndex (1,2,8),true,(186903/500000)⟩, ⟨areaIndex (1,2,4),true,(476349/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[319, 289, 284, 8, 317, 293, 269],⟨areaIndex (2,3,7),true,(40719/250000)⟩⟩, .regular ⟨.polynomial 72,[317, 290, 280, 9, 42, 294, 270],⟨areaIndex (2,5,7),true,(31461/250000)⟩⟩,
   .regular ⟨.polynomial 76,[332, 36, 45, 307, 330, 1, 267],⟨areaIndex (0,3,7),true,(174249/1000000)⟩⟩, .regular ⟨.polynomial 73,[331, 285, 12, 320, 21, 287, 273],⟨areaIndex (1,3,8),true,(24219/200000)⟩⟩,
   .regular ⟨.polynomial 77,[15, 286, 297, 0, 11, 288, 263],⟨areaIndex (2,3,8),true,(145299/1000000)⟩⟩, .regular ⟨.polynomial 78,[332, 30, 17, 308, 23, 286, 262],⟨areaIndex (0,4,6),true,(119369/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[21, 287, 305, 196, 325, 298, 282],⟨areaIndex (3,5,6),true,(34959/100000)⟩⟩, .regular ⟨.polynomial 62,[43, 197, 20, 299, 21, 288, 283],⟨areaIndex (5,6,8),true,(3611/15625)⟩⟩,
   .regular ⟨.polynomial 64,[12, 2, 11],⟨areaIndex (0,2,4),true,(495787/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 36, 298],⟨areaIndex (0,2,8),true,(84739/200000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 322, 43],⟨areaIndex (0,4,8),true,(224289/500000)⟩⟩, .regular ⟨.polynomial 38,[40, 314, 14],⟨areaIndex (1,2,4),true,(238813/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(238813/500000)⟩, ⟨areaIndex (0,4,8),true,(224289/500000)⟩, ⟨areaIndex (0,2,8),true,(84739/200000)⟩,
   ⟨areaIndex (0,2,4),true,(495787/1000000)⟩, ⟨areaIndex (5,6,8),true,(3611/15625)⟩, ⟨areaIndex (3,5,6),true,(34959/100000)⟩,
   ⟨areaIndex (0,4,6),true,(119369/1000000)⟩, ⟨areaIndex (2,3,8),true,(145299/1000000)⟩, ⟨areaIndex (1,3,8),true,(24219/200000)⟩,
   ⟨areaIndex (0,3,7),true,(174249/1000000)⟩, ⟨areaIndex (2,5,7),true,(31461/250000)⟩, ⟨areaIndex (2,3,7),true,(40719/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 65,[41, 13, 304],⟨areaIndex (1,2,5),true,(222913/500000)⟩⟩, .regular ⟨.polynomial 39,[20, 44, 302],⟨areaIndex (1,2,8),true,(374933/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[317, 14, 47],⟨areaIndex (1,4,8),true,(501263/1000000)⟩⟩, .regular ⟨.polynomial 74,[318, 273, 15],⟨areaIndex (4,6,8),false,(32861/100000)⟩⟩,
   .regular ⟨.polynomial 42,[309, 305, 21],⟨areaIndex (2,4,8),true,(205541/500000)⟩⟩, .regular ⟨.polynomial 43,[15, 306, 19],⟨areaIndex (2,5,8),true,(94067/200000)⟩⟩,
   .regular ⟨.polynomial 45,[302, 300, 23],⟨areaIndex (3,4,7),true,(205541/500000)⟩⟩, .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [2, 41] ⟨areaIndex (4,6,8),true,(59499/250000)⟩,
   .regular ⟨.polynomial 75,[26],⟨areaIndex (2,3,4),false,(419599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[293, 305, 10, 338, 39, 326, 30],⟨areaIndex (1,7,8),true,(66329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[291, 2, 334, 16, 341, 339],⟨areaIndex (0,3,6),true,(69849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[292, 3, 335, 17, 41, 32, 1],⟨areaIndex (1,6,7),true,(16721/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(16721/100000)⟩, ⟨areaIndex (0,3,6),true,(69849/500000)⟩, ⟨areaIndex (1,7,8),true,(66329/500000)⟩,
   ⟨areaIndex (2,3,4),false,(419599/500000)⟩, ⟨areaIndex (4,6,8),true,(59499/250000)⟩, ⟨areaIndex (3,4,7),true,(205541/500000)⟩,
   ⟨areaIndex (2,5,8),true,(94067/200000)⟩, ⟨areaIndex (2,4,8),true,(205541/500000)⟩, ⟨areaIndex (4,6,8),false,(32861/100000)⟩,
   ⟨areaIndex (1,4,8),true,(501263/1000000)⟩, ⟨areaIndex (1,2,8),true,(374933/1000000)⟩, ⟨areaIndex (1,2,5),true,(222913/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[291, 16, 336, 214, 354, 11, 10],⟨areaIndex (1,2,6),true,(223359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[291, 24, 330, 32, 351, 29, 2],⟨areaIndex (0,6,7),true,(127383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[292, 25, 331, 33, 45, 16, 343],⟨areaIndex (0,7,8),true,(170453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[292, 30, 330, 2, 293, 6],⟨areaIndex (2,3,6),false,(61893/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[292, 320, 29, 3, 37, 321, 52],⟨areaIndex (4,6,7),true,(15177/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[52, 318, 7, 36, 333, 35, 308],⟨areaIndex (4,5,7),true,(57301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[291, 314, 15, 26, 296, 295],⟨areaIndex (1,2,8),false,(123/250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[289, 11, 31, 334, 0, 285],⟨areaIndex (2,6,8),false,(21527/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[290, 12, 32, 335, 337, 13, 314],⟨areaIndex (3,6,7),true,(37037/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[12, 14, 326, 32, 325, 26, 314],⟨areaIndex (5,6,7),true,(24287/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[235, 317, 16, 29, 364, 363, 361],⟨areaIndex (0,1,8),true,(19541/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[7, 2, 326, 34, 365, 364, 361],⟨areaIndex (0,1,7),true,(2227/20000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(2227/20000)⟩, ⟨areaIndex (0,1,8),true,(19541/125000)⟩, ⟨areaIndex (5,6,7),true,(24287/200000)⟩,
   ⟨areaIndex (3,6,7),true,(37037/200000)⟩, ⟨areaIndex (2,6,8),false,(21527/50000)⟩, ⟨areaIndex (1,2,8),false,(123/250)⟩,
   ⟨areaIndex (4,5,7),true,(57301/500000)⟩, ⟨areaIndex (4,6,7),true,(15177/100000)⟩, ⟨areaIndex (2,3,6),false,(61893/100000)⟩,
   ⟨areaIndex (0,7,8),true,(170453/1000000)⟩, ⟨areaIndex (0,6,7),true,(127383/1000000)⟩, ⟨areaIndex (1,2,6),true,(223359/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[290, 41, 325, 329, 27, 26],⟨areaIndex (0,2,7),true,(40543/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[291, 42, 326, 330, 25, 23],⟨areaIndex (1,2,7),true,(150369/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[1, 35, 37],⟨areaIndex (0,2,3),true,(499297/1000000)⟩⟩, .regular ⟨.polynomial 49,[2, 12, 328],⟨areaIndex (0,2,8),true,(681/1600)⟩⟩,
   .regular ⟨.polynomial 50,[34, 352, 20],⟨areaIndex (0,4,8),true,(90073/200000)⟩⟩, .regular ⟨.polynomial 67,[231, 15, 7],⟨areaIndex (0,5,7),true,(404663/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[17, 345, 45],⟨areaIndex (1,2,4),true,(479361/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 21, 332],⟨areaIndex (1,2,8),true,(376027/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[347, 20, 15],⟨areaIndex (1,4,7),true,(20599/50000)⟩⟩, .regular ⟨.polynomial 79,[348, 45, 25],⟨areaIndex (1,4,8),true,(10061/20000)⟩⟩,
   .regular ⟨.polynomial 3,[37, 335, 6, 339, 300],⟨areaIndex (0,2,7),true,(10157/62500)⟩⟩, .regular ⟨.polynomial 54,[4, 336, 3, 340, 301],⟨areaIndex (1,2,7),true,(37717/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(37717/250000)⟩, ⟨areaIndex (0,2,7),true,(10157/62500)⟩, ⟨areaIndex (1,4,8),true,(10061/20000)⟩,
   ⟨areaIndex (1,4,7),true,(20599/50000)⟩, ⟨areaIndex (1,2,8),true,(376027/1000000)⟩, ⟨areaIndex (1,2,4),true,(479361/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(404663/1000000)⟩, ⟨areaIndex (0,4,8),true,(90073/200000)⟩, ⟨areaIndex (0,2,8),true,(681/1600)⟩,
   ⟨areaIndex (0,2,3),true,(499297/1000000)⟩, ⟨areaIndex (1,2,7),true,(150369/1000000)⟩, ⟨areaIndex (0,2,7),true,(40543/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 56,[51, 327, 31, 329, 32],⟨areaIndex (2,4,5),true,(162471/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 338, 27, 342, 312],⟨areaIndex (4,7,8),true,(45287/200000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 362, 33, 376, 6, 44, 308],⟨areaIndex (0,2,6),true,(2151/10000)⟩⟩, .regular ⟨.polynomial 69,[2, 363, 332, 11, 343, 10, 318],⟨areaIndex (2,4,6),true,(82017/500000)⟩⟩,
   .regular ⟨.polynomial 70,[368, 28, 22, 378, 10, 355, 322],⟨areaIndex (1,5,6),true,(65837/500000)⟩⟩, .regular ⟨.polynomial 71,[379, 36, 365, 10, 18, 1, 329],⟨areaIndex (1,6,8),true,(86653/500000)⟩⟩,
   .regular ⟨.polynomial 27,[373, 343, 338, 7, 371, 347, 323],⟨areaIndex (2,3,7),true,(163081/1000000)⟩⟩, .regular ⟨.polynomial 76,[385, 36, 46, 360, 383, 0, 320],⟨areaIndex (0,3,7),true,(175421/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[384, 338, 11, 373, 20, 340, 326],⟨areaIndex (1,3,8),true,(121599/1000000)⟩⟩, .regular ⟨.polynomial 78,[384, 28, 15, 360, 21, 338, 314],⟨areaIndex (0,4,6),true,(14971/125000)⟩⟩,
   .regular ⟨.polynomial 61,[19, 339, 357, 248, 377, 350, 334],⟨areaIndex (3,5,6),true,(175083/500000)⟩⟩, .regular ⟨.polynomial 31,[42, 6, 13, 351, 15, 340, 324],⟨areaIndex (5,6,8),true,(58207/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(58207/250000)⟩, ⟨areaIndex (3,5,6),true,(175083/500000)⟩, ⟨areaIndex (0,4,6),true,(14971/125000)⟩,
   ⟨areaIndex (1,3,8),true,(121599/1000000)⟩, ⟨areaIndex (0,3,7),true,(175421/1000000)⟩, ⟨areaIndex (2,3,7),true,(163081/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(86653/500000)⟩, ⟨areaIndex (1,5,6),true,(65837/500000)⟩, ⟨areaIndex (2,4,6),true,(82017/500000)⟩,
   ⟨areaIndex (0,2,6),true,(2151/10000)⟩, ⟨areaIndex (4,7,8),true,(45287/200000)⟩, ⟨areaIndex (2,4,5),true,(162471/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 64,[9, 2, 8],⟨areaIndex (0,2,4),true,(249451/500000)⟩⟩, .regular ⟨.polynomial 34,[14, 34, 350],⟨areaIndex (0,2,8),true,(85193/200000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 374, 42],⟨areaIndex (0,4,8),true,(112691/250000)⟩⟩, .regular ⟨.polynomial 38,[38, 366, 11],⟨areaIndex (1,2,4),true,(480393/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[329, 367, 12],⟨areaIndex (1,2,6),false,(40823/125000)⟩⟩, .regular ⟨.polynomial 65,[40, 12, 357],⟨areaIndex (1,2,5),true,(448033/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 44, 355],⟨areaIndex (1,2,8),true,(188263/500000)⟩⟩, .regular ⟨.polynomial 74,[370, 13, 47],⟨areaIndex (1,4,8),true,(252151/500000)⟩⟩,
   .regular ⟨.polynomial 74,[371, 326, 14],⟨areaIndex (4,6,8),false,(163679/500000)⟩⟩, .regular ⟨.polynomial 42,[362, 358, 19],⟨areaIndex (2,4,8),true,(82487/200000)⟩⟩,
   .regular ⟨.polynomial 45,[354, 352, 20],⟨areaIndex (3,4,7),true,(82487/200000)⟩⟩, .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [1, 39] ⟨areaIndex (4,6,8),true,(238857/1000000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(238857/1000000)⟩, ⟨areaIndex (3,4,7),true,(82487/200000)⟩, ⟨areaIndex (2,4,8),true,(82487/200000)⟩,
   ⟨areaIndex (4,6,8),false,(163679/500000)⟩, ⟨areaIndex (1,4,8),true,(252151/500000)⟩, ⟨areaIndex (1,2,8),true,(188263/500000)⟩,
   ⟨areaIndex (1,2,5),true,(448033/1000000)⟩, ⟨areaIndex (1,2,6),false,(40823/125000)⟩, ⟨areaIndex (1,2,4),true,(480393/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(112691/250000)⟩, ⟨areaIndex (0,2,8),true,(85193/200000)⟩, ⟨areaIndex (0,2,4),true,(249451/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 75,[23],⟨areaIndex (2,3,4),false,(837529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[345, 357, 10, 390, 37, 378, 28],⟨areaIndex (1,7,8),true,(13297/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[343, 2, 386, 16, 393, 391],⟨areaIndex (0,3,6),true,(139767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[344, 3, 387, 17, 39, 30, 1],⟨areaIndex (1,6,7),true,(83883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[343, 16, 388, 266, 406, 10, 9],⟨areaIndex (1,2,6),true,(22413/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[343, 22, 382, 29, 403, 26, 2],⟨areaIndex (0,6,7),true,(6389/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[344, 23, 383, 30, 43, 16, 395],⟨areaIndex (0,7,8),true,(2672/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[344, 27, 382, 2, 345, 6],⟨areaIndex (2,3,6),false,(77181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[344, 372, 27, 3, 35, 373, 50],⟨areaIndex (4,6,7),true,(152403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[50, 370, 7, 33, 385, 32, 360],⟨areaIndex (4,5,7),true,(57553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[343, 366, 14, 25, 348, 347],⟨areaIndex (1,2,8),false,(245907/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[341, 11, 29, 386, 0, 337],⟨areaIndex (2,6,8),false,(215207/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,6,8),false,(215207/500000)⟩, ⟨areaIndex (1,2,8),false,(245907/500000)⟩, ⟨areaIndex (4,5,7),true,(57553/500000)⟩,
   ⟨areaIndex (4,6,7),true,(152403/1000000)⟩, ⟨areaIndex (2,3,6),false,(77181/125000)⟩, ⟨areaIndex (0,7,8),true,(2672/15625)⟩,
   ⟨areaIndex (0,6,7),true,(6389/50000)⟩, ⟨areaIndex (1,2,6),true,(22413/100000)⟩, ⟨areaIndex (1,6,7),true,(83883/500000)⟩,
   ⟨areaIndex (0,3,6),true,(139767/1000000)⟩, ⟨areaIndex (1,7,8),true,(13297/100000)⟩, ⟨areaIndex (2,3,4),false,(837529/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[342, 12, 30, 387, 389, 13, 366],⟨areaIndex (3,6,7),true,(186251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[12, 14, 378, 30, 377, 26, 366],⟨areaIndex (5,6,7),true,(24311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[6, 1, 377, 31, 416, 415, 412],⟨areaIndex (0,1,7),true,(55697/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[341, 37, 376, 380, 26, 25],⟨areaIndex (0,2,7),true,(81561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[342, 38, 377, 381, 24, 21],⟨areaIndex (1,2,7),true,(75569/500000)⟩⟩, .regular ⟨.polynomial 66,[1, 33, 34],⟨areaIndex (0,2,3),true,(62703/125000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 11, 379],⟨areaIndex (0,2,8),true,(42713/100000)⟩⟩, .regular ⟨.polynomial 50,[33, 403, 19],⟨areaIndex (0,4,8),true,(3613/8000)⟩⟩,
   .regular ⟨.polynomial 67,[282, 14, 6],⟨areaIndex (0,5,7),true,(20259/50000)⟩⟩, .regular ⟨.polynomial 0,[16, 396, 41],⟨areaIndex (1,2,4),true,(120291/250000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 20, 383],⟨areaIndex (1,2,8),true,(94277/250000)⟩⟩, .regular ⟨.polynomial 68,[398, 19, 14],⟨areaIndex (1,4,7),true,(413169/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(413169/1000000)⟩, ⟨areaIndex (1,2,8),true,(94277/250000)⟩, ⟨areaIndex (1,2,4),true,(120291/250000)⟩,
   ⟨areaIndex (0,5,7),true,(20259/50000)⟩, ⟨areaIndex (0,4,8),true,(3613/8000)⟩, ⟨areaIndex (0,2,8),true,(42713/100000)⟩,
   ⟨areaIndex (0,2,3),true,(62703/125000)⟩, ⟨areaIndex (1,2,7),true,(75569/500000)⟩, ⟨areaIndex (0,2,7),true,(81561/500000)⟩,
   ⟨areaIndex (0,1,7),true,(55697/500000)⟩, ⟨areaIndex (5,6,7),true,(24311/200000)⟩, ⟨areaIndex (3,6,7),true,(186251/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 79,[399, 42, 24],⟨areaIndex (1,4,8),true,(505163/1000000)⟩⟩, .regular ⟨.polynomial 80,[427, 43, 423, 2, 32],⟨areaIndex (0,1,8),true,(156739/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[37, 387, 7, 391, 352],⟨areaIndex (0,2,7),true,(163327/1000000)⟩⟩, .regular ⟨.polynomial 54,[5, 388, 4, 392, 353],⟨areaIndex (1,2,7),true,(9461/62500)⟩⟩,
   .regular ⟨.polynomial 56,[48, 379, 30, 381, 31],⟨areaIndex (2,4,5),true,(16377/100000)⟩⟩, .regular ⟨.polynomial 11,[5, 390, 27, 394, 364],⟨areaIndex (4,7,8),true,(227059/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 414, 32, 428, 7, 44, 360],⟨areaIndex (0,2,6),true,(43213/200000)⟩⟩, .regular ⟨.polynomial 69,[2, 415, 384, 12, 395, 11, 370],⟨areaIndex (2,4,6),true,(41169/250000)⟩⟩,
   .regular ⟨.polynomial 70,[420, 28, 22, 430, 11, 407, 374],⟨areaIndex (1,5,6),true,(16497/125000)⟩⟩, .regular ⟨.polynomial 71,[431, 35, 417, 11, 7, 1, 381],⟨areaIndex (1,6,8),true,(174043/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[425, 395, 390, 7, 423, 399, 375],⟨areaIndex (2,3,7),true,(163221/1000000)⟩⟩, .regular ⟨.polynomial 76,[437, 36, 46, 412, 435, 0, 372],⟨areaIndex (0,3,7),true,(1101/6250)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(1101/6250)⟩, ⟨areaIndex (2,3,7),true,(163221/1000000)⟩, ⟨areaIndex (1,6,8),true,(174043/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(16497/125000)⟩, ⟨areaIndex (2,4,6),true,(41169/250000)⟩, ⟨areaIndex (0,2,6),true,(43213/200000)⟩,
   ⟨areaIndex (4,7,8),true,(227059/1000000)⟩, ⟨areaIndex (2,4,5),true,(16377/100000)⟩, ⟨areaIndex (1,2,7),true,(9461/62500)⟩,
   ⟨areaIndex (0,2,7),true,(163327/1000000)⟩, ⟨areaIndex (0,1,8),true,(156739/1000000)⟩, ⟨areaIndex (1,4,8),true,(505163/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 73,[436, 390, 12, 425, 21, 392, 378],⟨areaIndex (1,3,8),true,(30459/250000)⟩⟩, .regular ⟨.polynomial 78,[436, 28, 16, 412, 22, 390, 366],⟨areaIndex (0,4,6),true,(59991/500000)⟩⟩,
   .regular ⟨.polynomial 61,[20, 391, 409, 300, 429, 402, 386],⟨areaIndex (3,5,6),true,(21907/62500)⟩⟩, .regular ⟨.polynomial 31,[41, 6, 14, 403, 16, 392, 376],⟨areaIndex (5,6,8),true,(3654/15625)⟩⟩,
   .regular ⟨.polynomial 64,[9, 2, 8],⟨areaIndex (0,2,4),true,(500723/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 34, 402],⟨areaIndex (0,2,8),true,(85467/200000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 426, 42],⟨areaIndex (0,4,8),true,(451839/1000000)⟩⟩, .regular ⟨.polynomial 38,[38, 418, 11],⟨areaIndex (1,2,4),true,(240903/500000)⟩⟩,
   .regular ⟨.polynomial 38,[381, 419, 12],⟨areaIndex (1,2,6),false,(162971/500000)⟩⟩, .regular ⟨.polynomial 65,[40, 12, 409],⟨areaIndex (1,2,5),true,(224553/500000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 44, 407],⟨areaIndex (1,2,8),true,(188673/500000)⟩⟩, .regular ⟨.polynomial 74,[422, 13, 47],⟨areaIndex (1,4,8),true,(5059/10000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(5059/10000)⟩, ⟨areaIndex (1,2,8),true,(188673/500000)⟩, ⟨areaIndex (1,2,5),true,(224553/500000)⟩,
   ⟨areaIndex (1,2,6),false,(162971/500000)⟩, ⟨areaIndex (1,2,4),true,(240903/500000)⟩, ⟨areaIndex (0,4,8),true,(451839/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(85467/200000)⟩, ⟨areaIndex (0,2,4),true,(500723/1000000)⟩, ⟨areaIndex (5,6,8),true,(3654/15625)⟩,
   ⟨areaIndex (3,5,6),true,(21907/62500)⟩, ⟨areaIndex (0,4,6),true,(59991/500000)⟩, ⟨areaIndex (1,3,8),true,(30459/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 74,[423, 378, 14],⟨areaIndex (4,6,8),false,(326621/1000000)⟩⟩, .regular ⟨.polynomial 42,[414, 410, 19],⟨areaIndex (2,4,8),true,(413059/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[406, 404, 20],⟨areaIndex (3,4,7),true,(413059/1000000)⟩⟩, .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [1, 39] ⟨areaIndex (4,6,8),true,(239269/1000000)⟩,
   .regular ⟨.polynomial 75,[23],⟨areaIndex (2,3,4),false,(83623/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[397, 409, 10, 442, 38, 430, 29],⟨areaIndex (1,7,8),true,(33279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[395, 2, 438, 16, 445, 443],⟨areaIndex (0,3,6),true,(34951/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[396, 3, 439, 17, 40, 31, 1],⟨areaIndex (1,6,7),true,(84019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[395, 16, 440, 318, 458, 10, 9],⟨areaIndex (1,2,6),true,(56129/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[395, 22, 434, 29, 455, 26, 2],⟨areaIndex (0,6,7),true,(25601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[396, 23, 435, 30, 32, 16, 447],⟨areaIndex (0,7,8),true,(171393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[396, 27, 434, 2, 397, 6],⟨areaIndex (2,3,6),false,(616383/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(616383/1000000)⟩, ⟨areaIndex (0,7,8),true,(171393/1000000)⟩, ⟨areaIndex (0,6,7),true,(25601/200000)⟩,
   ⟨areaIndex (1,2,6),true,(56129/250000)⟩, ⟨areaIndex (1,6,7),true,(84019/500000)⟩, ⟨areaIndex (0,3,6),true,(34951/250000)⟩,
   ⟨areaIndex (1,7,8),true,(33279/250000)⟩, ⟨areaIndex (2,3,4),false,(83623/100000)⟩, ⟨areaIndex (4,6,8),true,(239269/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(413059/1000000)⟩, ⟨areaIndex (2,4,8),true,(413059/1000000)⟩, ⟨areaIndex (4,6,8),false,(326621/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[396, 424, 27, 3, 36, 425, 50],⟨areaIndex (4,6,7),true,(152803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[50, 422, 7, 33, 437, 32, 412],⟨areaIndex (4,5,7),true,(115487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[395, 418, 14, 25, 400, 399],⟨areaIndex (1,2,8),false,(491717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[393, 11, 29, 438, 0, 389],⟨areaIndex (2,6,8),false,(430351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[394, 12, 30, 439, 441, 13, 418],⟨areaIndex (3,6,7),true,(18683/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[12, 14, 430, 30, 429, 26, 418],⟨areaIndex (5,6,7),true,(60819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[6, 1, 429, 31, 468, 467, 464],⟨areaIndex (0,1,7),true,(4457/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[393, 37, 428, 432, 26, 25],⟨areaIndex (0,2,7),true,(32737/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[394, 38, 429, 433, 24, 21],⟨areaIndex (1,2,7),true,(151531/1000000)⟩⟩, .regular ⟨.polynomial 66,[1, 33, 34],⟨areaIndex (0,2,3),true,(251533/500000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 11, 431],⟨areaIndex (0,2,8),true,(214039/500000)⟩⟩, .regular ⟨.polynomial 50,[33, 455, 19],⟨areaIndex (0,4,8),true,(452251/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(452251/1000000)⟩, ⟨areaIndex (0,2,8),true,(214039/500000)⟩, ⟨areaIndex (0,2,3),true,(251533/500000)⟩,
   ⟨areaIndex (1,2,7),true,(151531/1000000)⟩, ⟨areaIndex (0,2,7),true,(32737/200000)⟩, ⟨areaIndex (0,1,7),true,(4457/40000)⟩,
   ⟨areaIndex (5,6,7),true,(60819/500000)⟩, ⟨areaIndex (3,6,7),true,(18683/100000)⟩, ⟨areaIndex (2,6,8),false,(430351/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(491717/1000000)⟩, ⟨areaIndex (4,5,7),true,(115487/1000000)⟩, ⟨areaIndex (4,6,7),true,(152803/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 67,[334, 14, 6],⟨areaIndex (0,5,7),true,(25343/62500)⟩⟩, .regular ⟨.polynomial 0,[16, 448, 41],⟨areaIndex (1,2,4),true,(30137/62500)⟩⟩,
   .regular ⟨.polynomial 53,[5, 20, 435],⟨areaIndex (1,2,8),true,(377647/1000000)⟩⟩, .regular ⟨.polynomial 68,[450, 19, 14],⟨areaIndex (1,4,7),true,(413841/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[451, 42, 24],⟨areaIndex (1,4,8),true,(63289/125000)⟩⟩, .regular ⟨.polynomial 80,[479, 43, 475, 2, 32],⟨areaIndex (0,1,8),true,(157411/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[37, 439, 7, 443, 404],⟨areaIndex (0,2,7),true,(20477/125000)⟩⟩, .regular ⟨.polynomial 54,[5, 440, 4, 444, 405],⟨areaIndex (1,2,7),true,(151653/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[48, 431, 30, 433, 31],⟨areaIndex (2,4,5),true,(329/2000)⟩⟩, .regular ⟨.polynomial 11,[5, 442, 27, 446, 416],⟨areaIndex (4,7,8),true,(227399/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 466, 32, 480, 7, 44, 412],⟨areaIndex (0,2,6),true,(27071/125000)⟩⟩, .regular ⟨.polynomial 69,[2, 467, 436, 12, 447, 11, 422],⟨areaIndex (2,4,6),true,(2063/12500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(2063/12500)⟩, ⟨areaIndex (0,2,6),true,(27071/125000)⟩, ⟨areaIndex (4,7,8),true,(227399/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(329/2000)⟩, ⟨areaIndex (1,2,7),true,(151653/1000000)⟩, ⟨areaIndex (0,2,7),true,(20477/125000)⟩,
   ⟨areaIndex (0,1,8),true,(157411/1000000)⟩, ⟨areaIndex (1,4,8),true,(63289/125000)⟩, ⟨areaIndex (1,4,7),true,(413841/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(377647/1000000)⟩, ⟨areaIndex (1,2,4),true,(30137/62500)⟩, ⟨areaIndex (0,5,7),true,(25343/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 70,[472, 28, 22, 482, 11, 459, 426],⟨areaIndex (1,5,6),true,(132161/1000000)⟩⟩, .regular ⟨.polynomial 71,[483, 35, 469, 11, 7, 1, 433],⟨areaIndex (1,6,8),true,(174557/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[477, 447, 442, 7, 475, 451, 427],⟨areaIndex (2,3,7),true,(32661/200000)⟩⟩, .regular ⟨.polynomial 76,[489, 36, 46, 464, 487, 0, 424],⟨areaIndex (0,3,7),true,(35313/200000)⟩⟩,
   .regular ⟨.polynomial 73,[488, 442, 12, 477, 21, 444, 430],⟨areaIndex (1,3,8),true,(121971/1000000)⟩⟩, .regular ⟨.polynomial 78,[488, 28, 16, 464, 22, 442, 418],⟨areaIndex (0,4,6),true,(24023/200000)⟩⟩,
   .regular ⟨.polynomial 61,[20, 443, 461, 352, 481, 454, 438],⟨areaIndex (3,5,6),true,(175363/500000)⟩⟩, .regular ⟨.polynomial 31,[41, 6, 14, 455, 16, 444, 428],⟨areaIndex (5,6,8),true,(234397/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 2, 8],⟨areaIndex (0,2,4),true,(501723/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 34, 454],⟨areaIndex (0,2,8),true,(428209/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 478, 42],⟨areaIndex (0,4,8),true,(14137/31250)⟩⟩, .regular ⟨.polynomial 38,[38, 470, 11],⟨areaIndex (1,2,4),true,(120639/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(120639/250000)⟩, ⟨areaIndex (0,4,8),true,(14137/31250)⟩, ⟨areaIndex (0,2,8),true,(428209/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(501723/1000000)⟩, ⟨areaIndex (5,6,8),true,(234397/1000000)⟩, ⟨areaIndex (3,5,6),true,(175363/500000)⟩,
   ⟨areaIndex (0,4,6),true,(24023/200000)⟩, ⟨areaIndex (1,3,8),true,(121971/1000000)⟩, ⟨areaIndex (0,3,7),true,(35313/200000)⟩,
   ⟨areaIndex (2,3,7),true,(32661/200000)⟩, ⟨areaIndex (1,6,8),true,(174557/1000000)⟩, ⟨areaIndex (1,5,6),true,(132161/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 38,[433, 471, 12],⟨areaIndex (1,2,6),false,(162789/500000)⟩⟩, .regular ⟨.polynomial 65,[40, 12, 461],⟨areaIndex (1,2,5),true,(449677/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 44, 459],⟨areaIndex (1,2,8),true,(377769/1000000)⟩⟩, .regular ⟨.polynomial 74,[474, 13, 47],⟨areaIndex (1,4,8),true,(253413/500000)⟩⟩,
   .regular ⟨.polynomial 74,[475, 430, 14],⟨areaIndex (4,6,8),false,(326107/1000000)⟩⟩, .regular ⟨.polynomial 42,[466, 462, 19],⟨areaIndex (2,4,8),true,(413399/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[458, 456, 20],⟨areaIndex (3,4,7),true,(413399/1000000)⟩⟩, .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [1, 39] ⟨areaIndex (4,6,8),true,(59873/250000)⟩,
   .regular ⟨.polynomial 75,[23],⟨areaIndex (2,3,4),false,(1671/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[449, 461, 10, 494, 38, 482, 29],⟨areaIndex (1,7,8),true,(133199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[447, 2, 490, 16, 497, 495],⟨areaIndex (0,3,6),true,(69913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[448, 3, 491, 17, 40, 31, 1],⟨areaIndex (1,6,7),true,(42049/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(42049/250000)⟩, ⟨areaIndex (0,3,6),true,(69913/500000)⟩, ⟨areaIndex (1,7,8),true,(133199/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(1671/2000)⟩, ⟨areaIndex (4,6,8),true,(59873/250000)⟩, ⟨areaIndex (3,4,7),true,(413399/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(413399/1000000)⟩, ⟨areaIndex (4,6,8),false,(326107/1000000)⟩, ⟨areaIndex (1,4,8),true,(253413/500000)⟩,
   ⟨areaIndex (1,2,8),true,(377769/1000000)⟩, ⟨areaIndex (1,2,5),true,(449677/1000000)⟩, ⟨areaIndex (1,2,6),false,(162789/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[447, 16, 492, 370, 510, 10, 9],⟨areaIndex (1,2,6),true,(112359/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[447, 22, 486, 29, 507, 26, 2],⟨areaIndex (0,6,7),true,(41/320)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[448, 23, 487, 30, 32, 16, 499],⟨areaIndex (0,7,8),true,(42941/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[448, 27, 486, 2, 449, 6],⟨areaIndex (2,3,6),false,(123157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[448, 476, 27, 3, 36, 477, 50],⟨areaIndex (4,6,7),true,(76533/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[50, 474, 7, 33, 489, 32, 464],⟨areaIndex (4,5,7),true,(115701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[447, 470, 14, 25, 452, 451],⟨areaIndex (1,2,8),false,(24583/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[445, 11, 29, 490, 0, 441],⟨areaIndex (2,6,8),false,(215157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[446, 12, 30, 491, 493, 13, 470],⟨areaIndex (3,6,7),true,(187207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[12, 14, 482, 30, 481, 26, 470],⟨areaIndex (5,6,7),true,(121687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[6, 1, 481, 31, 520, 519, 516],⟨areaIndex (0,1,7),true,(111443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[445, 37, 480, 484, 26, 25],⟨areaIndex (0,2,7),true,(32803/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(32803/200000)⟩, ⟨areaIndex (0,1,7),true,(111443/1000000)⟩, ⟨areaIndex (5,6,7),true,(121687/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(187207/1000000)⟩, ⟨areaIndex (2,6,8),false,(215157/500000)⟩, ⟨areaIndex (1,2,8),false,(24583/50000)⟩,
   ⟨areaIndex (4,5,7),true,(115701/1000000)⟩, ⟨areaIndex (4,6,7),true,(76533/500000)⟩, ⟨areaIndex (2,3,6),false,(123157/200000)⟩,
   ⟨areaIndex (0,7,8),true,(42941/250000)⟩, ⟨areaIndex (0,6,7),true,(41/320)⟩, ⟨areaIndex (1,2,6),true,(112359/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[446, 38, 481, 485, 24, 21],⟨areaIndex (1,2,7),true,(75869/500000)⟩⟩, .regular ⟨.polynomial 66,[1, 33, 34],⟨areaIndex (0,2,3),true,(100777/200000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 11, 483],⟨areaIndex (0,2,8),true,(428779/1000000)⟩⟩, .regular ⟨.polynomial 50,[33, 507, 19],⟨areaIndex (0,4,8),true,(452607/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[386, 14, 6],⟨areaIndex (0,5,7),true,(405657/1000000)⟩⟩, .regular ⟨.polynomial 0,[16, 500, 41],⟨areaIndex (1,2,4),true,(241379/500000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 20, 487],⟨areaIndex (1,2,8),true,(377937/1000000)⟩⟩, .regular ⟨.polynomial 68,[502, 19, 14],⟨areaIndex (1,4,7),true,(207131/500000)⟩⟩,
   .regular ⟨.polynomial 79,[503, 42, 24],⟨areaIndex (1,4,8),true,(507049/1000000)⟩⟩, .regular ⟨.polynomial 80,[531, 43, 527, 2, 32],⟨areaIndex (0,1,8),true,(157817/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[37, 491, 7, 495, 456],⟨areaIndex (0,2,7),true,(41029/250000)⟩⟩, .regular ⟨.polynomial 54,[5, 492, 4, 496, 457],⟨areaIndex (1,2,7),true,(37951/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(37951/250000)⟩, ⟨areaIndex (0,2,7),true,(41029/250000)⟩, ⟨areaIndex (0,1,8),true,(157817/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(507049/1000000)⟩, ⟨areaIndex (1,4,7),true,(207131/500000)⟩, ⟨areaIndex (1,2,8),true,(377937/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(241379/500000)⟩, ⟨areaIndex (0,5,7),true,(405657/1000000)⟩, ⟨areaIndex (0,4,8),true,(452607/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(428779/1000000)⟩, ⟨areaIndex (0,2,3),true,(100777/200000)⟩, ⟨areaIndex (1,2,7),true,(75869/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 56,[48, 483, 30, 485, 31],⟨areaIndex (2,4,5),true,(1031/6250)⟩⟩, .regular ⟨.polynomial 11,[5, 494, 27, 498, 468],⟨areaIndex (4,7,8),true,(28451/125000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 518, 32, 532, 7, 44, 464],⟨areaIndex (0,2,6),true,(108427/500000)⟩⟩, .regular ⟨.polynomial 69,[2, 519, 488, 12, 499, 11, 474],⟨areaIndex (2,4,6),true,(165279/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[524, 28, 22, 534, 11, 511, 478],⟨areaIndex (1,5,6),true,(16533/125000)⟩⟩, .regular ⟨.polynomial 71,[535, 35, 521, 11, 7, 1, 485],⟨areaIndex (1,6,8),true,(174859/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[529, 499, 494, 7, 527, 503, 479],⟨areaIndex (2,3,7),true,(163357/1000000)⟩⟩, .regular ⟨.polynomial 73,[539, 493, 11, 528, 20, 495, 481],⟨areaIndex (1,3,8),true,(24411/200000)⟩⟩,
   .regular ⟨.polynomial 78,[539, 27, 15, 515, 21, 493, 469],⟨areaIndex (0,4,6),true,(30049/250000)⟩⟩, .regular ⟨.polynomial 61,[19, 494, 512, 403, 532, 505, 489],⟨areaIndex (3,5,6),true,(5482/15625)⟩⟩,
   .regular ⟨.polynomial 31,[40, 5, 13, 506, 15, 495, 479],⟨areaIndex (5,6,8),true,(234711/1000000)⟩⟩, .regular ⟨.polynomial 64,[8, 2, 7],⟨areaIndex (0,2,4),true,(502329/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(502329/1000000)⟩, ⟨areaIndex (5,6,8),true,(234711/1000000)⟩, ⟨areaIndex (3,5,6),true,(5482/15625)⟩,
   ⟨areaIndex (0,4,6),true,(30049/250000)⟩, ⟨areaIndex (1,3,8),true,(24411/200000)⟩, ⟨areaIndex (2,3,7),true,(163357/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(174859/1000000)⟩, ⟨areaIndex (1,5,6),true,(16533/125000)⟩, ⟨areaIndex (2,4,6),true,(165279/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(108427/500000)⟩, ⟨areaIndex (4,7,8),true,(28451/125000)⟩, ⟨areaIndex (2,4,5),true,(1031/6250)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 34,[13, 33, 505],⟨areaIndex (0,2,8),true,(5361/12500)⟩⟩, .regular ⟨.polynomial 36,[4, 529, 41],⟨areaIndex (0,4,8),true,(28293/62500)⟩⟩,
   .regular ⟨.polynomial 38,[37, 521, 10],⟨areaIndex (1,2,4),true,(482997/1000000)⟩⟩, .regular ⟨.polynomial 38,[484, 522, 11],⟨areaIndex (1,2,6),false,(325339/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[39, 11, 512],⟨areaIndex (1,2,5),true,(224991/500000)⟩⟩, .regular ⟨.polynomial 39,[17, 43, 510],⟨areaIndex (1,2,8),true,(378003/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[525, 12, 46],⟨areaIndex (1,4,8),true,(507351/1000000)⟩⟩, .regular ⟨.polynomial 74,[526, 481, 13],⟨areaIndex (4,6,8),false,(65161/200000)⟩⟩,
   .regular ⟨.polynomial 42,[517, 513, 18],⟨areaIndex (2,4,8),true,(51701/125000)⟩⟩, .regular ⟨.polynomial 45,[509, 507, 19],⟨areaIndex (3,4,7),true,(51701/125000)⟩⟩,
   .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [1, 38] ⟨areaIndex (4,6,8),true,(59907/250000)⟩, .regular ⟨.polynomial 75,[22],⟨areaIndex (2,3,4),false,(5219/6250)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(5219/6250)⟩, ⟨areaIndex (4,6,8),true,(59907/250000)⟩, ⟨areaIndex (3,4,7),true,(51701/125000)⟩,
   ⟨areaIndex (2,4,8),true,(51701/125000)⟩, ⟨areaIndex (4,6,8),false,(65161/200000)⟩, ⟨areaIndex (1,4,8),true,(507351/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(378003/1000000)⟩, ⟨areaIndex (1,2,5),true,(224991/500000)⟩, ⟨areaIndex (1,2,6),false,(325339/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(482997/1000000)⟩, ⟨areaIndex (0,4,8),true,(28293/62500)⟩, ⟨areaIndex (0,2,8),true,(5361/12500)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[500, 512, 10, 545, 37, 533, 28],⟨areaIndex (1,7,8),true,(133251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[498, 2, 541, 16, 548, 546],⟨areaIndex (0,3,6),true,(437/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[499, 3, 542, 17, 39, 30, 1],⟨areaIndex (1,6,7),true,(84147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[498, 16, 543, 421, 561, 10, 9],⟨areaIndex (1,2,6),true,(56207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[498, 21, 537, 28, 558, 25, 2],⟨areaIndex (0,6,7),true,(2003/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[499, 22, 538, 29, 31, 16, 550],⟨areaIndex (0,7,8),true,(172013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[499, 26, 537, 2, 500, 6],⟨areaIndex (2,3,6),false,(615403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[499, 527, 26, 3, 35, 528, 49],⟨areaIndex (4,6,7),true,(7661/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[49, 525, 7, 32, 540, 31, 515],⟨areaIndex (4,5,7),true,(28959/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[498, 521, 14, 25, 503, 502],⟨areaIndex (1,2,8),false,(122907/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[496, 11, 28, 541, 0, 492],⟨areaIndex (2,6,8),false,(430293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[497, 12, 29, 542, 544, 13, 521],⟨areaIndex (3,6,7),true,(23429/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(23429/125000)⟩, ⟨areaIndex (2,6,8),false,(430293/1000000)⟩, ⟨areaIndex (1,2,8),false,(122907/250000)⟩,
   ⟨areaIndex (4,5,7),true,(28959/250000)⟩, ⟨areaIndex (4,6,7),true,(7661/50000)⟩, ⟨areaIndex (2,3,6),false,(615403/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(172013/1000000)⟩, ⟨areaIndex (0,6,7),true,(2003/15625)⟩, ⟨areaIndex (1,2,6),true,(56207/250000)⟩,
   ⟨areaIndex (1,6,7),true,(84147/500000)⟩, ⟨areaIndex (0,3,6),true,(437/3125)⟩, ⟨areaIndex (1,7,8),true,(133251/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[12, 14, 533, 29, 532, 26, 521],⟨areaIndex (5,6,7),true,(121717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[6, 1, 532, 30, 571, 570, 567],⟨areaIndex (0,1,7),true,(22291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[496, 36, 531, 535, 26, 25],⟨areaIndex (0,2,7),true,(2053/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[497, 37, 532, 536, 24, 21],⟨areaIndex (1,2,7),true,(151857/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 10, 533],⟨areaIndex (0,2,8),true,(429253/1000000)⟩⟩, .regular ⟨.polynomial 50,[32, 557, 18],⟨areaIndex (0,4,8),true,(56603/125000)⟩⟩,
   .regular ⟨.polynomial 67,[436, 13, 5],⟨areaIndex (0,5,7),true,(202877/500000)⟩⟩, .regular ⟨.polynomial 0,[15, 550, 39],⟨areaIndex (1,2,4),true,(483107/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 19, 537],⟨areaIndex (1,2,8),true,(94527/250000)⟩⟩, .regular ⟨.polynomial 68,[552, 18, 13],⟨areaIndex (1,4,7),true,(207257/500000)⟩⟩,
   .regular ⟨.polynomial 79,[553, 40, 23],⟨areaIndex (1,4,8),true,(507487/1000000)⟩⟩, .regular ⟨.polynomial 80,[581, 41, 577, 2, 31],⟨areaIndex (0,1,8),true,(39517/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(39517/250000)⟩, ⟨areaIndex (1,4,8),true,(507487/1000000)⟩, ⟨areaIndex (1,4,7),true,(207257/500000)⟩,
   ⟨areaIndex (1,2,8),true,(94527/250000)⟩, ⟨areaIndex (1,2,4),true,(483107/1000000)⟩, ⟨areaIndex (0,5,7),true,(202877/500000)⟩,
   ⟨areaIndex (0,4,8),true,(56603/125000)⟩, ⟨areaIndex (0,2,8),true,(429253/1000000)⟩, ⟨areaIndex (1,2,7),true,(151857/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(2053/12500)⟩, ⟨areaIndex (0,1,7),true,(22291/200000)⟩, ⟨areaIndex (5,6,7),true,(121717/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 3,[36, 541, 7, 545, 506],⟨areaIndex (0,2,7),true,(82153/500000)⟩⟩, .regular ⟨.polynomial 54,[5, 542, 4, 546, 507],⟨areaIndex (1,2,7),true,(30379/200000)⟩⟩,
   .regular ⟨.polynomial 56,[46, 533, 29, 535, 30],⟨areaIndex (2,4,5),true,(165241/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 544, 26, 548, 518],⟨areaIndex (4,7,8),true,(45547/200000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 568, 31, 582, 7, 43, 514],⟨areaIndex (0,2,6),true,(217027/1000000)⟩⟩, .regular ⟨.polynomial 69,[2, 569, 538, 12, 549, 11, 524],⟨areaIndex (2,4,6),true,(165433/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[574, 27, 21, 584, 11, 561, 528],⟨areaIndex (1,5,6),true,(16541/125000)⟩⟩, .regular ⟨.polynomial 71,[585, 34, 571, 11, 7, 1, 535],⟨areaIndex (1,6,8),true,(175047/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[579, 549, 544, 7, 577, 553, 529],⟨areaIndex (2,3,7),true,(16339/100000)⟩⟩, .regular ⟨.polynomial 78,[588, 25, 14, 564, 19, 542, 518],⟨areaIndex (0,4,6),true,(120243/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[37, 3, 11, 554, 13, 543, 527],⟨areaIndex (5,6,8),true,(2349/10000)⟩⟩, .regular ⟨.polynomial 64,[6, 1, 5],⟨areaIndex (0,2,4),true,(502703/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(502703/1000000)⟩, ⟨areaIndex (5,6,8),true,(2349/10000)⟩, ⟨areaIndex (0,4,6),true,(120243/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(16339/100000)⟩, ⟨areaIndex (1,6,8),true,(175047/1000000)⟩, ⟨areaIndex (1,5,6),true,(16541/125000)⟩,
   ⟨areaIndex (2,4,6),true,(165433/1000000)⟩, ⟨areaIndex (0,2,6),true,(217027/1000000)⟩, ⟨areaIndex (4,7,8),true,(45547/200000)⟩,
   ⟨areaIndex (2,4,5),true,(165241/1000000)⟩, ⟨areaIndex (1,2,7),true,(30379/200000)⟩, ⟨areaIndex (0,2,7),true,(82153/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 81,[7, 454, 556],⟨areaIndex (0,2,5),true,(29117/62500)⟩⟩, .regular ⟨.polynomial 34,[12, 31, 554],⟨areaIndex (0,2,8),true,(429319/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 578, 39],⟨areaIndex (0,4,8),true,(452871/1000000)⟩⟩, .regular ⟨.polynomial 37,[457, 579, 4],⟨areaIndex (0,5,8),true,(96749/200000)⟩⟩,
   .regular ⟨.polynomial 82,[14, 573, 7],⟨areaIndex (1,2,3),true,(81657/200000)⟩⟩, .regular ⟨.polynomial 38,[37, 572, 11],⟨areaIndex (1,2,4),true,(483261/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[38, 11, 562],⟨areaIndex (1,2,5),true,(112539/250000)⟩⟩, .regular ⟨.polynomial 39,[17, 42, 560],⟨areaIndex (1,2,8),true,(189073/500000)⟩⟩,
   .regular ⟨.polynomial 74,[575, 12, 45],⟨areaIndex (1,4,8),true,(20307/40000)⟩⟩, .regular ⟨.polynomial 42,[566, 562, 17],⟨areaIndex (2,4,8),true,(82747/200000)⟩⟩,
   .support 47 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [0, 35] ⟨areaIndex (4,6,8),true,(23971/100000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[547, 559, 8, 592, 33, 580, 25],⟨areaIndex (1,7,8),true,(66641/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(66641/500000)⟩, ⟨areaIndex (4,6,8),true,(23971/100000)⟩, ⟨areaIndex (2,4,8),true,(82747/200000)⟩,
   ⟨areaIndex (1,4,8),true,(20307/40000)⟩, ⟨areaIndex (1,2,8),true,(189073/500000)⟩, ⟨areaIndex (1,2,5),true,(112539/250000)⟩,
   ⟨areaIndex (1,2,4),true,(483261/1000000)⟩, ⟨areaIndex (1,2,3),true,(81657/200000)⟩, ⟨areaIndex (0,5,8),true,(96749/200000)⟩,
   ⟨areaIndex (0,4,8),true,(452871/1000000)⟩, ⟨areaIndex (0,2,8),true,(429319/1000000)⟩, ⟨areaIndex (0,2,5),true,(29117/62500)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[545, 1, 588, 14, 595, 593],⟨areaIndex (0,3,6),true,(17481/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[544, 14, 589, 467, 607, 6, 5],⟨areaIndex (1,2,6),true,(112447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[544, 17, 583, 24, 604, 21, 1],⟨areaIndex (0,6,7),true,(128233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[543, 571, 20, 1, 29, 572, 42],⟨areaIndex (4,6,7),true,(30663/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[534, 24, 569, 573, 16, 14],⟨areaIndex (0,2,7),true,(5137/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[535, 25, 570, 574, 11, 9],⟨areaIndex (1,2,7),true,(151929/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(151929/1000000)⟩, ⟨areaIndex (0,2,7),true,(5137/31250)⟩, ⟨areaIndex (4,6,7),true,(30663/200000)⟩,
   ⟨areaIndex (0,6,7),true,(128233/1000000)⟩, ⟨areaIndex (1,2,6),true,(112447/500000)⟩, ⟨areaIndex (0,3,6),true,(17481/125000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(502703/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(29117/62500)⟩, ⟨areaIndex (0,2,6),true,(217027/1000000)⟩, ⟨areaIndex (0,2,7),true,(5137/31250)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(31169/200000)⟩,
   ⟨areaIndex (0,5,7),true,(202877/500000)⟩, ⟨areaIndex (0,5,8),true,(96749/200000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,6,7),true,(128233/1000000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(81657/200000)⟩,
   ⟨areaIndex (1,2,4),true,(483261/1000000)⟩, ⟨areaIndex (1,2,4),false,(233447/400000)⟩, ⟨areaIndex (1,2,6),true,(112447/500000)⟩,
   ⟨areaIndex (1,2,7),true,(151929/1000000)⟩, ⟨areaIndex (1,2,8),true,(189073/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(207257/500000)⟩,
   ⟨areaIndex (1,4,8),true,(20307/40000)⟩, ⟨areaIndex (1,7,8),true,(66641/500000)⟩, ⟨areaIndex (2,4,8),true,(82747/200000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(175347/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(30663/200000)⟩, ⟨areaIndex (4,6,8),true,(23971/100000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplllhlStage1
