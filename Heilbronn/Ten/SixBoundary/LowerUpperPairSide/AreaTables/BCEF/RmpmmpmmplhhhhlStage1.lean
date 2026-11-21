module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHHHL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhhlStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15999/125000),(953207/4000000)), ((109287/1000000),(268273/1000000)), ((673943/1000000),(26121/31250)), ((710741/1000000),(907/1000)), ((109287/1000000),(268273/1000000)), ((52401/62500),(195791/200000)), ((202287/1000000),(53573/125000)), ((73177/200000),(157701/250000)), ((135433/250000),(181117/250000)), ((84011/250000),(130507/250000)), ((69159/100000),(26121/31250)), ((319243/500000),(834793/1000000)), ((449419/500000),(1)), ((680741/2000000),(536629/1000000))]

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
   Bracket.fact (0,6,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,4,6) false,
   Bracket.fact (1,5,6) false, Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true, Bracket.fact (4,6,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (5,6,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,3,6) true,
   Bracket.fact (0,6,8) false, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,6),false,(119702887783/200000000000)⟩, ⟨areaIndex (3,4,6),false,(111233094799/200000000000)⟩, ⟨areaIndex (2,4,8),false,(39581242263/62500000000)⟩,
   ⟨areaIndex (2,3,8),false,(16742292469/62500000000)⟩, ⟨areaIndex (2,3,4),false,(104774999/125000000)⟩, ⟨areaIndex (1,3,5),false,(194218250783/200000000000)⟩,
   ⟨areaIndex (1,3,4),false,(890713/1000000)⟩, ⟨areaIndex (1,2,8),false,(121309614381/200000000000)⟩, ⟨areaIndex (1,2,3),false,(131802519/200000000)⟩,
   ⟨areaIndex (0,4,9),false,(1697595581741/2000000000000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,5),false,(850963/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(808321110037/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(21805627953/31250000000)⟩, ⟨areaIndex (0,2,5),false,(22228004523/31250000000)⟩,
   ⟨areaIndex (0,2,3),false,(99655986703/125000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(196223492241/500000000000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(9177689577/31250000000)⟩,
   ⟨areaIndex (2,3,5),true,(914620053/1250000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(79855983239/250000000000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(109287/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(32166569789/40000000000)⟩,
   ⟨areaIndex (1,3,4),true,(731727/1000000)⟩, ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩, ⟨areaIndex (1,2,7),true,(3408074237/25000000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,7),true,(325101092881/1000000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(516350153443/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(216280922561/500000000000)⟩,
   ⟨areaIndex (0,2,7),true,(779873555291/4000000000000)⟩, ⟨areaIndex (0,2,5),true,(1617771191951/4000000000000)⟩, ⟨areaIndex (0,2,4),true,(134846121763/250000000000)⟩,
   ⟨areaIndex (0,2,3),true,(520731609307/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(72154172529/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(109287/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(191678889963/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,6) true false
      [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6])] (119702887783/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (111233094799/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (39581242263/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (16742292469/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (104774999/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (194218250783/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (890713/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (121309614381/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (131802519/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (1697595581741/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1133259/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (850963/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (808321110037/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (21805627953/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (22228004523/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (99655986703/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (196223492241/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,6) true true
      [((-1),[7]), ((1),[2, 7]), ((1),[3, 6]), ((-1),[2, 3])] (9177689577/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (914620053/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (79855983239/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (109287/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (32166569789/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (731727/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (27615620147/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (3408074237/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (325101092881/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (516350153443/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (216280922561/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (779873555291/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (1617771191951/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (134846121763/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (520731609307/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (72154172529/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (109287/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (191678889963/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,6,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,5,6,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,6,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,5,6,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,2,3,4,6⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,2,3,5,6⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 1 4 5 6

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 2 4 5 6

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 2 4 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 0 2 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 2 4 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 2 5 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 4 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 4 0 3 5 6

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 4 0 3 6 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 7 0 3 5 6

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 7 0 3 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 8 2 4 6 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 8 2 5 6 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 6 0 1 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 6 8 0 1 3 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 6 8 0 3 5 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,3,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,5,6,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,4,6,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,5,6,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,6,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,4,6,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (3,4,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,5,6,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,5,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,6,8)]), ((1),[(3,6,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,3,5) 6

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,3,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,3,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (0,5,8) 6

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,5,7) 6

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,6,8) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨0,3,5,6,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨6,0,3,5,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨8,0,3,5,6⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 3 4 5 6 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 7 0 4 5 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 3 5 0 1 4 6

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,3,5,6)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,4,6,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,3,5,6)

def clause62 : Clause := [(relation62.index facts true).getD []]

def terms63 : SignedPoly := [((1),[(2,6,8),(2,4,8)]), ((1023/1000),[(2,6,8)]), ((1023/1000),[(2,4,6)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 6) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation64 : Relation := .fan (1,3,4) 6

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (1,3,5) 6

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,4,7) 6

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (2,4,8) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨3,0,5,6,8⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨6,0,1,3,4⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨6,0,3,4,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 2 7 0 3 4 5

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 2 7 0 3 5 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,3,4,6)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (0,4,8) 6

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .fan (3,4,6) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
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
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 58, 26],⟨areaIndex (0,4,8),false,(311161/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 46, 27],⟨areaIndex (1,4,8),false,(704713/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 54, 60, 58, 1],⟨areaIndex (0,3,6),true,(117609/1000000)⟩⟩, .regular ⟨.polynomial 3,[43, 32, 40, 38, 5],⟨areaIndex (2,3,7),true,(11557/100000)⟩⟩,
   .regular ⟨.polynomial 4,[76, 31, 64, 50, 10],⟨areaIndex (0,3,7),true,(132501/1000000)⟩⟩, .regular ⟨.polynomial 5,[77, 30, 2, 52, 16],⟨areaIndex (1,3,6),true,(34797/200000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 29, 3, 32, 7],⟨areaIndex (0,3,8),true,(67857/500000)⟩⟩, .regular ⟨.polynomial 7,[54, 30, 1, 31, 7],⟨areaIndex (1,3,8),true,(151989/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 31, 46, 34, 11],⟨areaIndex (3,4,6),true,(342899/1000000)⟩⟩, .regular ⟨.polynomial 9,[48, 32, 47, 33, 12],⟨areaIndex (3,5,6),true,(177993/500000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 32, 6, 34, 13],⟨areaIndex (3,5,7),true,(294149/1000000)⟩⟩, .regular ⟨.polynomial 11,[76, 39, 68, 51, 23],⟨areaIndex (2,4,5),true,(8869/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(8869/62500)⟩, ⟨areaIndex (3,5,7),true,(294149/1000000)⟩, ⟨areaIndex (3,5,6),true,(177993/500000)⟩,
   ⟨areaIndex (3,4,6),true,(342899/1000000)⟩, ⟨areaIndex (1,3,8),true,(151989/1000000)⟩, ⟨areaIndex (0,3,8),true,(67857/500000)⟩,
   ⟨areaIndex (1,3,6),true,(34797/200000)⟩, ⟨areaIndex (0,3,7),true,(132501/1000000)⟩, ⟨areaIndex (2,3,7),true,(11557/100000)⟩,
   ⟨areaIndex (0,3,6),true,(117609/1000000)⟩, ⟨areaIndex (1,4,8),false,(704713/1000000)⟩, ⟨areaIndex (0,4,8),false,(311161/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[69, 28, 67, 29, 11],⟨areaIndex (4,5,9),true,(117609/1000000)⟩⟩, .regular ⟨.polynomial 13,[47, 36, 43, 39, 16],⟨areaIndex (4,6,8),true,(193723/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 37, 44, 38, 17],⟨areaIndex (5,6,8),true,(233109/1000000)⟩⟩, .regular ⟨.polynomial 15,[58, 12, 34, 87, 57, 74, 27],⟨areaIndex (1,5,6),true,(117801/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 13, 35, 82, 49, 76, 27],⟨areaIndex (2,4,6),true,(152367/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 68, 35, 78, 52, 70, 26],⟨areaIndex (2,5,7),true,(59937/500000)⟩⟩,
   .regular ⟨.polynomial 18,[81, 10, 47, 90, 80, 64, 26],⟨areaIndex (0,7,8),true,(66529/500000)⟩⟩, .regular ⟨.polynomial 19,[54, 11, 48, 67, 53, 65, 27],⟨areaIndex (4,7,8),true,(82041/500000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 12, 49, 67, 52, 66, 28],⟨areaIndex (5,7,8),true,(6141/31250)⟩⟩, .regular ⟨.polynomial 21,[38, 65, 37, 68, 8, 13, 27],⟨areaIndex (5,8,9),true,(66581/500000)⟩⟩,
   .regular ⟨.polynomial 22,[81, 64, 12, 93, 19, 65, 28],⟨areaIndex (0,5,6),true,(130569/1000000)⟩⟩, .regular ⟨.polynomial 23,[46, 94, 75, 71, 16, 65, 21],⟨areaIndex (0,3,6),true,(128897/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(128897/1000000)⟩, ⟨areaIndex (0,5,6),true,(130569/1000000)⟩, ⟨areaIndex (5,8,9),true,(66581/500000)⟩,
   ⟨areaIndex (5,7,8),true,(6141/31250)⟩, ⟨areaIndex (4,7,8),true,(82041/500000)⟩, ⟨areaIndex (0,7,8),true,(66529/500000)⟩,
   ⟨areaIndex (2,5,7),true,(59937/500000)⟩, ⟨areaIndex (2,4,6),true,(152367/1000000)⟩, ⟨areaIndex (1,5,6),true,(117801/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(233109/1000000)⟩, ⟨areaIndex (4,6,8),true,(193723/1000000)⟩, ⟨areaIndex (4,5,9),true,(117609/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[14, 92, 1, 70, 0, 65, 35],⟨areaIndex (1,6,7),true,(50779/500000)⟩⟩, .regular ⟨.polynomial 25,[85, 54, 51, 88, 18, 60, 24],⟨areaIndex (2,3,7),true,(19141/125000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 48, 57, 52, 61, 49, 29],⟨areaIndex (4,6,7),true,(3671/31250)⟩⟩, .regular ⟨.polynomial 27,[60, 49, 58, 51, 9, 50, 30],⟨areaIndex (5,6,7),true,(106191/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[100, 47, 87, 70, 98, 19, 33],⟨areaIndex (0,4,6),true,(117659/1000000)⟩⟩, .regular ⟨.polynomial 29,[101, 14, 76, 81, 99, 52, 40],⟨areaIndex (1,6,8),true,(37639/250000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 82, 84, 53, 25, 15, 41],⟨areaIndex (6,7,8),true,(103973/1000000)⟩⟩, .regular ⟨.polynomial 31,[42, 24, 55],⟨areaIndex (0,5,8),false,(622249/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 83, 53],⟨areaIndex (0,3,9),true,(318501/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 85, 18],⟨areaIndex (0,5,8),true,(228339/500000)⟩⟩,
   .regular ⟨.polynomial 34,[84, 80, 8],⟨areaIndex (1,2,3),true,(7649/20000)⟩⟩, .regular ⟨.polynomial 35,[77, 10, 8],⟨areaIndex (1,4,7),true,(31203/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(31203/100000)⟩, ⟨areaIndex (1,2,3),true,(7649/20000)⟩, ⟨areaIndex (0,5,8),true,(228339/500000)⟩,
   ⟨areaIndex (0,3,9),true,(318501/1000000)⟩, ⟨areaIndex (0,5,8),false,(622249/1000000)⟩, ⟨areaIndex (6,7,8),true,(103973/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(37639/250000)⟩, ⟨areaIndex (0,4,6),true,(117659/1000000)⟩, ⟨areaIndex (5,6,7),true,(106191/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(3671/31250)⟩, ⟨areaIndex (2,3,7),true,(19141/125000)⟩, ⟨areaIndex (1,6,7),true,(50779/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[20, 11, 8],⟨areaIndex (1,5,7),true,(6511/20000)⟩⟩, .regular ⟨.polynomial 37,[72, 66, 17],⟨areaIndex (2,4,8),true,(175041/500000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 67, 17],⟨areaIndex (2,5,8),true,(204693/500000)⟩⟩, .regular ⟨.polynomial 39,[70, 68, 8],⟨areaIndex (2,6,8),true,(289973/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[66, 63, 26],⟨areaIndex (3,4,6),true,(379723/1000000)⟩⟩, .regular ⟨.polynomial 41,[67, 63, 21],⟨areaIndex (3,4,7),true,(175041/500000)⟩⟩,
   .regular ⟨.polynomial 42,[66, 65, 27],⟨areaIndex (3,5,6),true,(419109/1000000)⟩⟩, .regular ⟨.polynomial 43,[67, 63, 21],⟨areaIndex (3,5,9),true,(159581/500000)⟩⟩,
   .regular ⟨.polynomial 44,[72],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[58, 74, 26, 108, 12, 81, 65],⟨areaIndex (3,7,9),true,(61527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[57, 70, 12, 39, 61, 60],⟨areaIndex (0,2,8),false,(696411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[58, 71, 13, 40, 59, 104],⟨areaIndex (0,4,8),false,(576237/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(576237/1000000)⟩, ⟨areaIndex (0,2,8),false,(696411/1000000)⟩, ⟨areaIndex (3,7,9),true,(61527/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(159581/500000)⟩, ⟨areaIndex (3,5,6),true,(419109/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(175041/500000)⟩, ⟨areaIndex (3,4,6),true,(379723/1000000)⟩, ⟨areaIndex (2,6,8),true,(289973/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(204693/500000)⟩, ⟨areaIndex (2,4,8),true,(175041/500000)⟩, ⟨areaIndex (1,5,7),true,(6511/20000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[59, 72, 14, 41, 119, 54, 91],⟨areaIndex (1,4,8),false,(621943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[60, 73, 15, 42, 117, 95, 12],⟨areaIndex (1,7,8),true,(130087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[61, 74, 16, 43, 115, 54, 38],⟨areaIndex (2,4,8),false,(531337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[62, 75, 17, 44, 115, 6],⟨areaIndex (2,5,8),false,(24761/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[62, 6, 103, 47, 125, 17, 101],⟨areaIndex (1,2,7),true,(18881/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[5, 39, 105, 24, 113, 46],⟨areaIndex (0,3,6),true,(34929/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[6, 40, 106, 25, 122, 18, 4],⟨areaIndex (1,6,7),true,(67961/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,4, false⟩,[23, 40, 107, 32, 112, 7],⟨areaIndex (0,4,6),false,(260343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,3, false⟩,[24, 41, 108, 33, 128, 103, 48],⟨areaIndex (1,3,6),true,(26433/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[65, 31, 103, 4, 124, 119, 50],⟨areaIndex (0,7,8),true,(89801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[66, 32, 104, 5, 28, 18, 81],⟨areaIndex (6,7,8),true,(13417/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[65, 18, 101, 2, 129, 118, 116],⟨areaIndex (0,5,6),true,(623/4000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(623/4000)⟩, ⟨areaIndex (6,7,8),true,(13417/100000)⟩, ⟨areaIndex (0,7,8),true,(89801/500000)⟩,
   ⟨areaIndex (1,3,6),true,(26433/100000)⟩, ⟨areaIndex (0,4,6),false,(260343/1000000)⟩, ⟨areaIndex (1,6,7),true,(67961/500000)⟩,
   ⟨areaIndex (0,3,6),true,(34929/250000)⟩, ⟨areaIndex (1,2,7),true,(18881/125000)⟩, ⟨areaIndex (2,5,8),false,(24761/40000)⟩,
   ⟨areaIndex (2,4,8),false,(531337/1000000)⟩, ⟨areaIndex (1,7,8),true,(130087/1000000)⟩, ⟨areaIndex (1,4,8),false,(621943/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,3,4, true⟩,[66, 19, 102, 3, 66],⟨areaIndex (3,4,6),false,(533383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,3,5, true⟩,[67, 20, 103, 4, 66, 89],⟨areaIndex (3,5,6),false,(553917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,1,4, false⟩,[67, 19, 46, 5, 68, 105],⟨areaIndex (1,4,6),false,(14631/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,2,8, true⟩,[14, 49, 33, 105, 70, 12],⟨areaIndex (2,6,8),false,(124411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[68, 22, 99, 38, 137, 136, 135],⟨areaIndex (0,1,7),true,(26731/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[69, 23, 100, 39, 98, 22, 84],⟨areaIndex (5,6,7),true,(64591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[14, 45, 95, 48, 102, 22, 86],⟨areaIndex (3,7,9),true,(126977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,4,5, false⟩,[3, 8, 96, 98, 55, 86, 84],⟨areaIndex (4,5,7),true,(21237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,0,3, false⟩,[7, 54, 91, 94, 128, 14],⟨areaIndex (0,3,8),true,(29073/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,4, false⟩,[7, 54, 92, 93, 81, 126, 13],⟨areaIndex (0,4,8),false,(564991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[8, 55, 93, 94, 117, 13],⟨areaIndex (1,3,8),true,(35879/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,4, false⟩,[9, 56, 94, 95, 77, 114, 8],⟨areaIndex (1,4,8),false,(24503/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(24503/40000)⟩, ⟨areaIndex (1,3,8),true,(35879/200000)⟩, ⟨areaIndex (0,4,8),false,(564991/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(29073/200000)⟩, ⟨areaIndex (4,5,7),true,(21237/200000)⟩, ⟨areaIndex (3,7,9),true,(126977/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(64591/500000)⟩, ⟨areaIndex (0,1,7),true,(26731/250000)⟩, ⟨areaIndex (2,6,8),false,(124411/250000)⟩,
   ⟨areaIndex (1,4,6),false,(14631/62500)⟩, ⟨areaIndex (3,5,6),false,(553917/1000000)⟩, ⟨areaIndex (3,4,6),false,(533383/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[10, 57, 95, 96, 76, 60, 55],⟨areaIndex (2,4,8),false,(253667/500000)⟩⟩, .regular ⟨.polynomial 45,[43, 96],⟨areaIndex (1,3,4),true,(375203/500000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 14, 31],⟨areaIndex (0,3,5),true,(28583/40000)⟩⟩, .regular ⟨.polynomial 47,[86, 6, 99],⟨areaIndex (0,5,8),false,(306299/500000)⟩⟩,
   .regular ⟨.polynomial 48,[71, 127, 9],⟨areaIndex (0,3,9),true,(176239/500000)⟩⟩, .regular ⟨.polynomial 49,[17, 129, 62],⟨areaIndex (0,5,8),true,(481859/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 18, 130],⟨areaIndex (5,6,8),false,(45481/125000)⟩⟩, .regular ⟨.polynomial 50,[63, 24, 13],⟨areaIndex (1,5,7),true,(76581/200000)⟩⟩,
   .regular ⟨.polynomial 51,[111, 109, 21],⟨areaIndex (2,6,8),true,(32017/100000)⟩⟩, .regular ⟨.polynomial 52,[6, 133, 12, 21, 5],⟨areaIndex (0,3,6),true,(145439/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[154, 40, 142, 128, 88],⟨areaIndex (0,3,7),true,(147797/1000000)⟩⟩, .regular ⟨.polynomial 6,[143, 106, 1, 109, 22],⟨areaIndex (0,3,8),true,(146363/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(146363/1000000)⟩, ⟨areaIndex (0,3,7),true,(147797/1000000)⟩, ⟨areaIndex (0,3,6),true,(145439/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(32017/100000)⟩, ⟨areaIndex (1,5,7),true,(76581/200000)⟩, ⟨areaIndex (5,6,8),false,(45481/125000)⟩,
   ⟨areaIndex (0,5,8),true,(481859/1000000)⟩, ⟨areaIndex (0,3,9),true,(176239/500000)⟩, ⟨areaIndex (0,5,8),false,(306299/500000)⟩,
   ⟨areaIndex (0,3,5),true,(28583/40000)⟩, ⟨areaIndex (1,3,4),true,(375203/500000)⟩, ⟨areaIndex (2,4,8),false,(253667/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[0, 40, 7, 108, 95],⟨areaIndex (3,8,9),true,(11677/125000)⟩⟩, .regular ⟨.polynomial 54,[125, 104, 68, 113, 24],⟨areaIndex (2,4,5),true,(147571/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[26, 109, 138, 43, 7],⟨areaIndex (0,3,6),true,(73467/500000)⟩⟩, .regular ⟨.polynomial 56,[9, 110, 139, 111, 8],⟨areaIndex (0,3,8),true,(73467/500000)⟩⟩,
   .regular ⟨.polynomial 13,[50, 111, 7, 114, 91],⟨areaIndex (4,6,8),true,(116347/500000)⟩⟩, .regular ⟨.polynomial 14,[50, 112, 8, 113, 92],⟨areaIndex (5,6,8),true,(253283/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[133, 3, 109, 162, 132, 15, 102],⟨areaIndex (1,5,6),true,(124133/1000000)⟩⟩, .regular ⟨.polynomial 57,[110, 8, 25, 151, 23, 4, 102],⟨areaIndex (4,6,7),true,(139841/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 143, 24, 153, 127, 145, 101],⟨areaIndex (2,5,7),true,(62253/500000)⟩⟩, .regular ⟨.polynomial 19,[128, 22, 122, 19, 55, 139, 101],⟨areaIndex (4,7,8),true,(180617/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 23, 123, 141, 55, 140, 102],⟨areaIndex (5,7,8),true,(205149/1000000)⟩⟩, .regular ⟨.polynomial 23,[118, 166, 147, 21, 7, 137, 23],⟨areaIndex (0,3,6),true,(19103/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(19103/125000)⟩, ⟨areaIndex (5,7,8),true,(205149/1000000)⟩, ⟨areaIndex (4,7,8),true,(180617/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(62253/500000)⟩, ⟨areaIndex (4,6,7),true,(139841/1000000)⟩, ⟨areaIndex (1,5,6),true,(124133/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(253283/1000000)⟩, ⟨areaIndex (4,6,8),true,(116347/500000)⟩, ⟨areaIndex (0,3,8),true,(73467/500000)⟩,
   ⟨areaIndex (0,3,6),true,(73467/500000)⟩, ⟨areaIndex (2,4,5),true,(147571/1000000)⟩, ⟨areaIndex (3,8,9),true,(11677/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[53, 31, 36, 142, 0, 16, 107],⟨areaIndex (1,6,7),true,(8653/62500)⟩⟩, .regular ⟨.polynomial 25,[157, 126, 123, 160, 9, 132, 27],⟨areaIndex (2,3,7),true,(85257/500000)⟩⟩,
   .regular ⟨.polynomial 58,[155, 127, 115, 161, 20, 133, 28],⟨areaIndex (2,5,7),true,(31679/250000)⟩⟩, .regular ⟨.polynomial 59,[170, 56, 141, 24, 168, 127, 104],⟨areaIndex (0,4,6),true,(62253/500000)⟩⟩,
   .regular ⟨.polynomial 29,[172, 10, 147, 152, 170, 123, 111],⟨areaIndex (1,6,8),true,(155101/1000000)⟩⟩, .regular ⟨.polynomial 60,[5, 41, 58],⟨areaIndex (0,3,5),true,(727683/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[113, 14, 126],⟨areaIndex (0,5,8),false,(611029/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 154, 36],⟨areaIndex (0,3,9),true,(183887/500000)⟩⟩,
   .regular ⟨.polynomial 61,[4, 156, 15],⟨areaIndex (0,4,8),true,(2251/5000)⟩⟩, .regular ⟨.polynomial 33,[45, 157, 15],⟨areaIndex (0,5,8),true,(502033/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[53, 152, 8],⟨areaIndex (1,2,3),true,(207281/500000)⟩⟩, .regular ⟨.polynomial 62,[50, 16, 64],⟨areaIndex (1,3,5),true,(201893/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(201893/250000)⟩, ⟨areaIndex (1,2,3),true,(207281/500000)⟩, ⟨areaIndex (0,5,8),true,(502033/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(2251/5000)⟩, ⟨areaIndex (0,3,9),true,(183887/500000)⟩, ⟨areaIndex (0,5,8),false,(611029/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(727683/1000000)⟩, ⟨areaIndex (1,6,8),true,(155101/1000000)⟩, ⟨areaIndex (0,4,6),true,(62253/500000)⟩,
   ⟨areaIndex (2,5,7),true,(31679/250000)⟩, ⟨areaIndex (2,3,7),true,(85257/500000)⟩, ⟨areaIndex (1,6,7),true,(8653/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[17, 11, 42],⟨areaIndex (1,5,7),true,(391763/1000000)⟩⟩, .regular ⟨.polynomial 37,[144, 138, 15],⟨areaIndex (2,4,8),true,(366617/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 139, 15],⟨areaIndex (2,5,8),true,(84973/200000)⟩⟩, .regular ⟨.polynomial 40,[137, 134, 22],⟨areaIndex (3,4,6),true,(209347/500000)⟩⟩,
   .regular ⟨.polynomial 42,[136, 135, 22],⟨areaIndex (3,5,6),true,(439283/1000000)⟩⟩, .support 63 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [32, 40] ⟨areaIndex (2,4,6),true,(40347/250000)⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[67, 143, 56, 177, 10, 150, 29],⟨areaIndex (3,7,9),true,(12981/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,0,5, false⟩,[126, 2, 55, 19, 126],⟨areaIndex (0,5,6),false,(32357/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[127, 140, 10, 28, 51, 162, 7],⟨areaIndex (1,7,8),true,(36527/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[127, 2, 168, 34, 190, 10, 166],⟨areaIndex (1,2,7),true,(31507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,3, false⟩,[15, 28, 170, 58, 190, 10, 47],⟨areaIndex (1,3,6),true,(8753/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[16, 29, 171, 59, 54, 10, 2],⟨areaIndex (1,6,7),true,(32053/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(32053/200000)⟩, ⟨areaIndex (1,3,6),true,(8753/31250)⟩, ⟨areaIndex (1,2,7),true,(31507/200000)⟩,
   ⟨areaIndex (1,7,8),true,(36527/250000)⟩, ⟨areaIndex (0,5,6),false,(32357/125000)⟩, ⟨areaIndex (3,7,9),true,(12981/100000)⟩,
   ⟨areaIndex (2,4,6),true,(40347/250000)⟩, ⟨areaIndex (3,5,6),true,(439283/1000000)⟩, ⟨areaIndex (3,4,6),true,(209347/500000)⟩,
   ⟨areaIndex (2,5,8),true,(84973/200000)⟩, ⟨areaIndex (2,4,8),true,(366617/1000000)⟩, ⟨areaIndex (1,5,7),true,(391763/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[128, 22, 166, 2, 19, 39, 143],⟨areaIndex (6,7,8),true,(70563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[127, 9, 163, 2, 191, 19, 178],⟨areaIndex (0,5,6),true,(159267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[128, 10, 164, 3, 128],⟨areaIndex (1,3,6),false,(379019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,4, false⟩,[129, 11, 165, 4, 129],⟨areaIndex (1,4,6),false,(191923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,3,4, true⟩,[130, 12, 166, 5, 130],⟨areaIndex (3,4,6),false,(517617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,3,5, true⟩,[131, 13, 167, 6, 130, 153],⟨areaIndex (3,5,6),false,(267541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,3, false⟩,[0, 36, 149, 150, 24, 30],⟨areaIndex (0,3,8),true,(38259/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,5, false⟩,[1, 37, 150, 151, 138, 11],⟨areaIndex (0,5,8),false,(600151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,4, false⟩,[2, 38, 151, 152, 134, 171, 4],⟨areaIndex (1,4,8),false,(119091/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[3, 39, 152, 153, 175, 20, 9],⟨areaIndex (1,7,8),true,(156617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[4, 40, 153, 154, 134, 44, 16],⟨areaIndex (2,4,8),false,(98627/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,4,6, true⟩,[5, 41, 154, 155, 6, 150],⟨areaIndex (4,6,8),false,(12861/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,6,8),false,(12861/40000)⟩, ⟨areaIndex (2,4,8),false,(98627/200000)⟩, ⟨areaIndex (1,7,8),true,(156617/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(119091/200000)⟩, ⟨areaIndex (0,5,8),false,(600151/1000000)⟩, ⟨areaIndex (0,3,8),true,(38259/250000)⟩,
   ⟨areaIndex (3,5,6),false,(267541/500000)⟩, ⟨areaIndex (3,4,6),false,(517617/1000000)⟩, ⟨areaIndex (1,4,6),false,(191923/1000000)⟩,
   ⟨areaIndex (1,3,6),false,(379019/1000000)⟩, ⟨areaIndex (0,5,6),true,(159267/1000000)⟩, ⟨areaIndex (6,7,8),true,(70563/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[36, 10, 19],⟨areaIndex (0,3,5),true,(375687/500000)⟩⟩, .regular ⟨.polynomial 49,[11, 185, 43],⟨areaIndex (0,5,8),true,(10111/20000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 12, 186],⟨areaIndex (5,6,8),false,(86971/250000)⟩⟩, .regular ⟨.polynomial 64,[16, 177, 23],⟨areaIndex (1,3,4),true,(79179/100000)⟩⟩,
   .regular ⟨.polynomial 65,[17, 45, 23],⟨areaIndex (1,3,5),true,(105439/125000)⟩⟩, .regular ⟨.polynomial 66,[179, 17, 45],⟨areaIndex (1,4,7),true,(196553/500000)⟩⟩,
   .regular ⟨.polynomial 67,[7, 173, 167],⟨areaIndex (4,7,8),false,(61427/200000)⟩⟩, .regular ⟨.polynomial 51,[170, 168, 18],⟨areaIndex (2,6,8),true,(163563/500000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 192, 13, 18, 12],⟨areaIndex (0,3,6),true,(78523/500000)⟩⟩, .regular ⟨.polynomial 68,[8, 164, 0, 165, 15],⟨areaIndex (0,3,8),true,(2467/15625)⟩⟩,
   .regular ⟨.polynomial 7,[5, 165, 23, 166, 16],⟨areaIndex (1,3,8),true,(24411/125000)⟩⟩, .regular ⟨.polynomial 69,[212, 31, 2, 185, 20],⟨areaIndex (0,4,6),true,(141269/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(141269/1000000)⟩, ⟨areaIndex (1,3,8),true,(24411/125000)⟩, ⟨areaIndex (0,3,8),true,(2467/15625)⟩,
   ⟨areaIndex (0,3,6),true,(78523/500000)⟩, ⟨areaIndex (2,6,8),true,(163563/500000)⟩, ⟨areaIndex (4,7,8),false,(61427/200000)⟩,
   ⟨areaIndex (1,4,7),true,(196553/500000)⟩, ⟨areaIndex (1,3,5),true,(105439/125000)⟩, ⟨areaIndex (1,3,4),true,(79179/100000)⟩,
   ⟨areaIndex (5,6,8),false,(86971/250000)⟩, ⟨areaIndex (0,5,8),true,(10111/20000)⟩, ⟨areaIndex (0,3,5),true,(375687/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 70,[0, 167, 196, 32, 12],⟨areaIndex (0,3,6),true,(161967/1000000)⟩⟩, .regular ⟨.polynomial 71,[7, 174, 15, 180, 6],⟨areaIndex (1,2,7),true,(33291/200000)⟩⟩,
   .regular ⟨.polynomial 72,[4, 163, 41, 170, 18],⟨areaIndex (3,4,8),true,(94229/1000000)⟩⟩, .regular ⟨.polynomial 56,[13, 170, 199, 171, 12],⟨areaIndex (0,3,8),true,(16001/100000)⟩⟩,
   .regular ⟨.polynomial 13,[38, 171, 8, 1, 151],⟨areaIndex (4,6,8),true,(4847/20000)⟩⟩, .regular ⟨.polynomial 14,[38, 172, 9, 173, 152],⟨areaIndex (5,6,8),true,(16317/62500)⟩⟩,
   .regular ⟨.polynomial 15,[193, 5, 169, 222, 192, 17, 162],⟨areaIndex (1,5,6),true,(130399/1000000)⟩⟩, .regular ⟨.polynomial 19,[186, 8, 180, 15, 41, 197, 159],⟨areaIndex (4,7,8),true,(191033/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[175, 223, 204, 16, 4, 194, 23],⟨areaIndex (0,3,6),true,(165723/1000000)⟩⟩, .regular ⟨.polynomial 73,[181, 216, 210, 55, 20, 188, 165],⟨areaIndex (2,5,7),true,(128497/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[21, 183, 178, 217, 6, 0, 26],⟨areaIndex (2,3,7),true,(36181/200000)⟩⟩, .regular ⟨.polynomial 29,[227, 5, 18, 207, 225, 178, 166],⟨areaIndex (1,6,8),true,(32231/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(32231/200000)⟩, ⟨areaIndex (2,3,7),true,(36181/200000)⟩, ⟨areaIndex (2,5,7),true,(128497/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(165723/1000000)⟩, ⟨areaIndex (4,7,8),true,(191033/1000000)⟩, ⟨areaIndex (1,5,6),true,(130399/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(16317/62500)⟩, ⟨areaIndex (4,6,8),true,(4847/20000)⟩, ⟨areaIndex (0,3,8),true,(16001/100000)⟩,
   ⟨areaIndex (3,4,8),true,(94229/1000000)⟩, ⟨areaIndex (1,2,7),true,(33291/200000)⟩, ⟨areaIndex (0,3,6),true,(161967/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 75,[3, 12, 44],⟨areaIndex (0,3,4),true,(362843/500000)⟩⟩, .regular ⟨.polynomial 60,[4, 35, 44],⟨areaIndex (0,3,5),true,(764273/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[169, 10, 182],⟨areaIndex (0,5,8),false,(597953/1000000)⟩⟩, .regular ⟨.polynomial 61,[15, 211, 10],⟨areaIndex (0,4,8),true,(476619/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[38, 212, 10],⟨areaIndex (0,5,8),true,(513339/1000000)⟩⟩, .regular ⟨.polynomial 62,[42, 10, 48],⟨areaIndex (1,3,5),true,(424889/500000)⟩⟩,
   .regular ⟨.polynomial 37,[197, 191, 10],⟨areaIndex (2,4,8),true,(377033/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 186, 14],⟨areaIndex (3,4,6),true,(429579/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[188, 187, 14],⟨areaIndex (3,5,6),true,(13971/31250)⟩⟩, .support 63 ⟨areaIndex (2,6,8), areaIndex (2,4,8), areaIndex (2,4,6), (1023/1000)⟩ [25, 34] ⟨areaIndex (2,4,6),true,(33887/200000)⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,3,5, true⟩,[178, 2, 22, 13, 177, 194],⟨areaIndex (3,5,6),false,(50871/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,0,4, false⟩,[178, 2, 45, 14, 179, 224],⟨areaIndex (0,4,6),false,(104061/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,6),false,(104061/500000)⟩, ⟨areaIndex (3,5,6),false,(50871/100000)⟩, ⟨areaIndex (2,4,6),true,(33887/200000)⟩,
   ⟨areaIndex (3,5,6),true,(13971/31250)⟩, ⟨areaIndex (3,4,6),true,(429579/1000000)⟩, ⟨areaIndex (2,4,8),true,(377033/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(424889/500000)⟩, ⟨areaIndex (0,5,8),true,(513339/1000000)⟩, ⟨areaIndex (0,4,8),true,(476619/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(597953/1000000)⟩, ⟨areaIndex (0,3,5),true,(764273/1000000)⟩, ⟨areaIndex (0,3,4),true,(362843/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 6,0,5, false⟩,[179, 3, 46, 15, 179],⟨areaIndex (0,5,6),false,(29771/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[180, 193, 8, 21, 12, 197],⟨areaIndex (3,4,8),true,(19359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,3, false⟩,[11, 20, 222, 48, 242, 8, 27],⟨areaIndex (1,3,6),true,(147497/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[179, 16, 217, 25, 15, 31, 194],⟨areaIndex (6,7,8),true,(144749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,1,3, true⟩,[178, 8, 214, 1, 178],⟨areaIndex (1,3,6),false,(184067/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,6, true⟩,[42, 21, 202, 208, 7, 33],⟨areaIndex (2,6,7),true,(46823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,3, false⟩,[7, 24, 197, 198, 16, 21],⟨areaIndex (0,3,8),true,(170017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,4, false⟩,[8, 25, 198, 199, 187, 232, 7],⟨areaIndex (0,4,8),false,(533821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,5, false⟩,[9, 26, 199, 200, 187, 7],⟨areaIndex (0,5,8),false,(291683/500000)⟩⟩, .regular ⟨.polynomial 0,[2, 17, 7],⟨areaIndex (0,3,4),true,(743431/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[3, 17, 202],⟨areaIndex (0,3,5),true,(194089/250000)⟩⟩, .regular ⟨.polynomial 76,[3, 35, 231],⟨areaIndex (4,6,8),false,(9361/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,6,8),false,(9361/31250)⟩, ⟨areaIndex (0,3,5),true,(194089/250000)⟩, ⟨areaIndex (0,3,4),true,(743431/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(291683/500000)⟩, ⟨areaIndex (0,4,8),false,(533821/1000000)⟩, ⟨areaIndex (0,3,8),true,(170017/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(46823/500000)⟩, ⟨areaIndex (1,3,6),false,(184067/500000)⟩, ⟨areaIndex (6,7,8),true,(144749/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(147497/500000)⟩, ⟨areaIndex (3,4,8),true,(19359/200000)⟩, ⟨areaIndex (0,5,6),false,(29771/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 51,[6, 209, 8],⟨areaIndex (2,6,8),true,(66279/200000)⟩⟩, .regular ⟨.polynomial 77,[11, 204, 32],⟨areaIndex (3,4,6),true,(86429/200000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 234, 7, 38, 6],⟨areaIndex (0,3,6),true,(17451/100000)⟩⟩, .regular ⟨.polynomial 68,[4, 206, 0, 207, 16],⟨areaIndex (0,3,8),true,(21729/125000)⟩⟩,
   .regular ⟨.polynomial 69,[253, 2, 1, 226, 11],⟨areaIndex (0,4,6),true,(19157/125000)⟩⟩, .regular ⟨.polynomial 70,[0, 208, 237, 3, 5],⟨areaIndex (0,3,6),true,(36349/200000)⟩⟩,
   .regular ⟨.polynomial 72,[2, 203, 26, 210, 9],⟨areaIndex (3,4,8),true,(51847/500000)⟩⟩, .regular ⟨.polynomial 13,[24, 210, 6, 0, 190],⟨areaIndex (4,6,8),true,(129589/500000)⟩⟩,
   .regular ⟨.polynomial 75,[200, 2, 3],⟨areaIndex (3,4,6),false,(473321/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 212, 1],⟨areaIndex (3,4,6),true,(7123/15625)⟩⟩,
   .regular ⟨.polynomial 40,[1, 3, 213],⟨areaIndex (4,6,8),false,(276627/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,6,8),false,(276627/1000000)⟩, ⟨areaIndex (3,4,6),true,(7123/15625)⟩, ⟨areaIndex (3,4,6),false,(473321/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(129589/500000)⟩, ⟨areaIndex (3,4,8),true,(51847/500000)⟩, ⟨areaIndex (0,3,6),true,(36349/200000)⟩,
   ⟨areaIndex (0,4,6),true,(19157/125000)⟩, ⟨areaIndex (0,3,8),true,(21729/125000)⟩, ⟨areaIndex (0,3,6),true,(17451/100000)⟩,
   ⟨areaIndex (3,4,6),true,(86429/200000)⟩, ⟨areaIndex (2,6,8),true,(66279/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,3,4), 6,6,8, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,3,4),false,(808321110037/1000000000000)⟩, ⟨areaIndex (3,4,6),true,(7123/15625)⟩, ⟨areaIndex (0,4,6),true,(19157/125000)⟩,
   ⟨areaIndex (0,3,6),true,(36349/200000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),false,(276627/1000000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hsub : zeroInputs.all (state15.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-1546711549794801/808321110037000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhhlStage1
