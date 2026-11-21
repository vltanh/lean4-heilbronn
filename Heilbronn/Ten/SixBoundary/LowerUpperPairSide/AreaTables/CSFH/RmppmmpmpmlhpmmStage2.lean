module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLHpmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhpmmStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((24819/200000),(393487/1000000)), ((4247/40000),(201211/500000)), ((58521/100000),(855573/1000000)), ((186181/250000),(907/1000)), ((1165687/2000000),(706497/1000000)), ((186181/250000),(1)), ((70437/500000),(9446/15625)), ((29021/200000),(137259/250000)), ((135379/200000),(841501/1000000)), ((314743/1000000),(138847/250000)), ((249081/1000000),(750337/2000000)), ((672057/1000000),(86837/100000)), ((13633/15625),(1)), ((31509/250000),(66057/125000))]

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
   Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(10818393999/15625000000)⟩, ⟨areaIndex (2,8,9),false,(134455144781/250000000000)⟩, ⟨areaIndex (2,7,9),false,(10940688893/50000000000)⟩,
   ⟨areaIndex (2,5,9),false,(9050596697/12500000000)⟩, ⟨areaIndex (2,4,9),false,(104010147781/250000000000)⟩, ⟨areaIndex (2,3,5),false,(94557547/100000000)⟩,
   ⟨areaIndex (2,3,4),false,(833872831/2000000000)⟩, ⟨areaIndex (1,5,8),false,(1444770739/4000000000)⟩, ⟨areaIndex (1,2,3),false,(339851993/500000000)⟩,
   ⟨areaIndex (0,5,8),false,(131444785997/400000000000)⟩, ⟨areaIndex (0,4,9),false,(1749547401533/2000000000000)⟩, ⟨areaIndex (0,4,5),false,(123764850957/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(175181/200000)⟩, ⟨areaIndex (0,2,5),false,(149880133713/200000000000)⟩, ⟨areaIndex (0,2,3),false,(832834857949/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(27211392971/200000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(24007918683/250000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(41597300479/200000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(1165687/2000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(108796367269/250000000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(186181/250000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(386078698623/2000000000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,3,8),true,(14268969741/40000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(186181/250000)⟩, ⟨areaIndex (1,3,4),true,(12871279/40000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(255644969663/2000000000000)⟩, ⟨areaIndex (0,5,7),true,(47550113823/200000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(1168557626029/2000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (10818393999/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (134455144781/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (10940688893/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (9050596697/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (104010147781/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (94557547/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (833872831/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (1444770739/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (339851993/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (131444785997/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (1749547401533/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (123764850957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (175181/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (149880133713/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (832834857949/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (27211392971/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (24007918683/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (41597300479/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (1165687/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (108796367269/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (186181/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,7,8) true true
      [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9])] (386078698623/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (14268969741/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (186181/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (12871279/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,7,8) true true
      [((-1),[8, 11]), ((1),[0, 8]), ((1),[9, 10]), ((-1),[0, 10])] (255644969663/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (47550113823/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1168557626029/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,8,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,8,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 0 5 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 0 7 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 3 7 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 8 2 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 2 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,5,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,7,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (2,8,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (3,5,9) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 0 8 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 3 5 2 4 8 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 4 8 0 2 3 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 5 8 0 1 3 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (4,5,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,3,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,3,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,5,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 4 3 5 8 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (0,4,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (4,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 7 0 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (4,7,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[44, 42, 17],⟨areaIndex (0,5,9),true,(339/800)⟩⟩, .regular ⟨.polynomial 1,[44, 43, 16],⟨areaIndex (0,8,9),true,(156911/500000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 37, 17],⟨areaIndex (1,8,9),true,(379039/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 32, 28],⟨areaIndex (2,3,4),true,(282031/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 37, 33],⟨areaIndex (3,4,7),false,(230937/1000000)⟩⟩, .regular ⟨.polynomial 4,[25, 24, 21],⟨areaIndex (4,5,9),true,(40257/125000)⟩⟩,
   .regular ⟨.polynomial 5,[54, 35, 53, 39, 12],⟨areaIndex (0,2,7),true,(285127/1000000)⟩⟩, .regular ⟨.polynomial 6,[41, 36, 40, 37, 13],⟨areaIndex (2,5,7),true,(296121/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[58, 41, 56, 47, 16],⟨areaIndex (0,3,7),true,(13313/100000)⟩⟩, .regular ⟨.polynomial 8,[55, 25, 8, 29, 9],⟨areaIndex (0,5,8),true,(94393/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[50, 26, 47, 32, 17],⟨areaIndex (3,5,9),true,(370443/1000000)⟩⟩, .regular ⟨.polynomial 10,[49, 27, 8, 33, 18],⟨areaIndex (3,8,9),true,(47361/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(47361/250000)⟩, ⟨areaIndex (3,5,9),true,(370443/1000000)⟩, ⟨areaIndex (0,5,8),true,(94393/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(13313/100000)⟩, ⟨areaIndex (2,5,7),true,(296121/1000000)⟩, ⟨areaIndex (0,2,7),true,(285127/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(40257/125000)⟩, ⟨areaIndex (3,4,7),false,(230937/1000000)⟩, ⟨areaIndex (2,3,4),true,(282031/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(379039/1000000)⟩, ⟨areaIndex (0,8,9),true,(156911/500000)⟩, ⟨areaIndex (0,5,9),true,(339/800)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[29, 59, 54, 42, 11, 41, 16],⟨areaIndex (0,5,7),true,(355617/1000000)⟩⟩, .regular ⟨.polynomial 12,[28, 60, 11, 42, 55, 41, 17],⟨areaIndex (0,7,8),true,(989/4000)⟩⟩,
   .regular ⟨.polynomial 13,[29, 10, 2, 43, 35, 42, 18],⟨areaIndex (3,7,8),true,(37971/250000)⟩⟩, .regular ⟨.polynomial 14,[11, 33, 44, 37, 48, 35, 10],⟨areaIndex (2,5,8),true,(188479/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 33, 45, 5, 49, 10, 19],⟨areaIndex (3,4,7),true,(125173/1000000)⟩⟩, .regular ⟨.polynomial 16,[13, 34, 43, 44, 47, 38, 22],⟨areaIndex (4,7,9),true,(94209/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[63, 8, 38],⟨areaIndex (0,4,5),true,(280393/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 61, 36],⟨areaIndex (0,5,9),true,(541617/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 62, 35],⟨areaIndex (0,8,9),true,(1733/4000)⟩⟩, .regular ⟨.polynomial 20,[28, 58, 37],⟨areaIndex (1,8,9),true,(425807/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[55, 51, 5],⟨areaIndex (2,3,4),true,(311173/1000000)⟩⟩, .regular ⟨.polynomial 22,[52, 50, 5],⟨areaIndex (2,4,9),true,(280209/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(280209/1000000)⟩, ⟨areaIndex (2,3,4),true,(311173/1000000)⟩, ⟨areaIndex (1,8,9),true,(425807/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(1733/4000)⟩, ⟨areaIndex (0,5,9),true,(541617/1000000)⟩, ⟨areaIndex (0,4,5),true,(280393/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(94209/1000000)⟩, ⟨areaIndex (3,4,7),true,(125173/1000000)⟩, ⟨areaIndex (2,5,8),true,(188479/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(37971/250000)⟩, ⟨areaIndex (0,7,8),true,(989/4000)⟩, ⟨areaIndex (0,5,7),true,(355617/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[46, 9, 42],⟨areaIndex (3,5,7),true,(84471/250000)⟩⟩, .regular ⟨.polynomial 24,[47, 13, 41],⟨areaIndex (3,5,9),true,(93861/250000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (0,2,5),true,(280393/1000000)⟩⟩, .regular ⟨.polynomial 26,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,5),false,(688827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[40, 49, 19, 74, 22, 58, 21],⟨areaIndex (2,7,8),true,(152399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[41, 50, 20, 75, 21, 13, 5],⟨areaIndex (3,7,8),true,(2474/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[37, 14, 60, 64, 3, 57],⟨areaIndex (3,5,7),false,(481633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[38, 15, 61, 65, 36, 55],⟨areaIndex (4,7,9),false,(209697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[5, 8, 25, 66, 84, 83, 82],⟨areaIndex (0,1,7),true,(76863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[6, 56, 18, 66, 65, 8],⟨areaIndex (3,8,9),true,(47419/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[36, 50, 62, 5, 12, 59, 58],⟨areaIndex (3,4,7),true,(65363/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(65363/500000)⟩, ⟨areaIndex (3,8,9),true,(47419/250000)⟩, ⟨areaIndex (0,1,7),true,(76863/500000)⟩,
   ⟨areaIndex (4,7,9),false,(209697/1000000)⟩, ⟨areaIndex (3,5,7),false,(481633/1000000)⟩, ⟨areaIndex (3,7,8),true,(2474/15625)⟩,
   ⟨areaIndex (2,7,8),true,(152399/1000000)⟩, ⟨areaIndex (2,4,5),false,(688827/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(280393/1000000)⟩, ⟨areaIndex (3,5,9),true,(93861/250000)⟩, ⟨areaIndex (3,5,7),true,(84471/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 54, 5, 58, 84, 9, 29],⟨areaIndex (0,2,8),true,(361171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[5, 55, 6, 59, 14, 8, 66],⟨areaIndex (2,4,8),false,(344769/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 56],⟨areaIndex (2,3,5),true,(752249/1000000)⟩⟩, .regular ⟨.polynomial 3,[72, 68, 3],⟨areaIndex (2,3,4),true,(158363/500000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 67, 55],⟨areaIndex (2,8,9),true,(338399/1000000)⟩⟩, .regular ⟨.polynomial 30,[63, 6, 57],⟨areaIndex (3,5,9),true,(93919/250000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 71, 75, 72, 48],⟨areaIndex (2,5,7),true,(297799/1000000)⟩⟩, .regular ⟨.polynomial 31,[4, 61, 0, 65, 11],⟨areaIndex (2,5,8),true,(202757/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 64, 89, 0, 6],⟨areaIndex (0,5,8),true,(152117/1000000)⟩⟩, .regular ⟨.polynomial 10,[83, 61, 23, 67, 52],⟨areaIndex (3,8,9),true,(100743/500000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 1, 72, 9, 7, 91, 17],⟨areaIndex (0,3,8),true,(220269/1000000)⟩⟩, .regular ⟨.polynomial 11,[64, 94, 89, 77, 27, 76, 51],⟨areaIndex (0,5,7),true,(95491/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(95491/250000)⟩, ⟨areaIndex (0,3,8),true,(220269/1000000)⟩, ⟨areaIndex (3,8,9),true,(100743/500000)⟩,
   ⟨areaIndex (0,5,8),true,(152117/1000000)⟩, ⟨areaIndex (2,5,8),true,(202757/1000000)⟩, ⟨areaIndex (2,5,7),true,(297799/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(93919/250000)⟩, ⟨areaIndex (2,8,9),true,(338399/1000000)⟩, ⟨areaIndex (2,3,4),true,(158363/500000)⟩,
   ⟨areaIndex (2,3,5),true,(752249/1000000)⟩, ⟨areaIndex (2,4,8),false,(344769/1000000)⟩, ⟨areaIndex (0,2,8),true,(361171/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 12,[63, 95, 27, 77, 90, 76, 52],⟨areaIndex (0,7,8),true,(136973/500000)⟩⟩, .regular ⟨.polynomial 13,[64, 9, 3, 78, 70, 77, 53],⟨areaIndex (3,7,8),true,(162331/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[78, 8, 9, 76, 26, 72, 22],⟨areaIndex (4,8,9),true,(18697/125000)⟩⟩, .regular ⟨.polynomial 35,[99, 71, 12, 96, 24, 75, 13],⟨areaIndex (0,3,5),true,(232877/500000)⟩⟩,
   .regular ⟨.polynomial 36,[102, 70, 91, 7, 18, 74, 59],⟨areaIndex (0,3,7),true,(30117/200000)⟩⟩, .regular ⟨.polynomial 16,[13, 70, 79, 80, 83, 74, 25],⟨areaIndex (4,7,9),true,(101773/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[99, 9, 74],⟨areaIndex (0,4,5),true,(338117/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 97, 72],⟨areaIndex (0,5,9),true,(141991/250000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 98, 71],⟨areaIndex (0,8,9),true,(229973/500000)⟩⟩, .regular ⟨.polynomial 23,[79, 7, 75],⟨areaIndex (3,5,7),true,(348331/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[80, 12, 74],⟨areaIndex (3,5,9),true,(193743/500000)⟩⟩, .regular ⟨.polynomial 37,[79, 8, 75],⟨areaIndex (4,5,9),true,(41947/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(41947/125000)⟩, ⟨areaIndex (3,5,9),true,(193743/500000)⟩, ⟨areaIndex (3,5,7),true,(348331/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(229973/500000)⟩, ⟨areaIndex (0,5,9),true,(141991/250000)⟩, ⟨areaIndex (0,4,5),true,(338117/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(101773/1000000)⟩, ⟨areaIndex (0,3,7),true,(30117/200000)⟩, ⟨areaIndex (0,3,5),true,(232877/500000)⟩,
   ⟨areaIndex (4,8,9),true,(18697/125000)⟩, ⟨areaIndex (3,7,8),true,(162331/1000000)⟩, ⟨areaIndex (0,7,8),true,(136973/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 25,[5],⟨areaIndex (0,2,5),true,(338117/1000000)⟩⟩, .regular ⟨.polynomial 27,[21],⟨areaIndex (2,4,5),false,(341637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[73, 82, 17, 107, 55, 91, 19],⟨areaIndex (2,7,8),true,(38163/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[74, 83, 18, 108, 10, 27, 5],⟨areaIndex (3,7,8),true,(166413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[36, 6, 21, 97, 115, 114, 113],⟨areaIndex (0,1,7),true,(15407/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[3, 85, 21, 93, 69, 68],⟨areaIndex (2,8,9),false,(534099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[70, 12, 93, 95, 5, 11, 10],⟨areaIndex (0,5,7),true,(48687/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 82, 94, 4, 27, 91, 90],⟨areaIndex (3,4,7),true,(32989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[36, 86, 4, 90, 116, 7, 61],⟨areaIndex (0,2,8),true,(191193/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[37, 87, 5, 91, 17, 2],⟨areaIndex (0,5,8),true,(82571/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 88],⟨areaIndex (2,3,5),true,(376251/500000)⟩⟩, .regular ⟨.polynomial 38,[24, 1, 93],⟨areaIndex (0,3,5),true,(478411/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(478411/1000000)⟩, ⟨areaIndex (2,3,5),true,(376251/500000)⟩, ⟨areaIndex (0,5,8),true,(82571/500000)⟩,
   ⟨areaIndex (0,2,8),true,(191193/500000)⟩, ⟨areaIndex (3,4,7),true,(32989/250000)⟩, ⟨areaIndex (0,5,7),true,(48687/125000)⟩,
   ⟨areaIndex (2,8,9),false,(534099/1000000)⟩, ⟨areaIndex (0,1,7),true,(15407/100000)⟩, ⟨areaIndex (3,7,8),true,(166413/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(38163/250000)⟩, ⟨areaIndex (2,4,5),false,(341637/500000)⟩, ⟨areaIndex (0,2,5),true,(338117/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 0,[5, 114, 89],⟨areaIndex (0,5,9),true,(71937/125000)⟩⟩, .regular ⟨.polynomial 3,[106, 102, 5],⟨areaIndex (2,3,4),true,(79489/250000)⟩⟩,
   .regular ⟨.polynomial 39,[96, 10, 92],⟨areaIndex (3,5,7),true,(352413/1000000)⟩⟩, .regular ⟨.polynomial 6,[4, 104, 108, 105, 81],⟨areaIndex (2,5,7),true,(4654/15625)⟩⟩,
   .regular ⟨.polynomial 40,[4, 94, 9, 98, 44],⟨areaIndex (0,5,8),true,(83793/500000)⟩⟩, .regular ⟨.polynomial 33,[3, 0, 103, 8, 6, 122, 15],⟨areaIndex (0,3,8),true,(232453/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[95, 125, 120, 108, 5, 107, 82],⟨areaIndex (0,5,7),true,(389537/1000000)⟩⟩, .regular ⟨.polynomial 12,[94, 126, 22, 108, 121, 107, 83],⟨areaIndex (0,7,8),true,(139957/500000)⟩⟩,
   .regular ⟨.polynomial 36,[130, 98, 119, 3, 15, 102, 87],⟨areaIndex (0,3,7),true,(154657/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 98, 110, 22, 114, 21, 84],⟨areaIndex (3,4,7),true,(133713/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 99, 108, 109, 112, 103, 54],⟨areaIndex (4,7,9),true,(1019/10000)⟩⟩, .regular ⟨.polynomial 41,[5, 6, 105],⟨areaIndex (0,3,5),true,(493039/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(493039/1000000)⟩, ⟨areaIndex (4,7,9),true,(1019/10000)⟩, ⟨areaIndex (3,4,7),true,(133713/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(154657/1000000)⟩, ⟨areaIndex (0,7,8),true,(139957/500000)⟩, ⟨areaIndex (0,5,7),true,(389537/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(232453/1000000)⟩, ⟨areaIndex (0,5,8),true,(83793/500000)⟩, ⟨areaIndex (2,5,7),true,(4654/15625)⟩,
   ⟨areaIndex (3,5,7),true,(352413/1000000)⟩, ⟨areaIndex (2,3,4),true,(79489/250000)⟩, ⟨areaIndex (0,5,9),true,(71937/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[129, 7, 104],⟨areaIndex (0,4,5),true,(176793/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 127, 102],⟨areaIndex (0,5,9),true,(575537/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 128, 101],⟨areaIndex (0,8,9),true,(232957/500000)⟩⟩, .regular ⟨.polynomial 21,[120, 116, 5],⟨areaIndex (2,3,4),true,(319713/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (0,2,5),true,(176793/500000)⟩⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (2,4,5),false,(680287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[101, 110, 13, 135, 83, 119, 14],⟨areaIndex (2,7,8),true,(7633/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[102, 111, 14, 136, 10, 9, 16],⟨areaIndex (3,7,8),true,(169727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[64, 17, 16, 125, 143, 142, 141],⟨areaIndex (0,1,7),true,(154081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[65, 18, 17, 126, 5, 119],⟨areaIndex (3,4,7),true,(133759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[98, 11, 121, 123, 5, 9, 8],⟨areaIndex (0,5,7),true,(252/625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[63, 113, 3, 117, 143, 6, 88],⟨areaIndex (0,2,8),true,(194101/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(194101/500000)⟩, ⟨areaIndex (0,5,7),true,(252/625)⟩, ⟨areaIndex (3,4,7),true,(133759/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(154081/1000000)⟩, ⟨areaIndex (3,7,8),true,(169727/1000000)⟩, ⟨areaIndex (2,7,8),true,(7633/50000)⟩,
   ⟨areaIndex (2,4,5),false,(680287/1000000)⟩, ⟨areaIndex (0,2,5),true,(176793/500000)⟩, ⟨areaIndex (2,3,4),true,(319713/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(232957/500000)⟩, ⟨areaIndex (0,5,9),true,(575537/1000000)⟩, ⟨areaIndex (0,4,5),true,(176793/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[64, 114, 4, 118, 12, 1],⟨areaIndex (0,5,8),true,(173057/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 115],⟨areaIndex (2,3,5),true,(75251/100000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 1, 120],⟨areaIndex (0,3,5),true,(49851/100000)⟩⟩, .regular ⟨.polynomial 0,[4, 141, 116],⟨areaIndex (0,5,9),true,(1473/2500)⟩⟩,
   .regular ⟨.polynomial 3,[133, 129, 6],⟨areaIndex (2,3,4),true,(319759/1000000)⟩⟩, .regular ⟨.polynomial 39,[123, 9, 119],⟨areaIndex (3,5,7),true,(355727/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 131, 135, 132, 108],⟨areaIndex (2,5,7),true,(148929/500000)⟩⟩, .regular ⟨.polynomial 42,[2, 1, 136, 129, 75],⟨areaIndex (3,4,7),true,(26989/200000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 122, 9, 126, 72],⟨areaIndex (0,5,8),true,(174113/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 0, 131, 9, 7, 150, 15],⟨areaIndex (0,3,8),true,(118891/500000)⟩⟩,
   .regular ⟨.polynomial 12,[121, 153, 19, 135, 148, 134, 110],⟨areaIndex (0,7,8),true,(8789/31250)⟩⟩, .regular ⟨.polynomial 36,[157, 125, 146, 2, 14, 129, 114],⟨areaIndex (0,3,7),true,(7817/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(7817/50000)⟩, ⟨areaIndex (0,7,8),true,(8789/31250)⟩, ⟨areaIndex (0,3,8),true,(118891/500000)⟩,
   ⟨areaIndex (0,5,8),true,(174113/1000000)⟩, ⟨areaIndex (3,4,7),true,(26989/200000)⟩, ⟨areaIndex (2,5,7),true,(148929/500000)⟩,
   ⟨areaIndex (3,5,7),true,(355727/1000000)⟩, ⟨areaIndex (2,3,4),true,(319759/1000000)⟩, ⟨areaIndex (0,5,9),true,(1473/2500)⟩,
   ⟨areaIndex (0,3,5),true,(49851/100000)⟩, ⟨areaIndex (2,3,5),true,(75251/100000)⟩, ⟨areaIndex (0,5,8),true,(173057/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[7, 125, 134, 135, 138, 129, 80],⟨areaIndex (4,7,9),true,(25521/250000)⟩⟩, .regular ⟨.polynomial 41,[3, 4, 131],⟨areaIndex (0,3,5),true,(100979/200000)⟩⟩,
   .regular ⟨.polynomial 17,[155, 5, 130],⟨areaIndex (0,4,5),true,(360113/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 153, 126],⟨areaIndex (0,8,9),true,(29203/62500)⟩⟩,
   .regular ⟨.polynomial 21,[145, 141, 8],⟨areaIndex (2,3,4),true,(64189/200000)⟩⟩, .regular ⟨.polynomial 43,[10, 140, 130],⟨areaIndex (2,5,9),true,(241929/500000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (0,2,5),true,(360113/1000000)⟩⟩, .regular ⟨.polynomial 26,[17],⟨areaIndex (3,4,5),false,(24749/100000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(135811/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[128, 137, 12, 162, 167, 158, 157],⟨areaIndex (1,3,8),true,(90257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[129, 138, 13, 163, 10, 14, 16],⟨areaIndex (3,7,8),true,(8567/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[91, 17, 16, 152, 170, 169, 168],⟨areaIndex (0,1,7),true,(77041/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(77041/500000)⟩, ⟨areaIndex (3,7,8),true,(8567/50000)⟩, ⟨areaIndex (1,3,8),true,(90257/250000)⟩,
   ⟨areaIndex (2,4,5),false,(135811/200000)⟩, ⟨areaIndex (3,4,5),false,(24749/100000)⟩, ⟨areaIndex (0,2,5),true,(360113/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(241929/500000)⟩, ⟨areaIndex (2,3,4),true,(64189/200000)⟩, ⟨areaIndex (0,8,9),true,(29203/62500)⟩,
   ⟨areaIndex (0,4,5),true,(360113/1000000)⟩, ⟨areaIndex (0,3,5),true,(100979/200000)⟩, ⟨areaIndex (4,7,9),true,(25521/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[92, 18, 17, 153, 7, 146],⟨areaIndex (3,4,7),true,(135411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[125, 12, 148, 150, 6, 10, 21],⟨areaIndex (0,5,7),true,(205661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[90, 140, 3, 144, 170, 7, 115],⟨areaIndex (0,2,8),true,(390753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[91, 141, 4, 145, 13, 1],⟨areaIndex (0,5,8),true,(35383/200000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 0, 146],⟨areaIndex (0,3,5),true,(507697/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 167, 142],⟨areaIndex (0,5,9),true,(298661/500000)⟩⟩,
   .regular ⟨.polynomial 3,[159, 155, 5],⟨areaIndex (2,3,4),true,(321411/1000000)⟩⟩, .regular ⟨.polynomial 39,[149, 8, 145],⟨areaIndex (3,5,7),true,(17867/50000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 0, 161, 154, 100],⟨areaIndex (3,4,7),true,(27233/200000)⟩⟩, .regular ⟨.polynomial 40,[4, 147, 7, 151, 97],⟨areaIndex (0,5,8),true,(11091/62500)⟩⟩,
   .regular ⟨.polynomial 10,[12, 146, 108, 152, 137],⟨areaIndex (3,8,9),true,(101297/500000)⟩⟩, .regular ⟨.polynomial 33,[4, 1, 157, 8, 33, 176, 14],⟨areaIndex (0,3,8),true,(240569/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(240569/1000000)⟩, ⟨areaIndex (3,8,9),true,(101297/500000)⟩, ⟨areaIndex (0,5,8),true,(11091/62500)⟩,
   ⟨areaIndex (3,4,7),true,(27233/200000)⟩, ⟨areaIndex (3,5,7),true,(17867/50000)⟩, ⟨areaIndex (2,3,4),true,(321411/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(298661/500000)⟩, ⟨areaIndex (0,3,5),true,(507697/1000000)⟩, ⟨areaIndex (0,5,8),true,(35383/200000)⟩,
   ⟨areaIndex (0,2,8),true,(390753/1000000)⟩, ⟨areaIndex (0,5,7),true,(205661/500000)⟩, ⟨areaIndex (3,4,7),true,(135411/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 12,[147, 179, 20, 161, 174, 160, 136],⟨areaIndex (0,7,8),true,(140773/500000)⟩⟩, .regular ⟨.polynomial 36,[183, 151, 172, 3, 13, 155, 140],⟨areaIndex (0,3,7),true,(157201/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 151, 160, 161, 164, 155, 106],⟨areaIndex (4,7,9),true,(51127/500000)⟩⟩, .regular ⟨.polynomial 41,[3, 5, 157],⟨areaIndex (0,3,5),true,(20441/40000)⟩⟩,
   .regular ⟨.polynomial 17,[181, 6, 156],⟨areaIndex (0,4,5),true,(5679/15625)⟩⟩, .regular ⟨.polynomial 19,[4, 179, 152],⟨areaIndex (0,8,9),true,(233773/500000)⟩⟩,
   .regular ⟨.polynomial 21,[171, 167, 9],⟨areaIndex (2,3,4),true,(64433/200000)⟩⟩, .regular ⟨.polynomial 22,[168, 166, 4],⟨areaIndex (2,4,9),true,(144127/500000)⟩⟩,
   .regular ⟨.polynomial 24,[162, 9, 156],⟨areaIndex (3,5,9),true,(194297/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(5679/15625)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(135567/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[154, 163, 13, 188, 9, 14, 15],⟨areaIndex (3,7,8),true,(34513/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(34513/200000)⟩, ⟨areaIndex (2,4,5),false,(135567/200000)⟩, ⟨areaIndex (0,2,5),true,(5679/15625)⟩,
   ⟨areaIndex (3,5,9),true,(194297/500000)⟩, ⟨areaIndex (2,4,9),true,(144127/500000)⟩, ⟨areaIndex (2,3,4),true,(64433/200000)⟩,
   ⟨areaIndex (0,8,9),true,(233773/500000)⟩, ⟨areaIndex (0,4,5),true,(5679/15625)⟩, ⟨areaIndex (0,3,5),true,(20441/40000)⟩,
   ⟨areaIndex (4,7,9),true,(51127/500000)⟩, ⟨areaIndex (0,3,7),true,(157201/1000000)⟩, ⟨areaIndex (0,7,8),true,(140773/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[116, 16, 41, 177, 5, 170],⟨areaIndex (3,4,7),true,(68231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[149, 10, 172, 174, 3, 8, 19],⟨areaIndex (0,5,7),true,(415733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[114, 164, 2, 168, 194, 4, 139],⟨areaIndex (0,2,8),true,(196071/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[115, 165, 3, 169, 11, 1],⟨areaIndex (0,5,8),true,(3579/20000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 0, 170],⟨areaIndex (0,3,5),true,(512519/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 191, 166],⟨areaIndex (0,5,9),true,(601733/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[183, 179, 5],⟨areaIndex (2,3,4),true,(161231/500000)⟩⟩, .regular ⟨.polynomial 39,[173, 7, 169],⟨areaIndex (3,5,7),true,(71713/200000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 0, 185, 178, 124],⟨areaIndex (3,4,7),true,(68507/500000)⟩⟩, .regular ⟨.polynomial 40,[4, 171, 7, 175, 121],⟨areaIndex (0,5,8),true,(179239/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 0, 180, 7, 56, 199, 11],⟨areaIndex (0,3,8),true,(60579/250000)⟩⟩, .regular ⟨.polynomial 12,[170, 202, 17, 184, 197, 183, 159],⟨areaIndex (0,7,8),true,(281613/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(281613/1000000)⟩, ⟨areaIndex (0,3,8),true,(60579/250000)⟩, ⟨areaIndex (0,5,8),true,(179239/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(68507/500000)⟩, ⟨areaIndex (3,5,7),true,(71713/200000)⟩, ⟨areaIndex (2,3,4),true,(161231/500000)⟩,
   ⟨areaIndex (0,5,9),true,(601733/1000000)⟩, ⟨areaIndex (0,3,5),true,(512519/1000000)⟩, ⟨areaIndex (0,5,8),true,(3579/20000)⟩,
   ⟨areaIndex (0,2,8),true,(196071/500000)⟩, ⟨areaIndex (0,5,7),true,(415733/1000000)⟩, ⟨areaIndex (3,4,7),true,(68231/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 44,[178, 16, 172, 5, 15, 184, 13],⟨areaIndex (3,8,9),true,(203027/1000000)⟩⟩, .regular ⟨.polynomial 36,[207, 175, 196, 3, 37, 179, 164],⟨areaIndex (0,3,7),true,(7883/50000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 175, 184, 185, 188, 179, 130],⟨areaIndex (4,7,9),true,(51181/500000)⟩⟩, .regular ⟨.polynomial 41,[4, 5, 181],⟨areaIndex (0,3,5),true,(102911/200000)⟩⟩,
   .regular ⟨.polynomial 17,[205, 6, 180],⟨areaIndex (0,4,5),true,(365239/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 203, 176],⟨areaIndex (0,8,9),true,(467613/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[195, 191, 9],⟨areaIndex (2,3,4),true,(161507/500000)⟩⟩, .regular ⟨.polynomial 22,[192, 190, 4],⟨areaIndex (2,4,9),true,(144181/500000)⟩⟩,
   .regular ⟨.polynomial 24,[186, 7, 180],⟨areaIndex (3,5,9),true,(389027/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(365239/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(338493/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[178, 187, 13, 212, 9, 14, 15],⟨areaIndex (3,7,8),true,(43353/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(43353/250000)⟩, ⟨areaIndex (2,4,5),false,(338493/500000)⟩, ⟨areaIndex (0,2,5),true,(365239/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(389027/1000000)⟩, ⟨areaIndex (2,4,9),true,(144181/500000)⟩, ⟨areaIndex (2,3,4),true,(161507/500000)⟩,
   ⟨areaIndex (0,8,9),true,(467613/1000000)⟩, ⟨areaIndex (0,4,5),true,(365239/1000000)⟩, ⟨areaIndex (0,3,5),true,(102911/200000)⟩,
   ⟨areaIndex (4,7,9),true,(51181/500000)⟩, ⟨areaIndex (0,3,7),true,(7883/50000)⟩, ⟨areaIndex (3,8,9),true,(203027/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[140, 16, 65, 201, 5, 194],⟨areaIndex (3,4,7),true,(137233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[173, 10, 196, 198, 3, 8, 19],⟨areaIndex (0,5,7),true,(418103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[138, 188, 2, 192, 218, 4, 163],⟨areaIndex (0,2,8),true,(392921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[139, 189, 3, 193, 11, 1],⟨areaIndex (0,5,8),true,(180089/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 0, 194],⟨areaIndex (0,3,5),true,(103081/200000)⟩⟩, .regular ⟨.polynomial 0,[3, 215, 190],⟨areaIndex (0,5,9),true,(604103/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[207, 203, 5],⟨areaIndex (2,3,4),true,(323233/1000000)⟩⟩, .regular ⟨.polynomial 39,[197, 7, 193],⟨areaIndex (3,5,7),true,(89853/250000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 0, 209, 202, 148],⟨areaIndex (3,4,7),true,(137621/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 195, 7, 199, 145],⟨areaIndex (0,5,8),true,(180253/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 0, 204, 7, 80, 223, 11],⟨areaIndex (0,3,8),true,(48683/200000)⟩⟩, .regular ⟨.polynomial 12,[194, 226, 17, 208, 221, 207, 183],⟨areaIndex (0,7,8),true,(70407/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(70407/250000)⟩, ⟨areaIndex (0,3,8),true,(48683/200000)⟩, ⟨areaIndex (0,5,8),true,(180253/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(137621/1000000)⟩, ⟨areaIndex (3,5,7),true,(89853/250000)⟩, ⟨areaIndex (2,3,4),true,(323233/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(604103/1000000)⟩, ⟨areaIndex (0,3,5),true,(103081/200000)⟩, ⟨areaIndex (0,5,8),true,(180089/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(392921/1000000)⟩, ⟨areaIndex (0,5,7),true,(418103/1000000)⟩, ⟨areaIndex (3,4,7),true,(137233/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 44,[202, 16, 196, 5, 15, 208, 13],⟨areaIndex (3,8,9),true,(40707/200000)⟩⟩, .regular ⟨.polynomial 36,[231, 199, 220, 3, 61, 203, 188],⟨areaIndex (0,3,7),true,(157921/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 199, 208, 209, 212, 203, 154],⟨areaIndex (4,7,9),true,(102441/1000000)⟩⟩, .regular ⟨.polynomial 41,[4, 5, 205],⟨areaIndex (0,3,5),true,(129167/250000)⟩⟩,
   .regular ⟨.polynomial 17,[229, 6, 204],⟨areaIndex (0,4,5),true,(366253/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 227, 200],⟨areaIndex (0,8,9),true,(116907/250000)⟩⟩,
   .regular ⟨.polynomial 21,[219, 215, 9],⟨areaIndex (2,3,4),true,(323621/1000000)⟩⟩, .regular ⟨.polynomial 22,[216, 214, 4],⟨areaIndex (2,4,9),true,(288441/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[210, 7, 204],⟨areaIndex (3,5,9),true,(77907/200000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(366253/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(676379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[202, 211, 13, 236, 9, 14, 15],⟨areaIndex (3,7,8),true,(174003/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(174003/1000000)⟩, ⟨areaIndex (2,4,5),false,(676379/1000000)⟩, ⟨areaIndex (0,2,5),true,(366253/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(77907/200000)⟩, ⟨areaIndex (2,4,9),true,(288441/1000000)⟩, ⟨areaIndex (2,3,4),true,(323621/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(116907/250000)⟩, ⟨areaIndex (0,4,5),true,(366253/1000000)⟩, ⟨areaIndex (0,3,5),true,(129167/250000)⟩,
   ⟨areaIndex (4,7,9),true,(102441/1000000)⟩, ⟨areaIndex (0,3,7),true,(157921/1000000)⟩, ⟨areaIndex (3,8,9),true,(40707/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[164, 16, 89, 225, 5, 218],⟨areaIndex (3,4,7),true,(5511/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[197, 10, 220, 222, 3, 8, 19],⟨areaIndex (0,5,7),true,(419421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[162, 212, 2, 216, 242, 4, 187],⟨areaIndex (0,2,8),true,(196693/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[163, 213, 3, 217, 11, 1],⟨areaIndex (0,5,8),true,(11297/62500)⟩⟩,
   .regular ⟨.polynomial 38,[17, 0, 218],⟨areaIndex (0,3,5),true,(517167/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 239, 214],⟨areaIndex (0,5,9),true,(605421/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[231, 227, 5],⟨areaIndex (2,3,4),true,(12951/40000)⟩⟩, .regular ⟨.polynomial 39,[221, 7, 217],⟨areaIndex (3,5,7),true,(360003/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 0, 233, 226, 172],⟨areaIndex (3,4,7),true,(138047/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 219, 7, 223, 169],⟨areaIndex (0,5,8),true,(11303/62500)⟩⟩,
   .regular ⟨.polynomial 33,[3, 0, 228, 7, 104, 247, 11],⟨areaIndex (0,3,8),true,(244127/1000000)⟩⟩, .regular ⟨.polynomial 12,[218, 250, 17, 232, 245, 231, 207],⟨areaIndex (0,7,8),true,(281631/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(281631/1000000)⟩, ⟨areaIndex (0,3,8),true,(244127/1000000)⟩, ⟨areaIndex (0,5,8),true,(11303/62500)⟩,
   ⟨areaIndex (3,4,7),true,(138047/1000000)⟩, ⟨areaIndex (3,5,7),true,(360003/1000000)⟩, ⟨areaIndex (2,3,4),true,(12951/40000)⟩,
   ⟨areaIndex (0,5,9),true,(605421/1000000)⟩, ⟨areaIndex (0,3,5),true,(517167/1000000)⟩, ⟨areaIndex (0,5,8),true,(11297/62500)⟩,
   ⟨areaIndex (0,2,8),true,(196693/500000)⟩, ⟨areaIndex (0,5,7),true,(419421/1000000)⟩, ⟨areaIndex (3,4,7),true,(5511/40000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 44,[226, 16, 220, 5, 15, 232, 13],⟨areaIndex (3,8,9),true,(203959/1000000)⟩⟩, .regular ⟨.polynomial 36,[255, 223, 244, 3, 85, 227, 212],⟨areaIndex (0,3,7),true,(79037/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 223, 232, 233, 236, 227, 178],⟨areaIndex (4,7,9),true,(3203/31250)⟩⟩, .regular ⟨.polynomial 41,[4, 5, 229],⟨areaIndex (0,3,5),true,(20719/40000)⟩⟩,
   .regular ⟨.polynomial 17,[253, 6, 228],⟨areaIndex (0,4,5),true,(5732/15625)⟩⟩, .regular ⟨.polynomial 19,[5, 251, 224],⟨areaIndex (0,8,9),true,(467631/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[243, 239, 9],⟨areaIndex (2,3,4),true,(324047/1000000)⟩⟩, .regular ⟨.polynomial 22,[240, 238, 4],⟨areaIndex (2,4,9),true,(18031/62500)⟩⟩,
   .regular ⟨.polynomial 24,[234, 7, 228],⟨areaIndex (3,5,9),true,(389959/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(5732/15625)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(675953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[229, 248, 9, 208, 260, 243, 239],⟨areaIndex (4,7,8),true,(14353/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(14353/125000)⟩, ⟨areaIndex (2,4,5),false,(675953/1000000)⟩, ⟨areaIndex (0,2,5),true,(5732/15625)⟩,
   ⟨areaIndex (3,5,9),true,(389959/1000000)⟩, ⟨areaIndex (2,4,9),true,(18031/62500)⟩, ⟨areaIndex (2,3,4),true,(324047/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(467631/1000000)⟩, ⟨areaIndex (0,4,5),true,(5732/15625)⟩, ⟨areaIndex (0,3,5),true,(20719/40000)⟩,
   ⟨areaIndex (4,7,9),true,(3203/31250)⟩, ⟨areaIndex (0,3,7),true,(79037/500000)⟩, ⟨areaIndex (3,8,9),true,(203959/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[227, 236, 14, 261, 10, 15, 16],⟨areaIndex (3,7,8),true,(174413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[223, 16, 246, 250, 2, 101],⟨areaIndex (4,5,7),false,(429607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[190, 18, 115, 251, 7, 244],⟨areaIndex (3,4,7),true,(27631/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[223, 12, 246, 248, 5, 10, 21],⟨areaIndex (0,5,7),true,(420177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[188, 238, 3, 242, 268, 6, 213],⟨areaIndex (0,2,8),true,(393671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[189, 239, 4, 243, 13, 1],⟨areaIndex (0,5,8),true,(3623/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[190, 240, 5, 244, 11, 7, 251],⟨areaIndex (2,4,8),false,(334381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 241, 7, 243, 107, 218],⟨areaIndex (3,4,8),false,(190331/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[21, 2, 246],⟨areaIndex (0,3,5),true,(518277/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 267, 242],⟨areaIndex (0,5,9),true,(606177/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[259, 255, 7],⟨areaIndex (2,3,4),true,(64831/200000)⟩⟩, .regular ⟨.polynomial 39,[249, 10, 245],⟨areaIndex (3,5,7),true,(360413/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(360413/1000000)⟩, ⟨areaIndex (2,3,4),true,(64831/200000)⟩, ⟨areaIndex (0,5,9),true,(606177/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(518277/1000000)⟩, ⟨areaIndex (3,4,8),false,(190331/1000000)⟩, ⟨areaIndex (2,4,8),false,(334381/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3623/20000)⟩, ⟨areaIndex (0,2,8),true,(393671/1000000)⟩, ⟨areaIndex (0,5,7),true,(420177/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(27631/200000)⟩, ⟨areaIndex (4,5,7),false,(429607/1000000)⟩, ⟨areaIndex (3,7,8),true,(174413/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[1, 0, 261, 254, 200],⟨areaIndex (3,4,7),true,(17293/125000)⟩⟩, .regular ⟨.polynomial 40,[4, 247, 9, 251, 197],⟨areaIndex (0,5,8),true,(22651/125000)⟩⟩,
   .regular ⟨.polynomial 45,[275, 246, 20, 250, 239],⟨areaIndex (4,8,9),true,(158663/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 1, 257, 10, 133, 276, 16],⟨areaIndex (0,3,8),true,(122297/500000)⟩⟩,
   .regular ⟨.polynomial 12,[247, 279, 22, 261, 274, 260, 236],⟨areaIndex (0,7,8),true,(8801/31250)⟩⟩, .regular ⟨.polynomial 44,[255, 21, 249, 6, 20, 261, 18],⟨areaIndex (3,8,9),true,(102139/500000)⟩⟩,
   .regular ⟨.polynomial 36,[284, 252, 273, 4, 114, 256, 241],⟨areaIndex (0,3,7),true,(158167/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 252, 261, 262, 265, 256, 207],⟨areaIndex (4,7,9),true,(20507/200000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 6, 258],⟨areaIndex (0,3,5),true,(259401/500000)⟩⟩, .regular ⟨.polynomial 17,[282, 7, 257],⟨areaIndex (0,4,5),true,(45901/125000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 280, 253],⟨areaIndex (0,8,9),true,(29227/62500)⟩⟩, .regular ⟨.polynomial 21,[272, 268, 10],⟨areaIndex (2,3,4),true,(40543/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(40543/125000)⟩, ⟨areaIndex (0,8,9),true,(29227/62500)⟩, ⟨areaIndex (0,4,5),true,(45901/125000)⟩,
   ⟨areaIndex (0,3,5),true,(259401/500000)⟩, ⟨areaIndex (4,7,9),true,(20507/200000)⟩, ⟨areaIndex (0,3,7),true,(158167/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(102139/500000)⟩, ⟨areaIndex (0,7,8),true,(8801/31250)⟩, ⟨areaIndex (0,3,8),true,(122297/500000)⟩,
   ⟨areaIndex (4,8,9),true,(158663/1000000)⟩, ⟨areaIndex (0,5,8),true,(22651/125000)⟩, ⟨areaIndex (3,4,7),true,(17293/125000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[269, 267, 4],⟨areaIndex (2,4,9),true,(57707/200000)⟩⟩, .regular ⟨.polynomial 24,[263, 7, 257],⟨areaIndex (3,5,9),true,(195139/500000)⟩⟩,
   .regular ⟨.polynomial 37,[262, 11, 258],⟨areaIndex (4,5,9),true,(344663/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (0,2,5),true,(45901/125000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(84457/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[259, 278, 10, 238, 290, 273, 269],⟨areaIndex (4,7,8),true,(114837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[257, 266, 16, 291, 11, 17, 18],⟨areaIndex (3,7,8),true,(21837/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, true⟩,[253, 18, 276, 280, 24, 23],⟨areaIndex (4,7,8),false,(45533/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[220, 20, 145, 281, 8, 274],⟨areaIndex (3,4,7),true,(138419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[253, 13, 276, 278, 5, 11, 23],⟨areaIndex (0,5,7),true,(210313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[218, 268, 3, 272, 298, 6, 243],⟨areaIndex (0,2,8),true,(393849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[219, 269, 4, 273, 14, 1],⟨areaIndex (0,5,8),true,(181397/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(181397/1000000)⟩, ⟨areaIndex (0,2,8),true,(393849/1000000)⟩, ⟨areaIndex (0,5,7),true,(210313/500000)⟩,
   ⟨areaIndex (3,4,7),true,(138419/1000000)⟩, ⟨areaIndex (4,7,8),false,(45533/200000)⟩, ⟨areaIndex (3,7,8),true,(21837/125000)⟩,
   ⟨areaIndex (4,7,8),true,(114837/1000000)⟩, ⟨areaIndex (2,4,5),false,(84457/125000)⟩, ⟨areaIndex (0,2,5),true,(45901/125000)⟩,
   ⟨areaIndex (4,5,9),true,(344663/1000000)⟩, ⟨areaIndex (3,5,9),true,(195139/500000)⟩, ⟨areaIndex (2,4,9),true,(57707/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[20, 0, 274],⟨areaIndex (0,3,5),true,(518991/1000000)⟩⟩, .regular ⟨.polynomial 46,[298, 1, 273],⟨areaIndex (0,4,5),true,(367397/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 296, 271],⟨areaIndex (0,5,9),true,(303313/500000)⟩⟩, .regular ⟨.polynomial 3,[288, 284, 6],⟨areaIndex (2,3,4),true,(324419/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[278, 9, 274],⟨areaIndex (3,5,7),true,(45087/125000)⟩⟩, .regular ⟨.polynomial 47,[277, 11, 275],⟨areaIndex (4,5,7),true,(300837/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 1, 291, 284, 230],⟨areaIndex (3,4,7),true,(2771/20000)⟩⟩, .regular ⟨.polynomial 48,[306, 285, 5, 3, 14],⟨areaIndex (0,3,4),true,(256829/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 278, 10, 282, 228],⟨areaIndex (0,5,8),true,(181433/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 0, 287, 10, 163, 306, 16],⟨areaIndex (0,3,8),true,(48981/200000)⟩⟩,
   .regular ⟨.polynomial 44,[284, 21, 278, 6, 20, 290, 17],⟨areaIndex (3,8,9),true,(51127/250000)⟩⟩, .regular ⟨.polynomial 49,[311, 5, 10, 292, 19, 4, 235],⟨areaIndex (0,4,7),true,(42437/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(42437/125000)⟩, ⟨areaIndex (3,8,9),true,(51127/250000)⟩, ⟨areaIndex (0,3,8),true,(48981/200000)⟩,
   ⟨areaIndex (0,5,8),true,(181433/1000000)⟩, ⟨areaIndex (0,3,4),true,(256829/1000000)⟩, ⟨areaIndex (3,4,7),true,(2771/20000)⟩,
   ⟨areaIndex (4,5,7),true,(300837/1000000)⟩, ⟨areaIndex (3,5,7),true,(45087/125000)⟩, ⟨areaIndex (2,3,4),true,(324419/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(303313/500000)⟩, ⟨areaIndex (0,4,5),true,(367397/1000000)⟩, ⟨areaIndex (0,3,5),true,(518991/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[314, 282, 303, 3, 144, 286, 271],⟨areaIndex (0,3,7),true,(6329/40000)⟩⟩, .regular ⟨.polynomial 16,[9, 282, 291, 292, 295, 286, 237],⟨areaIndex (4,7,9),true,(51281/500000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 5, 288],⟨areaIndex (0,3,5),true,(259669/500000)⟩⟩, .regular ⟨.polynomial 17,[312, 6, 287],⟨areaIndex (0,4,5),true,(367433/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[301, 297, 9],⟨areaIndex (2,3,4),true,(6491/20000)⟩⟩, .regular ⟨.polynomial 22,[298, 296, 3],⟨areaIndex (2,4,9),true,(144281/500000)⟩⟩,
   .regular ⟨.polynomial 24,[292, 7, 286],⟨areaIndex (3,5,9),true,(97627/250000)⟩⟩, .regular ⟨.polynomial 50,[23, 238, 286],⟨areaIndex (4,8,9),false,(172181/500000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(367433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[284, 293, 12, 318, 8, 14, 16],⟨areaIndex (3,7,8),true,(43723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[280, 15, 303, 307, 288, 14],⟨areaIndex (0,3,7),false,(404011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[281, 16, 304, 308, 278, 4, 32],⟨areaIndex (5,7,9),false,(118529/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(118529/500000)⟩, ⟨areaIndex (0,3,7),false,(404011/1000000)⟩, ⟨areaIndex (3,7,8),true,(43723/250000)⟩,
   ⟨areaIndex (0,2,5),true,(367433/1000000)⟩, ⟨areaIndex (4,8,9),false,(172181/500000)⟩, ⟨areaIndex (3,5,9),true,(97627/250000)⟩,
   ⟨areaIndex (2,4,9),true,(144281/500000)⟩, ⟨areaIndex (2,3,4),true,(6491/20000)⟩, ⟨areaIndex (0,4,5),true,(367433/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(259669/500000)⟩, ⟨areaIndex (4,7,9),true,(51281/500000)⟩, ⟨areaIndex (0,3,7),true,(6329/40000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[248, 19, 173, 309, 7, 302],⟨areaIndex (3,4,7),true,(69301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[281, 11, 304, 306, 4, 9, 22],⟨areaIndex (0,5,7),true,(420901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[246, 296, 4, 300, 11, 0],⟨areaIndex (0,5,8),true,(181553/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(181553/1000000)⟩, ⟨areaIndex (0,5,7),true,(420901/1000000)⟩, ⟨areaIndex (3,4,7),true,(69301/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,5),false,(149880133713/200000000000)⟩,
   ⟨areaIndex (0,3,5),true,(259669/500000)⟩, ⟨areaIndex (0,3,5),false,(175181/200000)⟩, ⟨areaIndex (0,3,7),true,(6329/40000)⟩,
   ⟨areaIndex (0,3,7),false,(404011/1000000)⟩, ⟨areaIndex (0,4,5),true,(367433/1000000)⟩, ⟨areaIndex (0,4,5),false,(123764850957/200000000000)⟩,
   ⟨areaIndex (0,4,7),true,(42437/125000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),false,(1749547401533/2000000000000)⟩,
   ⟨areaIndex (0,5,8),true,(181553/1000000)⟩, ⟨areaIndex (0,5,8),false,(131444785997/400000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(29227/62500)⟩, ⟨areaIndex (2,3,4),true,(6491/20000)⟩, ⟨areaIndex (2,3,4),false,(833872831/2000000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(144281/500000)⟩, ⟨areaIndex (2,5,9),true,(241929/500000)⟩, ⟨areaIndex (2,5,9),false,(9050596697/12500000000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),false,(10940688893/50000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(69301/500000)⟩, ⟨areaIndex (3,4,7),false,(230937/1000000)⟩, ⟨areaIndex (3,5,7),true,(45087/125000)⟩,
   ⟨areaIndex (3,5,7),false,(481633/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(97627/250000)⟩,
   ⟨areaIndex (4,5,7),true,(300837/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(344663/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(51281/500000)⟩, ⟨areaIndex (4,7,9),false,(209697/1000000)⟩, ⟨areaIndex (4,8,9),true,(158663/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(172181/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),false,(118529/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state23.contains) = true := by decide +kernel
  intro e he
  exact hb24 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhpmmStage2
