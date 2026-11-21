module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHHLpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((23981/200000),(937353/4000000)), ((105987/1000000),(266491/1000000)), ((1382651/2000000),(881577/1000000)), ((131659/200000),(907/1000)), ((105987/1000000),(266491/1000000)), ((162781/200000),(199473/200000)), ((198987/1000000),(505449/1000000)), ((320037/1000000),(2667/4000)), ((459049/1000000),(769289/1000000)), ((42581/200000),(111141/200000)), ((352143/500000),(87867/100000)), ((118417/200000),(416869/500000)), ((840151/1000000),(1)), ((23981/200000),(680741/2000000))]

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
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,3,6) true,
   Bracket.fact (6,7,9) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,4,6) false, Bracket.fact (0,6,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (5,8,9) false,
   Bracket.fact (6,8,9) false, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (4,7,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (1,6,8) false,
   Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,6,9),false,(1493544897157/4000000000000)⟩, ⟨areaIndex (2,5,9),false,(2172671795161/4000000000000)⟩,
   ⟨areaIndex (2,4,9),false,(2031625831657/4000000000000)⟩, ⟨areaIndex (2,3,9),false,(97182462231/400000000000)⟩, ⟨areaIndex (2,3,6),false,(2792270661/4000000000)⟩,
   ⟨areaIndex (2,3,4),false,(1679153039/2000000000)⟩, ⟨areaIndex (1,5,9),false,(1855464247857/2000000000000)⟩, ⟨areaIndex (1,4,9),false,(894013/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(197557496949/200000000000)⟩, ⟨areaIndex (1,3,4),false,(894013/1000000)⟩, ⟨areaIndex (1,2,5),false,(15470926407/20000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,6,9),false,(109369/200000)⟩, ⟨areaIndex (0,5,9),false,(43873/50000)⟩,
   ⟨areaIndex (0,4,9),false,(176019/200000)⟩, ⟨areaIndex (0,3,5),false,(43873/50000)⟩, ⟨areaIndex (0,3,4),false,(82303265907/100000000000)⟩,
   ⟨areaIndex (0,2,5),false,(38677427721/50000000000)⟩, ⟨areaIndex (0,2,4),false,(80782511317/100000000000)⟩, ⟨areaIndex (0,2,3),false,(3309365510319/4000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(635849/2000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,6,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(51410886321/100000000000)⟩, ⟨areaIndex (1,4,8),true,(87559/200000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105987/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(77243633549/100000000000)⟩, ⟨areaIndex (1,3,4),true,(733509/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(849669/2000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,9),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(816361496181/2000000000000)⟩,
   ⟨areaIndex (0,5,6),true,(461304995529/4000000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(1518040849933/4000000000000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(191995587681/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(20543874371/50000000000)⟩,
   ⟨areaIndex (0,2,4),true,(4433266402019/8000000000000)⟩, ⟨areaIndex (0,2,3),true,(98421547189/200000000000)⟩, ⟨areaIndex (0,1,9),true,(20147661131/200000000000)⟩,
   ⟨areaIndex (0,1,8),true,(13449235449/100000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105987/1000000)⟩, ⟨areaIndex (0,1,3),true,(17696734093/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,6,9) false false
      [((-1),[6, 13]), ((1),[2, 13]), ((1),[7, 12]), ((-1),[2, 7])] (1493544897157/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (2172671795161/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (2031625831657/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (97182462231/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,6) true false
      [((1),[7]), ((-1),[2, 7]), ((-1),[3, 6]), ((1),[2, 3])] (2792270661/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (1679153039/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (1855464247857/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894013/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197557496949/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894013/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (15470926407/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (109369/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (43873/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (176019/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (43873/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82303265907/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (38677427721/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (80782511317/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (3309365510319/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (635849/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (51410886321/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (87559/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105987/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (77243633549/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (733509/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (849669/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (816361496181/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false true
      [((-1),[5, 6]), ((1),[0, 6])] (461304995529/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (1518040849933/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (191995587681/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (20543874371/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (4433266402019/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (98421547189/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (20147661131/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (13449235449/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105987/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17696734093/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,4,6,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,6,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,6,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,4,5,6⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,4,6,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,2,3,5,6⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 2 4 5 6

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 4 5 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 4 2 5 6 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 9 1 4 5 6

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 2 4 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 4 0 5 6 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 0 1 3 6

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 0 6 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 4 1 6 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 4 3 6 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 7 0 3 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 7 1 3 4 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 3 4 0 2 5 6

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 6 0 1 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 4 9 0 1 3 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 6 0 2 3 4

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 6 0 2 4 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 6 7 0 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 9 0 2 4 6

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,5,6)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,4,6,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,6,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,6,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((-1),[(2,3,4),(2,4,9)]), ((-53103/62500),[(2,3,4)]), ((53103/62500),[(3,4,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 4) (b := 2) (c := 9) (d := 3) (sg := true) (ps := [7, 8]) (i := 1) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[(0,6,9),(2,6,9)]), ((1023/1000),[(0,6,9)]), ((1023/1000),[(0,2,6)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 6) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[(2,6,9),(0,6,9)]), ((1023/1000),[(2,6,9)]), ((1023/1000),[(0,2,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 6) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(4,6,7)]), ((-1),[(6,7,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(5,6,7)]), ((-1),[(6,7,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 5 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(4,6,7)]), ((-1),[(6,7,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,3,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (0,8,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,2,4) 6

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,4,8) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 9 2 4 5 6

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 6 9 2 4 7 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,3,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,2,4,6)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,4,6,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .fan (0,2,5) 6

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (0,5,7) 6

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (0,6,9) 7

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (1,2,8) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,6,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,0,5,6,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 0 6 1 2 4 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 1 4 5 6 7 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 4 8 0 2 3 5

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 7 8 0 1 3 4

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,5,6,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,5,7,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,7,8,9)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (1,2,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (0,5,9) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 7 8 2 3 4 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,2,4,6)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (0,4,9) 6

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 4 6 0 1 5 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (0,4,6,9)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (1,4,9) 6

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨6,0,1,4,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (0,2,7,8)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (1,4,6,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (2,3,4,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (0,2,8) 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (1,4,7) 6

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 3 8 0 1 4 7

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 3 8 1 2 4 7

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (3,4,7,8)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 4 9 0 1 7 8

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨6,0,4,5,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨6,0,5,7,9⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨6,1,4,5,9⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 0 4 5 6 7 9

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 0 9 2 4 5 7

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 5 7 0 4 6 9

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (1,5,6,7)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .fan (1,5,7) 6

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .fan (2,5,9) 7

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 3 8 0 1 5 7

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .affine (1,2,4,9)

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .affine (2,3,5,9)

def clause106 : Clause := [(relation106.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 69, 33],⟨areaIndex (0,4,8),false,(637033/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 44, 34],⟨areaIndex (2,4,8),false,(653577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 43, 37],⟨areaIndex (4,7,9),false,(321907/1000000)⟩⟩, .regular ⟨.polynomial 3,[78, 63, 76, 69, 18],⟨areaIndex (0,2,6),true,(92909/500000)⟩⟩,
   .regular ⟨.polynomial 4,[79, 40, 78, 45, 2],⟨areaIndex (0,2,7),true,(68659/500000)⟩⟩, .regular ⟨.polynomial 5,[63, 41, 62, 46, 3],⟨areaIndex (1,2,7),true,(100151/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 43, 48, 45, 11],⟨areaIndex (2,5,9),true,(72441/250000)⟩⟩, .regular ⟨.polynomial 7,[90, 40, 76, 62, 24],⟨areaIndex (1,3,8),true,(643/6250)⟩⟩,
   .regular ⟨.polynomial 8,[84, 41, 77, 53, 25],⟨areaIndex (2,3,8),true,(67013/500000)⟩⟩, .regular ⟨.polynomial 9,[84, 43, 76, 54, 26],⟨areaIndex (2,4,5),true,(141037/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[77, 34, 74, 35, 9],⟨areaIndex (4,5,9),true,(114893/1000000)⟩⟩, .regular ⟨.polynomial 11,[74, 4, 72, 50, 29],⟨areaIndex (5,6,9),true,(31659/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(31659/250000)⟩, ⟨areaIndex (4,5,9),true,(114893/1000000)⟩, ⟨areaIndex (2,4,5),true,(141037/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(67013/500000)⟩, ⟨areaIndex (1,3,8),true,(643/6250)⟩, ⟨areaIndex (2,5,9),true,(72441/250000)⟩,
   ⟨areaIndex (1,2,7),true,(100151/1000000)⟩, ⟨areaIndex (0,2,7),true,(68659/500000)⟩, ⟨areaIndex (0,2,6),true,(92909/500000)⟩,
   ⟨areaIndex (4,7,9),false,(321907/1000000)⟩, ⟨areaIndex (2,4,8),false,(653577/1000000)⟩, ⟨areaIndex (0,4,8),false,(637033/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[76, 0, 72, 1, 26],⟨areaIndex (4,6,9),true,(13669/100000)⟩⟩, .regular ⟨.polynomial 13,[77, 35, 72, 0, 26],⟨areaIndex (4,7,9),true,(17659/125000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 2, 51, 44, 16],⟨areaIndex (3,6,9),true,(36997/200000)⟩⟩, .regular ⟨.polynomial 15,[5, 85, 41, 91, 54, 87, 31],⟨areaIndex (2,4,6),true,(140661/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 84, 40, 87, 5, 85, 33],⟨areaIndex (5,8,9),true,(7683/62500)⟩⟩, .regular ⟨.polynomial 17,[56, 81, 54, 84, 10, 83, 36],⟨areaIndex (5,6,9),true,(72687/500000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 78, 44, 95, 69, 79, 33],⟨areaIndex (1,5,6),true,(117579/1000000)⟩⟩, .regular ⟨.polynomial 19,[60, 11, 55, 74, 59, 72, 31],⟨areaIndex (4,7,8),true,(37367/250000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 102, 80, 72, 81, 71, 28],⟨areaIndex (0,5,6),true,(122503/1000000)⟩⟩, .regular ⟨.polynomial 21,[104, 5, 91, 79, 101, 66, 40],⟨areaIndex (1,3,6),true,(79809/500000)⟩⟩,
   .regular ⟨.polynomial 22,[44, 97, 81, 6, 82, 63, 25],⟨areaIndex (0,6,7),true,(17831/100000)⟩⟩, .regular ⟨.polynomial 23,[45, 81, 70, 7, 71, 64, 26],⟨areaIndex (1,6,7),true,(15463/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(15463/100000)⟩, ⟨areaIndex (0,6,7),true,(17831/100000)⟩, ⟨areaIndex (1,3,6),true,(79809/500000)⟩,
   ⟨areaIndex (0,5,6),true,(122503/1000000)⟩, ⟨areaIndex (4,7,8),true,(37367/250000)⟩, ⟨areaIndex (1,5,6),true,(117579/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(72687/500000)⟩, ⟨areaIndex (5,8,9),true,(7683/62500)⟩, ⟨areaIndex (2,4,6),true,(140661/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(36997/200000)⟩, ⟨areaIndex (4,7,9),true,(17659/125000)⟩, ⟨areaIndex (4,6,9),true,(13669/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[46, 69, 52, 8, 9, 65, 27],⟨areaIndex (3,6,7),true,(186701/1000000)⟩⟩, .regular ⟨.polynomial 25,[97, 61, 58, 20, 94, 66, 24],⟨areaIndex (2,3,7),true,(6747/50000)⟩⟩,
   .regular ⟨.polynomial 26,[60, 20, 78, 0, 80, 67, 36],⟨areaIndex (2,5,7),true,(6673/62500)⟩⟩, .regular ⟨.polynomial 27,[66, 99, 6, 72, 23, 61, 45],⟨areaIndex (3,4,6),true,(215681/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[111, 54, 99, 79, 109, 0, 37],⟨areaIndex (0,4,6),true,(102307/1000000)⟩⟩, .regular ⟨.polynomial 29,[112, 15, 82, 93, 108, 61, 37],⟨areaIndex (0,3,7),true,(129181/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[106, 56, 75, 9, 102, 69, 49],⟨areaIndex (3,5,6),true,(241791/1000000)⟩⟩, .regular ⟨.polynomial 31,[71, 10, 96, 70, 105, 57, 50],⟨areaIndex (5,6,8),true,(133301/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[104, 55, 66, 9, 99, 7, 48],⟨areaIndex (4,6,7),true,(56121/500000)⟩⟩, .regular ⟨.polynomial 33,[108, 55, 17, 92, 4, 68, 30],⟨areaIndex (0,2,6),true,(57573/250000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 13, 73],⟨areaIndex (0,2,5),true,(89159/200000)⟩⟩, .regular ⟨.polynomial 35,[6, 12, 2],⟨areaIndex (0,4,7),true,(392859/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(392859/1000000)⟩, ⟨areaIndex (0,2,5),true,(89159/200000)⟩, ⟨areaIndex (0,2,6),true,(57573/250000)⟩,
   ⟨areaIndex (4,6,7),true,(56121/500000)⟩, ⟨areaIndex (5,6,8),true,(133301/1000000)⟩, ⟨areaIndex (3,5,6),true,(241791/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(129181/1000000)⟩, ⟨areaIndex (0,4,6),true,(102307/1000000)⟩, ⟨areaIndex (3,4,6),true,(215681/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(6673/62500)⟩, ⟨areaIndex (2,3,7),true,(6747/50000)⟩, ⟨areaIndex (3,6,7),true,(186701/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[13, 95, 58],⟨areaIndex (0,6,9),true,(36431/100000)⟩⟩, .regular ⟨.polynomial 37,[13, 84, 59],⟨areaIndex (1,6,9),true,(34063/100000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 12, 79],⟨areaIndex (3,4,7),false,(611637/1000000)⟩⟩, .regular ⟨.polynomial 39,[80, 75, 19],⟨areaIndex (2,4,8),true,(83867/250000)⟩⟩,
   .regular ⟨.polynomial 40,[81, 75, 26],⟨areaIndex (2,4,9),true,(40909/125000)⟩⟩, .support 41 ⟨areaIndex (2,3,4), areaIndex (2,4,9), areaIndex (3,4,9), (53103/62500)⟩ [86, 44] ⟨areaIndex (3,4,9),true,(279137/1000000)⟩,
   .support 42 ⟨areaIndex (0,6,9), areaIndex (2,6,9), areaIndex (0,2,6), (1023/1000)⟩ [5, 43] ⟨areaIndex (0,2,6),true,(231339/1000000)⟩, .support 43 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [80, 56] ⟨areaIndex (0,2,9),true,(6493/50000)⟩,
   .regular ⟨.polynomial 44,[78],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[65, 19, 15, 40, 112, 35, 79],⟨areaIndex (4,5,7),true,(201/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[64, 85, 25, 3, 10, 87, 0],⟨areaIndex (4,6,7),true,(131293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[65, 86, 26, 4, 111, 6, 36],⟨areaIndex (4,6,9),true,(218149/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(218149/1000000)⟩, ⟨areaIndex (4,6,7),true,(131293/1000000)⟩, ⟨areaIndex (4,5,7),true,(201/2000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,9),true,(6493/50000)⟩, ⟨areaIndex (0,2,6),true,(231339/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(279137/1000000)⟩, ⟨areaIndex (2,4,9),true,(40909/125000)⟩, ⟨areaIndex (2,4,8),true,(83867/250000)⟩,
   ⟨areaIndex (3,4,7),false,(611637/1000000)⟩, ⟨areaIndex (1,6,9),true,(34063/100000)⟩, ⟨areaIndex (0,6,9),true,(36431/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[65, 81, 113, 117, 123, 54],⟨areaIndex (2,4,8),false,(29361/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[66, 82, 114, 118, 5, 91, 8],⟨areaIndex (2,8,9),true,(123637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[66, 81, 112, 119, 15, 5],⟨areaIndex (2,5,8),false,(66749/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[66, 3, 14, 22, 135, 109, 107],⟨areaIndex (1,2,6),true,(5759/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[67, 4, 15, 23, 69, 52],⟨areaIndex (3,4,6),false,(29209/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[68, 39, 112, 17, 137, 111, 109],⟨areaIndex (1,2,7),true,(25613/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[67, 76, 113, 31, 118, 6],⟨areaIndex (4,7,9),true,(1241/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[67, 29, 108, 1, 133, 129, 124],⟨areaIndex (0,7,8),true,(28733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[67, 95, 37, 4, 111, 101, 90],⟨areaIndex (3,4,6),true,(261357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[68, 96, 38, 5, 107, 17, 82],⟨areaIndex (4,6,8),true,(42827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[69, 97, 39, 6, 104, 8, 41],⟨areaIndex (6,8,9),true,(141799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,4, true⟩,[69, 2, 110, 37, 141, 131],⟨areaIndex (0,4,6),true,(103177/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(103177/1000000)⟩, ⟨areaIndex (6,8,9),true,(141799/1000000)⟩, ⟨areaIndex (4,6,8),true,(42827/250000)⟩,
   ⟨areaIndex (3,4,6),true,(261357/1000000)⟩, ⟨areaIndex (0,7,8),true,(28733/200000)⟩, ⟨areaIndex (4,7,9),true,(1241/8000)⟩,
   ⟨areaIndex (1,2,7),true,(25613/200000)⟩, ⟨areaIndex (3,4,6),false,(29209/62500)⟩, ⟨areaIndex (1,2,6),true,(5759/25000)⟩,
   ⟨areaIndex (2,5,8),false,(66749/100000)⟩, ⟨areaIndex (2,8,9),true,(123637/1000000)⟩, ⟨areaIndex (2,4,8),false,(29361/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[70, 3, 111, 38, 141, 131, 127],⟨areaIndex (0,5,6),true,(155519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[71, 94, 111, 53, 145, 81, 80],⟨areaIndex (0,2,8),false,(729357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[70, 14, 24, 113, 70],⟨areaIndex (1,6,9),false,(36429/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,3,4, false⟩,[0, 85, 110, 39, 118, 6, 21],⟨areaIndex (3,4,7),true,(341409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,4,8, true⟩,[1, 86, 111, 40, 114, 6, 88],⟨areaIndex (4,7,8),true,(160509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[2, 87, 112, 41, 114, 33, 48],⟨areaIndex (5,7,8),true,(93499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[72, 2, 107, 40, 150, 149, 148],⟨areaIndex (0,1,7),true,(26097/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[73, 3, 108, 41, 106, 36, 93],⟨areaIndex (5,6,7),true,(109481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[19, 3, 104, 109, 143, 142],⟨areaIndex (0,2,7),true,(30567/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[18, 3, 105, 42, 111, 99, 96],⟨areaIndex (3,7,9),true,(62169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,6), 7,3,4, false⟩,[71, 92, 105, 108, 115, 13, 28],⟨areaIndex (3,4,7),true,(46693/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[72, 93, 106, 109, 61, 97, 60],⟨areaIndex (4,5,7),true,(110417/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(110417/1000000)⟩, ⟨areaIndex (3,4,7),true,(46693/125000)⟩, ⟨areaIndex (3,7,9),true,(62169/500000)⟩,
   ⟨areaIndex (0,2,7),true,(30567/200000)⟩, ⟨areaIndex (5,6,7),true,(109481/1000000)⟩, ⟨areaIndex (0,1,7),true,(26097/250000)⟩,
   ⟨areaIndex (5,7,8),true,(93499/500000)⟩, ⟨areaIndex (4,7,8),true,(160509/1000000)⟩, ⟨areaIndex (3,4,7),true,(341409/1000000)⟩,
   ⟨areaIndex (1,6,9),false,(36429/62500)⟩, ⟨areaIndex (0,2,8),false,(729357/1000000)⟩, ⟨areaIndex (0,5,6),true,(155519/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,6), 7,4,8, true⟩,[73, 94, 107, 110, 32, 14, 96],⟨areaIndex (4,7,8),true,(5403/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[34, 0, 102, 106, 115, 32, 108],⟨areaIndex (2,8,9),true,(128621/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 96],⟨areaIndex (0,4,9),true,(731143/1000000)⟩⟩, .regular ⟨.polynomial 46,[7, 97],⟨areaIndex (0,5,9),true,(709331/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[29, 98],⟨areaIndex (1,4,9),true,(731143/1000000)⟩⟩, .regular ⟨.polynomial 48,[47, 136, 7],⟨areaIndex (0,3,9),true,(346519/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[22, 137, 99],⟨areaIndex (0,8,9),true,(65933/200000)⟩⟩, .regular ⟨.polynomial 50,[27, 130, 63],⟨areaIndex (1,2,4),true,(464021/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[121, 116, 7],⟨areaIndex (2,4,8),true,(22431/62500)⟩⟩, .regular ⟨.polynomial 52,[165, 6, 163, 37, 100],⟨areaIndex (0,1,9),true,(101209/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[157, 45, 38, 22, 97],⟨areaIndex (0,2,6),true,(122307/500000)⟩⟩, .regular ⟨.polynomial 53,[166, 12, 155, 136, 93],⟨areaIndex (0,3,7),true,(29227/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(29227/200000)⟩, ⟨areaIndex (0,2,6),true,(122307/500000)⟩, ⟨areaIndex (0,1,9),true,(101209/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(22431/62500)⟩, ⟨areaIndex (1,2,4),true,(464021/1000000)⟩, ⟨areaIndex (0,8,9),true,(65933/200000)⟩,
   ⟨areaIndex (0,3,9),true,(346519/1000000)⟩, ⟨areaIndex (1,4,9),true,(731143/1000000)⟩, ⟨areaIndex (0,5,9),true,(709331/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(731143/1000000)⟩, ⟨areaIndex (2,8,9),true,(128621/1000000)⟩, ⟨areaIndex (4,7,8),true,(5403/31250)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[151, 108, 9, 109, 83],⟨areaIndex (4,5,9),true,(30079/250000)⟩⟩, .regular ⟨.polynomial 54,[130, 111, 69, 119, 32],⟨areaIndex (2,4,5),true,(83047/500000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 31, 145, 9, 101],⟨areaIndex (1,7,9),true,(95099/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 109, 146, 39, 100],⟨areaIndex (4,7,9),true,(80721/500000)⟩⟩,
   .regular ⟨.polynomial 16,[113, 10, 112, 159, 3, 157, 105],⟨areaIndex (5,8,9),true,(13117/100000)⟩⟩, .regular ⟨.polynomial 56,[3, 52, 115, 45, 128, 14, 103],⟨areaIndex (2,4,6),true,(32043/200000)⟩⟩,
   .regular ⟨.polynomial 22,[112, 165, 149, 0, 53, 131, 93],⟨areaIndex (0,6,7),true,(197511/1000000)⟩⟩, .regular ⟨.polynomial 23,[113, 11, 4, 1, 53, 132, 94],⟨areaIndex (1,6,7),true,(177333/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[164, 128, 125, 23, 161, 133, 91],⟨areaIndex (2,3,7),true,(27441/200000)⟩⟩, .regular ⟨.polynomial 28,[176, 119, 164, 144, 174, 36, 102],⟨areaIndex (0,4,6),true,(6663/62500)⟩⟩,
   .regular ⟨.polynomial 30,[170, 120, 139, 33, 166, 133, 113],⟨areaIndex (3,5,6),true,(54031/200000)⟩⟩, .regular ⟨.polynomial 57,[136, 36, 131, 47, 14, 117, 96],⟨areaIndex (4,7,8),true,(179043/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(179043/1000000)⟩, ⟨areaIndex (3,5,6),true,(54031/200000)⟩, ⟨areaIndex (0,4,6),true,(6663/62500)⟩,
   ⟨areaIndex (2,3,7),true,(27441/200000)⟩, ⟨areaIndex (1,6,7),true,(177333/1000000)⟩, ⟨areaIndex (0,6,7),true,(197511/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(32043/200000)⟩, ⟨areaIndex (5,8,9),true,(13117/100000)⟩, ⟨areaIndex (4,7,9),true,(80721/500000)⟩,
   ⟨areaIndex (1,7,9),true,(95099/1000000)⟩, ⟨areaIndex (2,4,5),true,(83047/500000)⟩, ⟨areaIndex (4,5,9),true,(30079/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[12, 155, 26],⟨areaIndex (0,3,9),true,(363473/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 6, 50],⟨areaIndex (0,4,7),true,(108853/250000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 157, 120],⟨areaIndex (0,6,9),true,(383511/1000000)⟩⟩, .regular ⟨.polynomial 59,[47, 150, 9],⟨areaIndex (1,2,4),true,(19343/40000)⟩⟩,
   .regular ⟨.polynomial 60,[151, 8, 53],⟨areaIndex (1,4,7),true,(200813/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 14, 123],⟨areaIndex (1,6,9),true,(45679/125000)⟩⟩,
   .regular ⟨.polynomial 39,[143, 138, 6],⟨areaIndex (2,4,8),true,(365043/1000000)⟩⟩, .regular ⟨.polynomial 40,[144, 138, 15],⟨areaIndex (2,4,9),true,(173721/500000)⟩⟩,
   .regular ⟨.polynomial 61,[18],⟨areaIndex (2,3,4),false,(416953/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[123, 144, 44, 22, 177, 150, 139],⟨areaIndex (3,4,6),true,(71521/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[124, 145, 45, 23, 8, 147, 34],⟨areaIndex (4,6,7),true,(69837/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[125, 146, 46, 24, 172, 4, 132],⟨areaIndex (4,6,8),true,(91069/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(91069/500000)⟩, ⟨areaIndex (4,6,7),true,(69837/500000)⟩, ⟨areaIndex (3,4,6),true,(71521/250000)⟩,
   ⟨areaIndex (2,3,4),false,(416953/500000)⟩, ⟨areaIndex (2,4,9),true,(173721/500000)⟩, ⟨areaIndex (2,4,8),true,(365043/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(45679/125000)⟩, ⟨areaIndex (1,4,7),true,(200813/500000)⟩, ⟨areaIndex (1,2,4),true,(19343/40000)⟩,
   ⟨areaIndex (0,6,9),true,(383511/1000000)⟩, ⟨areaIndex (0,4,7),true,(108853/250000)⟩, ⟨areaIndex (0,3,9),true,(363473/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[126, 147, 47, 25, 33, 4, 23],⟨areaIndex (4,6,9),true,(47883/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[127, 148, 48, 26, 30, 35, 20],⟨areaIndex (6,8,9),true,(153597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[48, 146, 54, 41, 13, 152, 137],⟨areaIndex (3,7,9),true,(127487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[128, 144, 176, 180, 44, 164, 10],⟨areaIndex (1,7,8),true,(3229/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[128, 143, 174, 181, 187, 7, 26],⟨areaIndex (2,4,8),false,(580801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,0,2, false⟩,[128, 4, 14, 19, 188, 69],⟨areaIndex (0,2,6),true,(25721/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,9, true⟩,[129, 5, 15, 20, 129],⟨areaIndex (0,6,9),false,(66759/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[130, 6, 16, 21, 199, 15, 171],⟨areaIndex (1,2,6),true,(263197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,1,4, false⟩,[131, 7, 17, 22, 198, 124],⟨areaIndex (1,4,6),false,(58101/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[132, 8, 18, 23, 134, 117],⟨areaIndex (3,4,6),false,(224379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[133, 30, 177, 20, 202, 18, 174],⟨areaIndex (1,2,7),true,(2098/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[134, 31, 178, 21, 37, 42],⟨areaIndex (1,7,9),true,(3833/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(3833/40000)⟩, ⟨areaIndex (1,2,7),true,(2098/15625)⟩, ⟨areaIndex (3,4,6),false,(224379/500000)⟩,
   ⟨areaIndex (1,4,6),false,(58101/250000)⟩, ⟨areaIndex (1,2,6),true,(263197/1000000)⟩, ⟨areaIndex (0,6,9),false,(66759/125000)⟩,
   ⟨areaIndex (0,2,6),true,(25721/100000)⟩, ⟨areaIndex (2,4,8),false,(580801/1000000)⟩, ⟨areaIndex (1,7,8),true,(3229/25000)⟩,
   ⟨areaIndex (3,7,9),true,(127487/1000000)⟩, ⟨areaIndex (6,8,9),true,(153597/1000000)⟩, ⟨areaIndex (4,6,9),true,(47883/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[5, 142, 179, 29, 202, 3, 128],⟨areaIndex (1,4,7),false,(604671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[6, 143, 180, 30, 46, 12],⟨areaIndex (4,7,9),true,(84503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[130, 13, 20, 173, 203, 189, 46],⟨areaIndex (0,5,6),true,(78557/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[131, 14, 21, 174, 41, 138],⟨areaIndex (0,6,9),false,(65719/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[19, 53, 165, 31, 208, 207, 206],⟨areaIndex (0,1,7),true,(104501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[20, 54, 166, 32, 20],⟨areaIndex (3,4,7),false,(603701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[21, 55, 167, 33, 165, 31, 152],⟨areaIndex (5,6,7),true,(28189/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[14, 31, 163, 168, 202, 201],⟨areaIndex (0,2,7),true,(6181/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,6), 7,3,4, false⟩,[129, 150, 163, 166, 173, 22, 86],⟨areaIndex (3,4,7),true,(384197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[130, 151, 164, 167, 43, 155, 44],⟨areaIndex (4,5,7),true,(118009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,6), 7,4,8, true⟩,[131, 152, 165, 168, 27, 22, 154],⟨areaIndex (4,7,8),true,(2287/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[5, 0, 160, 164, 173, 27, 166],⟨areaIndex (2,8,9),true,(33049/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(33049/250000)⟩, ⟨areaIndex (4,7,8),true,(2287/12500)⟩, ⟨areaIndex (4,5,7),true,(118009/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(384197/1000000)⟩, ⟨areaIndex (0,2,7),true,(6181/40000)⟩, ⟨areaIndex (5,6,7),true,(28189/250000)⟩,
   ⟨areaIndex (3,4,7),false,(603701/1000000)⟩, ⟨areaIndex (0,1,7),true,(104501/1000000)⟩, ⟨areaIndex (0,6,9),false,(65719/125000)⟩,
   ⟨areaIndex (0,5,6),true,(78557/500000)⟩, ⟨areaIndex (4,7,9),true,(84503/500000)⟩, ⟨areaIndex (1,4,7),false,(604671/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[25, 154],⟨areaIndex (0,4,9),true,(184881/250000)⟩⟩, .regular ⟨.polynomial 47,[26, 155],⟨areaIndex (1,4,9),true,(184881/250000)⟩⟩,
   .regular ⟨.polynomial 62,[20, 11, 173],⟨areaIndex (0,2,5),true,(126831/250000)⟩⟩, .regular ⟨.polynomial 48,[51, 194, 24],⟨areaIndex (0,3,9),true,(183311/500000)⟩⟩,
   .regular ⟨.polynomial 63,[13, 45, 9],⟨areaIndex (0,5,7),true,(467381/1000000)⟩⟩, .regular ⟨.polynomial 64,[13, 196, 159],⟨areaIndex (0,6,7),false,(42469/125000)⟩⟩,
   .regular ⟨.polynomial 50,[22, 189, 48],⟨areaIndex (1,2,4),true,(129103/250000)⟩⟩, .regular ⟨.polynomial 65,[20, 27, 175],⟨areaIndex (1,2,8),true,(22277/62500)⟩⟩,
   .regular ⟨.polynomial 66,[48, 20, 162],⟨areaIndex (1,6,9),true,(183079/500000)⟩⟩, .regular ⟨.polynomial 51,[182, 177, 10],⟨areaIndex (2,4,8),true,(1153/3125)⟩⟩,
   .regular ⟨.polynomial 2,[183, 177, 20],⟨areaIndex (2,4,9),true,(177503/500000)⟩⟩, .regular ⟨.polynomial 52,[227, 10, 225, 99, 162],⟨areaIndex (0,1,9),true,(51087/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(51087/500000)⟩, ⟨areaIndex (2,4,9),true,(177503/500000)⟩, ⟨areaIndex (2,4,8),true,(1153/3125)⟩,
   ⟨areaIndex (1,6,9),true,(183079/500000)⟩, ⟨areaIndex (1,2,8),true,(22277/62500)⟩, ⟨areaIndex (1,2,4),true,(129103/250000)⟩,
   ⟨areaIndex (0,6,7),false,(42469/125000)⟩, ⟨areaIndex (0,5,7),true,(467381/1000000)⟩, ⟨areaIndex (0,3,9),true,(183311/500000)⟩,
   ⟨areaIndex (0,2,5),true,(126831/250000)⟩, ⟨areaIndex (1,4,9),true,(184881/250000)⟩, ⟨areaIndex (0,4,9),true,(184881/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 5,[5, 180, 4, 185, 31],⟨areaIndex (1,2,7),true,(139763/1000000)⟩⟩, .regular ⟨.polynomial 53,[228, 16, 217, 198, 155],⟨areaIndex (0,3,7),true,(37061/250000)⟩⟩,
   .regular ⟨.polynomial 10,[213, 170, 13, 171, 145],⟨areaIndex (4,5,9),true,(121539/1000000)⟩⟩, .regular ⟨.polynomial 54,[192, 173, 57, 181, 29],⟨areaIndex (2,4,5),true,(88513/500000)⟩⟩,
   .regular ⟨.polynomial 67,[11, 170, 207, 21, 10],⟨areaIndex (5,7,9),true,(397/2500)⟩⟩, .regular ⟨.polynomial 55,[5, 27, 208, 15, 164],⟨areaIndex (1,7,9),true,(48883/500000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 172, 209, 41, 26],⟨areaIndex (4,7,9),true,(43291/250000)⟩⟩, .regular ⟨.polynomial 16,[176, 15, 175, 222, 4, 220, 168],⟨areaIndex (5,8,9),true,(6679/50000)⟩⟩,
   .regular ⟨.polynomial 68,[13, 53, 9, 232, 208, 58, 160],⟨areaIndex (0,2,6),true,(67387/250000)⟩⟩, .regular ⟨.polynomial 56,[5, 54, 179, 109, 192, 20, 167],⟨areaIndex (2,4,6),true,(42379/250000)⟩⟩,
   .regular ⟨.polynomial 69,[27, 20, 176, 206, 5, 205, 33],⟨areaIndex (5,6,9),true,(178627/1000000)⟩⟩, .regular ⟨.polynomial 22,[177, 230, 214, 1, 56, 196, 158],⟨areaIndex (0,6,7),true,(20273/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(20273/100000)⟩, ⟨areaIndex (5,6,9),true,(178627/1000000)⟩, ⟨areaIndex (2,4,6),true,(42379/250000)⟩,
   ⟨areaIndex (0,2,6),true,(67387/250000)⟩, ⟨areaIndex (5,8,9),true,(6679/50000)⟩, ⟨areaIndex (4,7,9),true,(43291/250000)⟩,
   ⟨areaIndex (1,7,9),true,(48883/500000)⟩, ⟨areaIndex (5,7,9),true,(397/2500)⟩, ⟨areaIndex (2,4,5),true,(88513/500000)⟩,
   ⟨areaIndex (4,5,9),true,(121539/1000000)⟩, ⟨areaIndex (0,3,7),true,(37061/250000)⟩, ⟨areaIndex (1,2,7),true,(139763/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 23,[178, 17, 6, 2, 15, 197, 159],⟨areaIndex (1,6,7),true,(24279/125000)⟩⟩, .regular ⟨.polynomial 25,[229, 193, 190, 29, 226, 198, 156],⟨areaIndex (2,3,7),true,(34363/250000)⟩⟩,
   .regular ⟨.polynomial 28,[241, 184, 229, 209, 239, 52, 167],⟨areaIndex (0,4,6),true,(13617/125000)⟩⟩, .regular ⟨.polynomial 70,[235, 184, 230, 17, 24, 192, 114],⟨areaIndex (0,4,8),true,(38479/100000)⟩⟩,
   .regular ⟨.polynomial 30,[236, 186, 205, 37, 232, 199, 179],⟨areaIndex (3,5,6),true,(10861/40000)⟩⟩, .regular ⟨.polynomial 57,[202, 51, 197, 52, 19, 183, 162],⟨areaIndex (4,7,8),true,(37957/200000)⟩⟩,
   .regular ⟨.polynomial 71,[245, 0, 234, 50, 244, 191, 172],⟨areaIndex (0,7,8),true,(18607/125000)⟩⟩, .regular ⟨.polynomial 34,[10, 40, 202],⟨areaIndex (0,2,5),true,(259831/500000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 223, 53],⟨areaIndex (0,3,9),true,(368731/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 9, 58],⟨areaIndex (0,4,7),true,(22567/50000)⟩⟩,
   .regular ⟨.polynomial 72,[43, 10, 39],⟨areaIndex (0,5,7),true,(2363/5000)⟩⟩, .regular ⟨.polynomial 73,[181, 226, 18],⟨areaIndex (0,5,7),false,(31283/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(31283/50000)⟩, ⟨areaIndex (0,5,7),true,(2363/5000)⟩, ⟨areaIndex (0,4,7),true,(22567/50000)⟩,
   ⟨areaIndex (0,3,9),true,(368731/1000000)⟩, ⟨areaIndex (0,2,5),true,(259831/500000)⟩, ⟨areaIndex (0,7,8),true,(18607/125000)⟩,
   ⟨areaIndex (4,7,8),true,(37957/200000)⟩, ⟨areaIndex (3,5,6),true,(10861/40000)⟩, ⟨areaIndex (0,4,8),true,(38479/100000)⟩,
   ⟨areaIndex (0,4,6),true,(13617/125000)⟩, ⟨areaIndex (2,3,7),true,(34363/250000)⟩, ⟨areaIndex (1,6,7),true,(24279/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 73,[1, 227, 19],⟨areaIndex (0,5,9),true,(1811/2500)⟩⟩, .regular ⟨.polynomial 36,[13, 228, 191],⟨areaIndex (0,6,9),true,(38873/100000)⟩⟩,
   .regular ⟨.polynomial 74,[7, 229, 191],⟨areaIndex (0,8,9),true,(41857/125000)⟩⟩, .regular ⟨.polynomial 59,[55, 222, 17],⟨areaIndex (1,2,4),true,(525713/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[27, 60, 208],⟨areaIndex (1,2,8),true,(361923/1000000)⟩⟩, .regular ⟨.polynomial 60,[224, 16, 66],⟨areaIndex (1,4,7),true,(213453/500000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 24, 196],⟨areaIndex (1,6,9),true,(192499/500000)⟩⟩, .regular ⟨.polynomial 39,[216, 211, 13],⟨areaIndex (2,4,8),true,(75157/200000)⟩⟩,
   .regular ⟨.polynomial 40,[217, 211, 25],⟨areaIndex (2,4,9),true,(89791/250000)⟩⟩, .support 43 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [214, 53] ⟨areaIndex (0,2,9),true,(135613/1000000)⟩,
   .regular ⟨.polynomial 61,[30],⟨areaIndex (2,3,4),false,(411487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[197, 218, 56, 26, 251, 224, 213],⟨areaIndex (3,4,6),true,(287323/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(287323/1000000)⟩, ⟨areaIndex (2,3,4),false,(411487/500000)⟩, ⟨areaIndex (0,2,9),true,(135613/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(89791/250000)⟩, ⟨areaIndex (2,4,8),true,(75157/200000)⟩, ⟨areaIndex (1,6,9),true,(192499/500000)⟩,
   ⟨areaIndex (1,4,7),true,(213453/500000)⟩, ⟨areaIndex (1,2,8),true,(361923/1000000)⟩, ⟨areaIndex (1,2,4),true,(525713/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(41857/125000)⟩, ⟨areaIndex (0,6,9),true,(38873/100000)⟩, ⟨areaIndex (0,5,9),true,(1811/2500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[198, 219, 57, 27, 14, 221, 50],⟨areaIndex (4,6,7),true,(36199/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[199, 220, 58, 28, 48, 4, 34],⟨areaIndex (4,6,9),true,(244099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[200, 221, 59, 29, 11, 50, 30],⟨areaIndex (6,8,9),true,(157043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[121, 219, 20, 55, 18, 225, 210],⟨areaIndex (3,7,9),true,(64079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[201, 217, 24, 253, 59, 237, 10],⟨areaIndex (1,7,8),true,(132029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[201, 216, 247, 254, 260, 6, 37],⟨areaIndex (2,4,8),false,(142757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[201, 4, 16, 27, 270, 14, 242],⟨areaIndex (1,2,6),true,(2273/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[202, 5, 17, 28, 204, 187],⟨areaIndex (3,4,6),false,(27721/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[203, 37, 247, 22, 44, 54],⟨areaIndex (1,7,9),true,(98249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[21, 62, 33, 66, 56, 42, 38],⟨areaIndex (4,6,9),true,(1967/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[66, 212, 249, 34, 57, 0],⟨areaIndex (4,7,9),true,(87153/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[67, 213, 250, 35, 22, 36],⟨areaIndex (5,7,9),true,(31947/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(31947/200000)⟩, ⟨areaIndex (4,7,9),true,(87153/500000)⟩, ⟨areaIndex (4,6,9),true,(1967/8000)⟩,
   ⟨areaIndex (1,7,9),true,(98249/1000000)⟩, ⟨areaIndex (3,4,6),false,(27721/62500)⟩, ⟨areaIndex (1,2,6),true,(2273/8000)⟩,
   ⟨areaIndex (2,4,8),false,(142757/250000)⟩, ⟨areaIndex (1,7,8),true,(132029/1000000)⟩, ⟨areaIndex (3,7,9),true,(64079/500000)⟩,
   ⟨areaIndex (6,8,9),true,(157043/1000000)⟩, ⟨areaIndex (4,6,9),true,(244099/1000000)⟩, ⟨areaIndex (4,6,7),true,(36199/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[200, 2, 17, 243, 273, 259, 23],⟨areaIndex (0,5,6),true,(158681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[201, 3, 18, 244, 49, 208],⟨areaIndex (0,6,9),false,(129599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[15, 65, 235, 36, 278, 277, 276],⟨areaIndex (0,1,7),true,(104657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[16, 66, 236, 37, 16],⟨areaIndex (3,4,7),false,(296261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[17, 67, 237, 38, 235, 35, 222],⟨areaIndex (5,6,7),true,(56587/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[18, 230, 21, 188, 33, 268, 264],⟨areaIndex (0,5,8),true,(207821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[12, 36, 234, 239, 273, 272],⟨areaIndex (0,2,7),true,(157169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[13, 37, 235, 240, 27, 26],⟨areaIndex (1,2,7),true,(36141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,6), 7,3,4, false⟩,[201, 222, 235, 238, 245, 20, 158],⟨areaIndex (3,4,7),true,(192253/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[202, 223, 236, 239, 53, 227, 54],⟨areaIndex (4,5,7),true,(30259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[6, 40, 231, 235, 244, 25, 237],⟨areaIndex (2,8,9),true,(16847/125000)⟩⟩, .regular ⟨.polynomial 45,[22, 225],⟨areaIndex (0,4,9),true,(372323/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(372323/500000)⟩, ⟨areaIndex (2,8,9),true,(16847/125000)⟩, ⟨areaIndex (4,5,7),true,(30259/250000)⟩,
   ⟨areaIndex (3,4,7),true,(192253/500000)⟩, ⟨areaIndex (1,2,7),true,(36141/250000)⟩, ⟨areaIndex (0,2,7),true,(157169/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(207821/500000)⟩, ⟨areaIndex (5,6,7),true,(56587/500000)⟩, ⟨areaIndex (3,4,7),false,(296261/500000)⟩,
   ⟨areaIndex (0,1,7),true,(104657/1000000)⟩, ⟨areaIndex (0,6,9),false,(129599/250000)⟩, ⟨areaIndex (0,5,6),true,(158681/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[23, 226],⟨areaIndex (1,4,9),true,(372323/500000)⟩⟩, .regular ⟨.polynomial 62,[52, 12, 244],⟨areaIndex (0,2,5),true,(521229/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[60, 265, 22],⟨areaIndex (0,3,9),true,(184701/500000)⟩⟩, .regular ⟨.polynomial 63,[14, 51, 10],⟨areaIndex (0,5,7),true,(94917/200000)⟩⟩,
   .regular ⟨.polynomial 76,[0, 267, 16],⟨areaIndex (0,5,9),true,(18183/25000)⟩⟩, .regular ⟨.polynomial 64,[15, 268, 231],⟨areaIndex (0,6,7),false,(83099/250000)⟩⟩,
   .regular ⟨.polynomial 50,[23, 261, 56],⟨areaIndex (1,2,4),true,(546641/1000000)⟩⟩, .regular ⟨.polynomial 65,[11, 26, 247],⟨areaIndex (1,2,8),true,(369593/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[55, 23, 234],⟨areaIndex (1,6,9),true,(385481/1000000)⟩⟩, .regular ⟨.polynomial 2,[254, 248, 22],⟨areaIndex (2,4,9),true,(180153/500000)⟩⟩,
   .regular ⟨.polynomial 77,[298, 5, 295, 36, 232],⟨areaIndex (0,1,9),true,(51873/500000)⟩⟩, .regular ⟨.polynomial 5,[4, 251, 3, 256, 29],⟨areaIndex (1,2,7),true,(149221/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(149221/1000000)⟩, ⟨areaIndex (0,1,9),true,(51873/500000)⟩, ⟨areaIndex (2,4,9),true,(180153/500000)⟩,
   ⟨areaIndex (1,6,9),true,(385481/1000000)⟩, ⟨areaIndex (1,2,8),true,(369593/1000000)⟩, ⟨areaIndex (1,2,4),true,(546641/1000000)⟩,
   ⟨areaIndex (0,6,7),false,(83099/250000)⟩, ⟨areaIndex (0,5,9),true,(18183/25000)⟩, ⟨areaIndex (0,5,7),true,(94917/200000)⟩,
   ⟨areaIndex (0,3,9),true,(184701/500000)⟩, ⟨areaIndex (0,2,5),true,(521229/1000000)⟩, ⟨areaIndex (1,4,9),true,(372323/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[299, 15, 288, 269, 226],⟨areaIndex (0,3,7),true,(29661/200000)⟩⟩, .regular ⟨.polynomial 10,[284, 241, 13, 242, 216],⟨areaIndex (4,5,9),true,(122287/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[263, 244, 64, 252, 30],⟨areaIndex (2,4,5),true,(9053/50000)⟩⟩, .regular ⟨.polynomial 67,[11, 241, 278, 22, 9],⟨areaIndex (5,7,9),true,(164447/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 29, 279, 15, 235],⟨areaIndex (1,7,9),true,(49617/500000)⟩⟩, .regular ⟨.polynomial 13,[17, 243, 280, 31, 27],⟨areaIndex (4,7,9),true,(177699/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[247, 15, 246, 293, 4, 291, 239],⟨areaIndex (5,8,9),true,(66989/500000)⟩⟩, .regular ⟨.polynomial 68,[12, 53, 9, 303, 279, 64, 231],⟨areaIndex (0,2,6),true,(573/2000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 54, 250, 46, 263, 20, 238],⟨areaIndex (2,4,6),true,(173509/1000000)⟩⟩, .regular ⟨.polynomial 22,[247, 300, 284, 0, 55, 266, 228],⟨areaIndex (0,6,7),true,(204417/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[248, 15, 5, 1, 13, 267, 229],⟨areaIndex (1,6,7),true,(8183/40000)⟩⟩, .regular ⟨.polynomial 25,[299, 263, 260, 28, 296, 268, 226],⟨areaIndex (2,3,7),true,(68919/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(68919/500000)⟩, ⟨areaIndex (1,6,7),true,(8183/40000)⟩, ⟨areaIndex (0,6,7),true,(204417/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(173509/1000000)⟩, ⟨areaIndex (0,2,6),true,(573/2000)⟩, ⟨areaIndex (5,8,9),true,(66989/500000)⟩,
   ⟨areaIndex (4,7,9),true,(177699/1000000)⟩, ⟨areaIndex (1,7,9),true,(49617/500000)⟩, ⟨areaIndex (5,7,9),true,(164447/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(9053/50000)⟩, ⟨areaIndex (4,5,9),true,(122287/1000000)⟩, ⟨areaIndex (0,3,7),true,(29661/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[311, 254, 299, 279, 309, 48, 237],⟨areaIndex (0,4,6),true,(27263/250000)⟩⟩, .regular ⟨.polynomial 70,[305, 254, 300, 53, 23, 262, 184],⟨areaIndex (0,4,8),true,(195719/500000)⟩⟩,
   .regular ⟨.polynomial 30,[306, 256, 275, 37, 302, 269, 249],⟨areaIndex (3,5,6),true,(272871/1000000)⟩⟩, .regular ⟨.polynomial 57,[272, 48, 267, 41, 55, 253, 232],⟨areaIndex (4,7,8),true,(193953/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[315, 0, 304, 47, 314, 261, 242],⟨areaIndex (0,7,8),true,(37977/250000)⟩⟩, .regular ⟨.polynomial 78,[191, 269, 19, 262, 275, 1, 54],⟨areaIndex (7,8,9),true,(94177/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[10, 5, 9],⟨areaIndex (0,2,4),true,(569061/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 42, 274],⟨areaIndex (0,2,5),true,(538181/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 295, 52],⟨areaIndex (0,3,9),true,(369463/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 11, 56],⟨areaIndex (0,4,7),true,(91653/200000)⟩⟩,
   .regular ⟨.polynomial 72,[45, 12, 41],⟨areaIndex (0,5,7),true,(29767/62500)⟩⟩, .regular ⟨.polynomial 73,[253, 298, 19],⟨areaIndex (0,5,7),false,(620013/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(620013/1000000)⟩, ⟨areaIndex (0,5,7),true,(29767/62500)⟩, ⟨areaIndex (0,4,7),true,(91653/200000)⟩,
   ⟨areaIndex (0,3,9),true,(369463/1000000)⟩, ⟨areaIndex (0,2,5),true,(538181/1000000)⟩, ⟨areaIndex (0,2,4),true,(569061/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(94177/1000000)⟩, ⟨areaIndex (0,7,8),true,(37977/250000)⟩, ⟨areaIndex (4,7,8),true,(193953/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(272871/1000000)⟩, ⟨areaIndex (0,4,8),true,(195719/500000)⟩, ⟨areaIndex (0,4,6),true,(27263/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 73,[1, 299, 20],⟨areaIndex (0,5,9),true,(733719/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 300, 263],⟨areaIndex (0,6,9),true,(390417/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[9, 301, 8],⟨areaIndex (0,8,9),true,(67817/200000)⟩⟩, .regular ⟨.polynomial 59,[56, 294, 18],⟨areaIndex (1,2,4),true,(275317/500000)⟩⟩,
   .regular ⟨.polynomial 75,[28, 59, 280],⟨areaIndex (1,2,8),true,(1497/4000)⟩⟩, .regular ⟨.polynomial 60,[296, 18, 64],⟨areaIndex (1,4,7),true,(442371/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 25, 268],⟨areaIndex (1,6,9),true,(396809/1000000)⟩⟩, .regular ⟨.polynomial 39,[288, 283, 15],⟨areaIndex (2,4,8),true,(379953/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[289, 283, 26],⟨areaIndex (2,4,9),true,(363699/1000000)⟩⟩, .support 43 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [286, 55] ⟨areaIndex (0,2,9),true,(137619/1000000)⟩,
   .regular ⟨.polynomial 61,[31],⟨areaIndex (2,3,4),false,(40947/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[269, 290, 58, 27, 323, 296, 285],⟨areaIndex (3,4,6),true,(14427/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(14427/50000)⟩, ⟨areaIndex (2,3,4),false,(40947/50000)⟩, ⟨areaIndex (0,2,9),true,(137619/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(363699/1000000)⟩, ⟨areaIndex (2,4,8),true,(379953/1000000)⟩, ⟨areaIndex (1,6,9),true,(396809/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(442371/1000000)⟩, ⟨areaIndex (1,2,8),true,(1497/4000)⟩, ⟨areaIndex (1,2,4),true,(275317/500000)⟩,
   ⟨areaIndex (0,8,9),true,(67817/200000)⟩, ⟨areaIndex (0,6,9),true,(390417/1000000)⟩, ⟨areaIndex (0,5,9),true,(733719/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[270, 291, 59, 28, 14, 293, 50],⟨areaIndex (4,6,7),true,(147297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[271, 292, 60, 29, 49, 4, 35],⟨areaIndex (4,6,9),true,(246631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[272, 293, 61, 30, 11, 51, 31],⟨areaIndex (6,8,9),true,(397/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[193, 291, 22, 56, 18, 297, 282],⟨areaIndex (3,7,9),true,(128251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[273, 289, 26, 325, 61, 309, 10],⟨areaIndex (1,7,8),true,(66897/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[273, 288, 59, 326, 22, 6, 38],⟨areaIndex (2,4,8),false,(282921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[273, 4, 16, 29, 342, 14, 314],⟨areaIndex (1,2,6),true,(29601/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,1,4, false⟩,[274, 5, 17, 30, 341, 267],⟨areaIndex (1,4,6),false,(21719/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[275, 6, 18, 31, 277, 260],⟨areaIndex (3,4,6),false,(441941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[276, 39, 320, 23, 46, 56],⟨areaIndex (1,7,9),true,(49817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[22, 65, 36, 69, 58, 44, 40],⟨areaIndex (4,6,9),true,(25007/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[69, 285, 322, 37, 345, 3, 271],⟨areaIndex (1,4,7),false,(74149/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(74149/125000)⟩, ⟨areaIndex (4,6,9),true,(25007/100000)⟩, ⟨areaIndex (1,7,9),true,(49817/500000)⟩,
   ⟨areaIndex (3,4,6),false,(441941/1000000)⟩, ⟨areaIndex (1,4,6),false,(21719/100000)⟩, ⟨areaIndex (1,2,6),true,(29601/100000)⟩,
   ⟨areaIndex (2,4,8),false,(282921/500000)⟩, ⟨areaIndex (1,7,8),true,(66897/500000)⟩, ⟨areaIndex (3,7,9),true,(128251/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(397/2500)⟩, ⟨areaIndex (4,6,9),true,(246631/1000000)⟩, ⟨areaIndex (4,6,7),true,(147297/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[70, 286, 323, 38, 60, 1],⟨areaIndex (4,7,9),true,(178451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[273, 2, 18, 316, 346, 332, 24],⟨areaIndex (0,5,6),true,(159651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[274, 3, 19, 317, 51, 281],⟨areaIndex (0,6,9),false,(513347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[16, 66, 308, 39, 351, 350, 349],⟨areaIndex (0,1,7),true,(104721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[17, 67, 309, 40, 17],⟨areaIndex (3,4,7),false,(294051/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[18, 68, 310, 41, 308, 38, 295],⟨areaIndex (5,6,7),true,(56713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[19, 303, 22, 261, 34, 341, 337],⟨areaIndex (0,5,8),true,(422393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[13, 39, 307, 312, 36, 345],⟨areaIndex (0,2,7),true,(161059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[14, 40, 308, 313, 28, 27],⟨areaIndex (1,2,7),true,(152011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,3,4, false⟩,[274, 295, 308, 311, 318, 21, 231],⟨areaIndex (3,4,7),true,(384809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[275, 296, 309, 312, 55, 300, 56],⟨areaIndex (4,5,7),true,(122227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[6, 43, 304, 308, 317, 26, 310],⟨areaIndex (2,8,9),true,(135807/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(135807/1000000)⟩, ⟨areaIndex (4,5,7),true,(122227/1000000)⟩, ⟨areaIndex (3,4,7),true,(384809/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(152011/1000000)⟩, ⟨areaIndex (0,2,7),true,(161059/1000000)⟩, ⟨areaIndex (0,5,8),true,(422393/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(56713/500000)⟩, ⟨areaIndex (3,4,7),false,(294051/500000)⟩, ⟨areaIndex (0,1,7),true,(104721/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(513347/1000000)⟩, ⟨areaIndex (0,5,6),true,(159651/1000000)⟩, ⟨areaIndex (4,7,9),true,(178451/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 47,[23, 298],⟨areaIndex (1,4,9),true,(747147/1000000)⟩⟩, .regular ⟨.polynomial 62,[53, 11, 316],⟨areaIndex (0,2,5),true,(539151/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[61, 337, 22],⟨areaIndex (0,3,9),true,(92389/250000)⟩⟩, .regular ⟨.polynomial 80,[50, 37, 16],⟨areaIndex (0,4,9),true,(749539/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 54, 10],⟨areaIndex (0,5,7),true,(238747/500000)⟩⟩, .regular ⟨.polynomial 76,[0, 340, 61],⟨areaIndex (0,5,9),true,(734941/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[15, 341, 304],⟨areaIndex (0,6,7),false,(327347/1000000)⟩⟩, .regular ⟨.polynomial 50,[24, 334, 58],⟨areaIndex (1,2,4),true,(562519/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 27, 320],⟨areaIndex (1,2,8),true,(75761/200000)⟩⟩, .regular ⟨.polynomial 66,[58, 23, 307],⟨areaIndex (1,6,9),true,(397209/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[327, 321, 21],⟨areaIndex (2,4,9),true,(364451/1000000)⟩⟩, .regular ⟨.polynomial 77,[371, 5, 368, 37, 305],⟨areaIndex (0,1,9),true,(104903/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(104903/1000000)⟩, ⟨areaIndex (2,4,9),true,(364451/1000000)⟩, ⟨areaIndex (1,6,9),true,(397209/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(75761/200000)⟩, ⟨areaIndex (1,2,4),true,(562519/1000000)⟩, ⟨areaIndex (0,6,7),false,(327347/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(734941/1000000)⟩, ⟨areaIndex (0,5,7),true,(238747/500000)⟩, ⟨areaIndex (0,4,9),true,(749539/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(92389/250000)⟩, ⟨areaIndex (0,2,5),true,(539151/1000000)⟩, ⟨areaIndex (1,4,9),true,(747147/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 5,[4, 324, 3, 329, 30],⟨areaIndex (1,2,7),true,(154713/1000000)⟩⟩, .regular ⟨.polynomial 53,[372, 15, 361, 342, 299],⟨areaIndex (0,3,7),true,(29673/200000)⟩⟩,
   .regular ⟨.polynomial 10,[357, 314, 10, 315, 289],⟨areaIndex (4,5,9),true,(123001/1000000)⟩⟩, .regular ⟨.polynomial 54,[336, 317, 66, 325, 30],⟨areaIndex (2,4,5),true,(91277/500000)⟩⟩,
   .regular ⟨.polynomial 67,[11, 314, 351, 22, 9],⟨areaIndex (5,7,9),true,(167881/1000000)⟩⟩, .regular ⟨.polynomial 55,[5, 28, 352, 16, 308],⟨areaIndex (1,7,9),true,(100221/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 316, 353, 31, 27],⟨areaIndex (4,7,9),true,(181093/1000000)⟩⟩, .regular ⟨.polynomial 16,[320, 16, 319, 366, 4, 364, 312],⟨areaIndex (5,8,9),true,(134077/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[12, 54, 9, 376, 352, 67, 304],⟨areaIndex (0,2,6),true,(294909/1000000)⟩⟩, .regular ⟨.polynomial 56,[5, 55, 323, 47, 336, 17, 311],⟨areaIndex (2,4,6),true,(175253/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[28, 21, 320, 350, 5, 349, 34],⟨areaIndex (5,6,9),true,(929/5000)⟩⟩, .regular ⟨.polynomial 22,[321, 64, 358, 1, 57, 340, 302],⟨areaIndex (0,6,7),true,(103887/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(103887/500000)⟩, ⟨areaIndex (5,6,9),true,(929/5000)⟩, ⟨areaIndex (2,4,6),true,(175253/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(294909/1000000)⟩, ⟨areaIndex (5,8,9),true,(134077/1000000)⟩, ⟨areaIndex (4,7,9),true,(181093/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(100221/1000000)⟩, ⟨areaIndex (5,7,9),true,(167881/1000000)⟩, ⟨areaIndex (2,4,5),true,(91277/500000)⟩,
   ⟨areaIndex (4,5,9),true,(123001/1000000)⟩, ⟨areaIndex (0,3,7),true,(29673/200000)⟩, ⟨areaIndex (1,2,7),true,(154713/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 23,[322, 16, 6, 2, 14, 341, 303],⟨areaIndex (1,6,7),true,(210311/1000000)⟩⟩, .regular ⟨.polynomial 25,[373, 337, 334, 29, 370, 342, 300],⟨areaIndex (2,3,7),true,(69203/500000)⟩⟩,
   .regular ⟨.polynomial 81,[383, 39, 20, 353, 14, 328, 309],⟨areaIndex (0,4,6),true,(109257/1000000)⟩⟩, .regular ⟨.polynomial 70,[379, 328, 374, 55, 25, 336, 258],⟨areaIndex (0,4,8),true,(79293/200000)⟩⟩,
   .regular ⟨.polynomial 30,[380, 330, 349, 38, 376, 343, 323],⟨areaIndex (3,5,6),true,(54741/200000)⟩⟩, .regular ⟨.polynomial 57,[346, 50, 341, 42, 57, 327, 306],⟨areaIndex (4,7,8),true,(196473/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[389, 0, 378, 49, 388, 335, 316],⟨areaIndex (0,7,8),true,(153777/1000000)⟩⟩, .regular ⟨.polynomial 78,[265, 343, 20, 336, 349, 1, 56],⟨areaIndex (7,8,9),true,(47699/500000)⟩⟩,
   .regular ⟨.polynomial 79,[11, 5, 10],⟨areaIndex (0,2,4),true,(579419/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 43, 348],⟨areaIndex (0,2,5),true,(13689/25000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 369, 54],⟨areaIndex (0,3,9),true,(23101/62500)⟩⟩, .regular ⟨.polynomial 35,[8, 11, 58],⟨areaIndex (0,4,7),true,(58041/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(58041/125000)⟩, ⟨areaIndex (0,3,9),true,(23101/62500)⟩, ⟨areaIndex (0,2,5),true,(13689/25000)⟩,
   ⟨areaIndex (0,2,4),true,(579419/1000000)⟩, ⟨areaIndex (7,8,9),true,(47699/500000)⟩, ⟨areaIndex (0,7,8),true,(153777/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(196473/1000000)⟩, ⟨areaIndex (3,5,6),true,(54741/200000)⟩, ⟨areaIndex (0,4,8),true,(79293/200000)⟩,
   ⟨areaIndex (0,4,6),true,(109257/1000000)⟩, ⟨areaIndex (2,3,7),true,(69203/500000)⟩, ⟨areaIndex (1,6,7),true,(210311/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 82,[9, 70, 49],⟨areaIndex (0,4,9),true,(46859/62500)⟩⟩, .regular ⟨.polynomial 72,[47, 13, 43],⟨areaIndex (0,5,7),true,(480851/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[328, 373, 21],⟨areaIndex (0,5,7),false,(616579/1000000)⟩⟩, .regular ⟨.polynomial 73,[1, 374, 22],⟨areaIndex (0,5,9),true,(185433/250000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 375, 338],⟨areaIndex (0,6,9),true,(196887/500000)⟩⟩, .regular ⟨.polynomial 74,[10, 376, 9],⟨areaIndex (0,8,9),true,(13687/40000)⟩⟩,
   .regular ⟨.polynomial 59,[59, 369, 20],⟨areaIndex (1,2,4),true,(564263/1000000)⟩⟩, .regular ⟨.polynomial 75,[30, 62, 355],⟨areaIndex (1,2,8),true,(381507/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[371, 19, 67],⟨areaIndex (1,4,7),true,(28163/62500)⟩⟩, .regular ⟨.polynomial 37,[20, 27, 343],⟨areaIndex (1,6,9),true,(100883/250000)⟩⟩,
   .regular ⟨.polynomial 39,[363, 358, 16],⟨areaIndex (2,4,8),true,(382473/1000000)⟩⟩, .regular ⟨.polynomial 40,[364, 358, 28],⟨areaIndex (2,4,9),true,(367093/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(367093/1000000)⟩, ⟨areaIndex (2,4,8),true,(382473/1000000)⟩, ⟨areaIndex (1,6,9),true,(100883/250000)⟩,
   ⟨areaIndex (1,4,7),true,(28163/62500)⟩, ⟨areaIndex (1,2,8),true,(381507/1000000)⟩, ⟨areaIndex (1,2,4),true,(564263/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(13687/40000)⟩, ⟨areaIndex (0,6,9),true,(196887/500000)⟩, ⟨areaIndex (0,5,9),true,(185433/250000)⟩,
   ⟨areaIndex (0,5,7),false,(616579/1000000)⟩, ⟨areaIndex (0,5,7),true,(480851/1000000)⟩, ⟨areaIndex (0,4,9),true,(46859/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.support 43 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [361, 57] ⟨areaIndex (0,2,9),true,(34749/250000)⟩, .regular ⟨.polynomial 61,[33],⟨areaIndex (2,3,4),false,(408723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[344, 365, 60, 29, 398, 371, 360],⟨areaIndex (3,4,6),true,(144647/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[345, 366, 61, 30, 15, 368, 52],⟨areaIndex (4,6,7),true,(29757/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[346, 367, 62, 31, 10, 52, 32],⟨areaIndex (6,8,9),true,(39863/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[267, 365, 22, 57, 18, 371, 356],⟨areaIndex (3,7,9),true,(128271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[347, 363, 26, 399, 62, 383, 9],⟨areaIndex (1,7,8),true,(33683/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[347, 362, 60, 400, 22, 5, 39],⟨areaIndex (2,4,8),false,(35213/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[347, 69, 15, 29, 416, 13, 388],⟨areaIndex (1,2,6),true,(303853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[348, 70, 16, 30, 350, 333],⟨areaIndex (3,4,6),false,(109693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[349, 39, 393, 22, 46, 57],⟨areaIndex (1,7,9),true,(12567/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,0,5, false⟩,[20, 65, 35, 69, 20],⟨areaIndex (0,5,6),false,(295379/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(295379/1000000)⟩, ⟨areaIndex (1,7,9),true,(12567/125000)⟩, ⟨areaIndex (3,4,6),false,(109693/250000)⟩,
   ⟨areaIndex (1,2,6),true,(303853/1000000)⟩, ⟨areaIndex (2,4,8),false,(35213/62500)⟩, ⟨areaIndex (1,7,8),true,(33683/250000)⟩,
   ⟨areaIndex (3,7,9),true,(128271/1000000)⟩, ⟨areaIndex (6,8,9),true,(39863/250000)⟩, ⟨areaIndex (4,6,7),true,(29757/200000)⟩,
   ⟨areaIndex (3,4,6),true,(144647/500000)⟩, ⟨areaIndex (2,3,4),false,(408723/500000)⟩, ⟨areaIndex (0,2,9),true,(34749/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[21, 66, 36, 70, 23, 45, 41],⟨areaIndex (4,6,9),true,(126669/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[70, 359, 396, 37, 1, 351],⟨areaIndex (0,5,7),false,(153261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[71, 360, 397, 38, 25, 1],⟨areaIndex (4,7,9),true,(90861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[72, 361, 398, 39, 23, 40],⟨areaIndex (5,7,9),true,(33607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[348, 3, 18, 391, 421, 407, 24],⟨areaIndex (0,5,6),true,(40121/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[349, 4, 19, 392, 53, 356],⟨areaIndex (0,6,9),false,(509423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[350, 5, 20, 393, 350],⟨areaIndex (1,6,9),false,(21907/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[17, 69, 384, 41, 427, 426, 425],⟨areaIndex (0,1,7),true,(104751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[18, 70, 385, 42, 18],⟨areaIndex (3,4,7),false,(14651/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[19, 71, 386, 43, 384, 40, 371],⟨areaIndex (5,6,7),true,(56779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[20, 379, 23, 337, 36, 417, 413],⟨areaIndex (0,5,8),true,(85183/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[15, 41, 383, 388, 38, 421],⟨areaIndex (0,2,7),true,(32693/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(32693/200000)⟩, ⟨areaIndex (0,5,8),true,(85183/200000)⟩, ⟨areaIndex (5,6,7),true,(56779/500000)⟩,
   ⟨areaIndex (3,4,7),false,(14651/25000)⟩, ⟨areaIndex (0,1,7),true,(104751/1000000)⟩, ⟨areaIndex (1,6,9),false,(21907/40000)⟩,
   ⟨areaIndex (0,6,9),false,(509423/1000000)⟩, ⟨areaIndex (0,5,6),true,(40121/250000)⟩, ⟨areaIndex (5,7,9),true,(33607/200000)⟩,
   ⟨areaIndex (4,7,9),true,(90861/500000)⟩, ⟨areaIndex (0,5,7),false,(153261/250000)⟩, ⟨areaIndex (4,6,9),true,(126669/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[16, 42, 384, 389, 29, 28],⟨areaIndex (1,2,7),true,(31223/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,3,4, false⟩,[350, 371, 384, 387, 394, 22, 307],⟨areaIndex (3,4,7),true,(384997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[351, 372, 385, 388, 58, 376, 59],⟨areaIndex (4,5,7),true,(122777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[6, 45, 380, 384, 393, 27, 386],⟨areaIndex (2,8,9),true,(8531/62500)⟩⟩,
   .regular ⟨.polynomial 62,[55, 11, 391],⟨areaIndex (0,2,5),true,(548393/1000000)⟩⟩, .regular ⟨.polynomial 48,[63, 412, 23],⟨areaIndex (0,3,9),true,(92409/250000)⟩⟩,
   .regular ⟨.polynomial 80,[51, 37, 17],⟨areaIndex (0,4,9),true,(756369/1000000)⟩⟩, .regular ⟨.polynomial 63,[14, 55, 9],⟨areaIndex (0,5,7),true,(60227/125000)⟩⟩,
   .regular ⟨.polynomial 76,[0, 415, 16],⟨areaIndex (0,5,9),true,(742851/1000000)⟩⟩, .regular ⟨.polynomial 64,[15, 416, 379],⟨areaIndex (0,6,7),false,(323423/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[25, 409, 60],⟨areaIndex (1,2,4),true,(286053/500000)⟩⟩, .regular ⟨.polynomial 65,[10, 28, 395],⟨areaIndex (1,2,8),true,(383847/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(383847/1000000)⟩, ⟨areaIndex (1,2,4),true,(286053/500000)⟩, ⟨areaIndex (0,6,7),false,(323423/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(742851/1000000)⟩, ⟨areaIndex (0,5,7),true,(60227/125000)⟩, ⟨areaIndex (0,4,9),true,(756369/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(92409/250000)⟩, ⟨areaIndex (0,2,5),true,(548393/1000000)⟩, ⟨areaIndex (2,8,9),true,(8531/62500)⟩,
   ⟨areaIndex (4,5,7),true,(122777/1000000)⟩, ⟨areaIndex (3,4,7),true,(384997/1000000)⟩, ⟨areaIndex (1,2,7),true,(31223/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 83,[411, 38, 23],⟨areaIndex (1,4,9),true,(74987/100000)⟩⟩, .regular ⟨.polynomial 66,[60, 26, 383],⟨areaIndex (1,6,9),true,(403847/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[403, 397, 23],⟨areaIndex (2,4,9),true,(183861/500000)⟩⟩, .regular ⟨.polynomial 77,[447, 6, 444, 38, 381],⟨areaIndex (0,1,9),true,(5301/50000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 400, 4, 405, 32],⟨areaIndex (1,2,7),true,(39449/250000)⟩⟩, .regular ⟨.polynomial 53,[448, 15, 437, 418, 375],⟨areaIndex (0,3,7),true,(74201/500000)⟩⟩,
   .regular ⟨.polynomial 10,[433, 390, 11, 391, 365],⟨areaIndex (4,5,9),true,(61999/500000)⟩⟩, .regular ⟨.polynomial 54,[412, 393, 69, 401, 33],⟨areaIndex (2,4,5),true,(92121/500000)⟩⟩,
   .regular ⟨.polynomial 84,[448, 31, 51, 419, 25],⟨areaIndex (0,4,6),true,(21977/200000)⟩⟩, .regular ⟨.polynomial 67,[13, 391, 428, 23, 11],⟨areaIndex (5,7,9),true,(171199/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 31, 429, 9, 385],⟨areaIndex (1,7,9),true,(10113/100000)⟩⟩, .regular ⟨.polynomial 13,[16, 393, 430, 34, 29],⟨areaIndex (4,7,9),true,(184331/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(184331/1000000)⟩, ⟨areaIndex (1,7,9),true,(10113/100000)⟩, ⟨areaIndex (5,7,9),true,(171199/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(21977/200000)⟩, ⟨areaIndex (2,4,5),true,(92121/500000)⟩, ⟨areaIndex (4,5,9),true,(61999/500000)⟩,
   ⟨areaIndex (0,3,7),true,(74201/500000)⟩, ⟨areaIndex (1,2,7),true,(39449/250000)⟩, ⟨areaIndex (0,1,9),true,(5301/50000)⟩,
   ⟨areaIndex (2,4,9),true,(183861/500000)⟩, ⟨areaIndex (1,6,9),true,(403847/1000000)⟩, ⟨areaIndex (1,4,9),true,(74987/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 16,[397, 18, 396, 443, 5, 441, 389],⟨areaIndex (5,8,9),true,(67099/500000)⟩⟩, .regular ⟨.polynomial 68,[14, 56, 10, 453, 429, 4, 381],⟨areaIndex (0,2,6),true,(301671/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 57, 400, 49, 413, 19, 388],⟨areaIndex (2,4,6),true,(177579/1000000)⟩⟩, .regular ⟨.polynomial 22,[397, 66, 434, 0, 58, 416, 378],⟨areaIndex (0,6,7),true,(210711/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[398, 17, 5, 1, 14, 417, 379],⟨areaIndex (1,6,7),true,(214059/1000000)⟩⟩, .regular ⟨.polynomial 25,[449, 413, 410, 29, 446, 418, 376],⟨areaIndex (2,3,7),true,(138757/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[459, 41, 21, 429, 14, 404, 385],⟨areaIndex (0,4,6),true,(11049/100000)⟩⟩, .regular ⟨.polynomial 70,[455, 404, 450, 56, 26, 412, 334],⟨areaIndex (0,4,8),true,(399341/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[456, 406, 425, 39, 452, 419, 399],⟨areaIndex (3,5,6),true,(13721/50000)⟩⟩, .regular ⟨.polynomial 57,[422, 52, 417, 44, 58, 403, 382],⟨areaIndex (4,7,8),true,(198077/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[465, 0, 454, 51, 464, 411, 392],⟨areaIndex (0,7,8),true,(154823/1000000)⟩⟩, .regular ⟨.polynomial 78,[341, 419, 20, 412, 425, 1, 57],⟨areaIndex (7,8,9),true,(96127/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(96127/1000000)⟩, ⟨areaIndex (0,7,8),true,(154823/1000000)⟩, ⟨areaIndex (4,7,8),true,(198077/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(13721/50000)⟩, ⟨areaIndex (0,4,8),true,(399341/1000000)⟩, ⟨areaIndex (0,4,6),true,(11049/100000)⟩,
   ⟨areaIndex (2,3,7),true,(138757/1000000)⟩, ⟨areaIndex (1,6,7),true,(214059/1000000)⟩, ⟨areaIndex (0,6,7),true,(210711/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(177579/1000000)⟩, ⟨areaIndex (0,2,6),true,(301671/1000000)⟩, ⟨areaIndex (5,8,9),true,(67099/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 79,[10, 5, 9],⟨areaIndex (0,2,4),true,(29487/50000)⟩⟩, .regular ⟨.polynomial 34,[11, 44, 424],⟨areaIndex (0,2,5),true,(111031/200000)⟩⟩,
   .regular ⟨.polynomial 85,[38, 3, 422],⟨areaIndex (0,2,8),true,(51411/125000)⟩⟩, .regular ⟨.polynomial 58,[21, 446, 57],⟨areaIndex (0,3,9),true,(369673/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 12, 60],⟨areaIndex (0,4,7),true,(234993/500000)⟩⟩, .regular ⟨.polynomial 82,[10, 72, 52],⟨areaIndex (0,4,9),true,(378801/500000)⟩⟩,
   .regular ⟨.polynomial 72,[49, 14, 44],⟨areaIndex (0,5,7),true,(484753/1000000)⟩⟩, .regular ⟨.polynomial 73,[0, 450, 21],⟨areaIndex (0,5,9),true,(93619/125000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 451, 414],⟨areaIndex (0,6,9),true,(396711/1000000)⟩⟩, .regular ⟨.polynomial 74,[10, 452, 9],⟨areaIndex (0,8,9),true,(6879/20000)⟩⟩,
   .regular ⟨.polynomial 59,[61, 445, 19],⟨areaIndex (1,2,4),true,(17951/31250)⟩⟩, .regular ⟨.polynomial 75,[30, 64, 431],⟨areaIndex (1,2,8),true,(48191/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(48191/125000)⟩, ⟨areaIndex (1,2,4),true,(17951/31250)⟩, ⟨areaIndex (0,8,9),true,(6879/20000)⟩,
   ⟨areaIndex (0,6,9),true,(396711/1000000)⟩, ⟨areaIndex (0,5,9),true,(93619/125000)⟩, ⟨areaIndex (0,5,7),true,(484753/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(378801/500000)⟩, ⟨areaIndex (0,4,7),true,(234993/500000)⟩, ⟨areaIndex (0,3,9),true,(369673/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(51411/125000)⟩, ⟨areaIndex (0,2,5),true,(111031/200000)⟩, ⟨areaIndex (0,2,4),true,(29487/50000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 60,[447, 19, 68],⟨areaIndex (1,4,7),true,(113961/250000)⟩⟩, .regular ⟨.polynomial 86,[448, 35, 60],⟨areaIndex (1,4,9),true,(150037/200000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 27, 420],⟨areaIndex (1,6,9),true,(408189/1000000)⟩⟩, .regular ⟨.polynomial 87,[73, 403, 36],⟨areaIndex (3,4,9),false,(692681/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[441, 436, 18],⟨areaIndex (2,4,8),true,(384077/1000000)⟩⟩, .regular ⟨.polynomial 40,[442, 436, 29],⟨areaIndex (2,4,9),true,(370331/1000000)⟩⟩,
   .support 43 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [439, 60] ⟨areaIndex (0,2,9),true,(70033/500000)⟩, .regular ⟨.polynomial 61,[35],⟨areaIndex (2,3,4),false,(407879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[422, 443, 63, 30, 15, 445, 53],⟨areaIndex (4,6,7),true,(29987/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[423, 444, 64, 31, 11, 53, 32],⟨areaIndex (6,8,9),true,(39973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[344, 442, 23, 58, 18, 448, 433],⟨areaIndex (3,7,9),true,(64139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[424, 440, 27, 476, 63, 460, 10],⟨areaIndex (1,7,8),true,(4229/31250)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(4229/31250)⟩, ⟨areaIndex (3,7,9),true,(64139/500000)⟩, ⟨areaIndex (6,8,9),true,(39973/250000)⟩,
   ⟨areaIndex (4,6,7),true,(29987/200000)⟩, ⟨areaIndex (2,3,4),false,(407879/500000)⟩, ⟨areaIndex (0,2,9),true,(70033/500000)⟩,
   ⟨areaIndex (2,4,9),true,(370331/1000000)⟩, ⟨areaIndex (2,4,8),true,(384077/1000000)⟩, ⟨areaIndex (3,4,9),false,(692681/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(408189/1000000)⟩, ⟨areaIndex (1,4,9),true,(150037/200000)⟩, ⟨areaIndex (1,4,7),true,(113961/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[424, 439, 61, 477, 23, 4, 40],⟨areaIndex (2,4,8),false,(112161/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,0,4, false⟩,[424, 72, 16, 30, 424],⟨areaIndex (0,4,6),false,(115023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[425, 73, 17, 31, 494, 15, 466],⟨areaIndex (1,2,6),true,(310009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,1,4, false⟩,[426, 74, 18, 32, 493, 419],⟨areaIndex (1,4,6),false,(25397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[427, 75, 19, 33, 429, 12],⟨areaIndex (3,4,6),false,(435679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[428, 41, 472, 24, 49, 15],⟨areaIndex (1,7,9),true,(101477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[76, 68, 38, 73, 24, 47, 42],⟨areaIndex (4,6,9),true,(128579/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[73, 437, 474, 39, 5, 430],⟨areaIndex (0,4,7),false,(600753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[74, 438, 475, 40, 498, 4, 424],⟨areaIndex (1,4,7),false,(117067/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[75, 439, 476, 41, 27, 2],⟨areaIndex (4,7,9),true,(92627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[426, 3, 19, 469, 499, 485, 26],⟨areaIndex (0,5,6),true,(32247/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[427, 4, 20, 470, 55, 434],⟨areaIndex (0,6,9),false,(504893/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,6,9),false,(504893/1000000)⟩, ⟨areaIndex (0,5,6),true,(32247/200000)⟩, ⟨areaIndex (4,7,9),true,(92627/500000)⟩,
   ⟨areaIndex (1,4,7),false,(117067/200000)⟩, ⟨areaIndex (0,4,7),false,(600753/1000000)⟩, ⟨areaIndex (4,6,9),true,(128579/500000)⟩,
   ⟨areaIndex (1,7,9),true,(101477/1000000)⟩, ⟨areaIndex (3,4,6),false,(435679/1000000)⟩, ⟨areaIndex (1,4,6),false,(25397/125000)⟩,
   ⟨areaIndex (1,2,6),true,(310009/1000000)⟩, ⟨areaIndex (0,4,6),false,(115023/500000)⟩, ⟨areaIndex (2,4,8),false,(112161/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[428, 5, 21, 471, 428],⟨areaIndex (1,6,9),false,(108771/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[17, 71, 462, 43, 505, 504, 503],⟨areaIndex (0,1,7),true,(104781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[18, 72, 463, 44, 18],⟨areaIndex (3,4,7),false,(584001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[19, 73, 464, 45, 462, 42, 449],⟨areaIndex (5,6,7),true,(56841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[20, 457, 23, 415, 38, 495, 491],⟨areaIndex (0,5,8),true,(428651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[16, 43, 461, 466, 40, 38],⟨areaIndex (0,2,7),true,(166003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[17, 44, 462, 467, 31, 30],⟨areaIndex (1,2,7),true,(159193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[428, 449, 462, 465, 59, 453, 60],⟨areaIndex (4,5,7),true,(61723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[5, 46, 457, 461, 470, 26, 463],⟨areaIndex (2,8,9),true,(137163/1000000)⟩⟩, .regular ⟨.polynomial 62,[55, 10, 468],⟨areaIndex (0,2,5),true,(277953/500000)⟩⟩,
   .regular ⟨.polynomial 88,[4, 47, 466],⟨areaIndex (0,2,8),true,(206913/500000)⟩⟩, .regular ⟨.polynomial 48,[65, 490, 24],⟨areaIndex (0,3,9),true,(4621/12500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(4621/12500)⟩, ⟨areaIndex (0,2,8),true,(206913/500000)⟩, ⟨areaIndex (0,2,5),true,(277953/500000)⟩,
   ⟨areaIndex (2,8,9),true,(137163/1000000)⟩, ⟨areaIndex (4,5,7),true,(61723/500000)⟩, ⟨areaIndex (1,2,7),true,(159193/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(166003/1000000)⟩, ⟨areaIndex (0,5,8),true,(428651/1000000)⟩, ⟨areaIndex (5,6,7),true,(56841/500000)⟩,
   ⟨areaIndex (3,4,7),false,(584001/1000000)⟩, ⟨areaIndex (0,1,7),true,(104781/1000000)⟩, ⟨areaIndex (1,6,9),false,(108771/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 80,[53, 39, 17],⟨areaIndex (0,4,9),true,(764359/1000000)⟩⟩, .regular ⟨.polynomial 63,[14, 57, 9],⟨areaIndex (0,5,7),true,(121407/250000)⟩⟩,
   .regular ⟨.polynomial 76,[0, 493, 64],⟨areaIndex (0,5,9),true,(749827/1000000)⟩⟩, .regular ⟨.polynomial 64,[15, 494, 457],⟨areaIndex (0,6,7),false,(318893/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[25, 487, 61],⟨areaIndex (1,2,4),true,(145147/250000)⟩⟩, .regular ⟨.polynomial 65,[10, 29, 473],⟨areaIndex (1,2,8),true,(387521/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[489, 61, 33],⟨areaIndex (1,4,7),true,(228497/500000)⟩⟩, .regular ⟨.polynomial 66,[62, 25, 461],⟨areaIndex (1,6,9),true,(51067/125000)⟩⟩,
   .regular ⟨.polynomial 2,[481, 475, 22],⟨areaIndex (2,4,9),true,(185627/500000)⟩⟩, .regular ⟨.polynomial 77,[525, 6, 522, 38, 459],⟨areaIndex (0,1,9),true,(106987/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 478, 11, 483, 33],⟨areaIndex (0,2,7),true,(20803/125000)⟩⟩, .regular ⟨.polynomial 5,[6, 479, 5, 484, 34],⟨areaIndex (1,2,7),true,(5017/31250)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(5017/31250)⟩, ⟨areaIndex (0,2,7),true,(20803/125000)⟩, ⟨areaIndex (0,1,9),true,(106987/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(185627/500000)⟩, ⟨areaIndex (1,6,9),true,(51067/125000)⟩, ⟨areaIndex (1,4,7),true,(228497/500000)⟩,
   ⟨areaIndex (1,2,8),true,(387521/1000000)⟩, ⟨areaIndex (1,2,4),true,(145147/250000)⟩, ⟨areaIndex (0,6,7),false,(318893/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(749827/1000000)⟩, ⟨areaIndex (0,5,7),true,(121407/250000)⟩, ⟨areaIndex (0,4,9),true,(764359/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 10,[511, 468, 11, 469, 443],⟨areaIndex (4,5,9),true,(25033/200000)⟩⟩, .regular ⟨.polynomial 54,[490, 471, 70, 479, 32],⟨areaIndex (2,4,5),true,(186047/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[526, 31, 53, 497, 25],⟨areaIndex (0,4,6),true,(27953/250000)⟩⟩, .regular ⟨.polynomial 90,[25, 29, 506, 8, 31],⟨areaIndex (1,7,9),true,(6441/62500)⟩⟩,
   .regular ⟨.polynomial 67,[14, 470, 507, 24, 12],⟨areaIndex (5,7,9),true,(174779/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 471, 508, 34, 29],⟨areaIndex (4,7,9),true,(588/3125)⟩⟩,
   .regular ⟨.polynomial 16,[475, 18, 474, 521, 5, 519, 467],⟨areaIndex (5,8,9),true,(26867/200000)⟩⟩, .regular ⟨.polynomial 68,[14, 58, 10, 531, 507, 4, 459],⟨areaIndex (0,2,6),true,(153941/500000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 59, 478, 49, 491, 19, 466],⟨areaIndex (2,4,6),true,(44993/250000)⟩⟩, .regular ⟨.polynomial 22,[475, 68, 512, 0, 60, 494, 456],⟨areaIndex (0,6,7),true,(213577/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[476, 17, 6, 1, 14, 495, 457],⟨areaIndex (1,6,7),true,(21763/100000)⟩⟩, .regular ⟨.polynomial 25,[527, 491, 488, 12, 524, 496, 454],⟨areaIndex (2,3,7),true,(139189/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(139189/1000000)⟩, ⟨areaIndex (1,6,7),true,(21763/100000)⟩, ⟨areaIndex (0,6,7),true,(213577/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(44993/250000)⟩, ⟨areaIndex (0,2,6),true,(153941/500000)⟩, ⟨areaIndex (5,8,9),true,(26867/200000)⟩,
   ⟨areaIndex (4,7,9),true,(588/3125)⟩, ⟨areaIndex (5,7,9),true,(174779/1000000)⟩, ⟨areaIndex (1,7,9),true,(6441/62500)⟩,
   ⟨areaIndex (0,4,6),true,(27953/250000)⟩, ⟨areaIndex (2,4,5),true,(186047/1000000)⟩, ⟨areaIndex (4,5,9),true,(25033/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 91,[538, 485, 17, 525, 34, 489, 40],⟨areaIndex (1,3,8),true,(103373/1000000)⟩⟩, .regular ⟨.polynomial 92,[20, 486, 498, 0, 13, 490, 40],⟨areaIndex (2,3,8),true,(134177/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[534, 483, 529, 57, 28, 491, 413],⟨areaIndex (0,4,8),true,(401339/1000000)⟩⟩, .regular ⟨.polynomial 29,[542, 9, 512, 26, 37, 417, 467],⟨areaIndex (0,3,7),true,(74737/500000)⟩⟩,
   .regular ⟨.polynomial 30,[536, 486, 505, 41, 532, 499, 479],⟨areaIndex (3,5,6),true,(55013/200000)⟩⟩, .regular ⟨.polynomial 57,[502, 55, 497, 46, 60, 483, 462],⟨areaIndex (4,7,8),true,(99769/500000)⟩⟩,
   .regular ⟨.polynomial 71,[545, 0, 534, 54, 544, 491, 472],⟨areaIndex (0,7,8),true,(6223/40000)⟩⟩, .regular ⟨.polynomial 78,[421, 499, 22, 492, 505, 1, 59],⟨areaIndex (7,8,9),true,(19379/200000)⟩⟩,
   .regular ⟨.polynomial 79,[12, 17, 11],⟨areaIndex (0,2,4),true,(299833/500000)⟩⟩, .regular ⟨.polynomial 34,[13, 46, 504],⟨areaIndex (0,2,5),true,(562117/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[23, 3, 502],⟨areaIndex (0,2,8),true,(414999/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 526, 60],⟨areaIndex (0,3,9),true,(5793/15625)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(5793/15625)⟩, ⟨areaIndex (0,2,8),true,(414999/1000000)⟩, ⟨areaIndex (0,2,5),true,(562117/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(299833/500000)⟩, ⟨areaIndex (7,8,9),true,(19379/200000)⟩, ⟨areaIndex (0,7,8),true,(6223/40000)⟩,
   ⟨areaIndex (4,7,8),true,(99769/500000)⟩, ⟨areaIndex (3,5,6),true,(55013/200000)⟩, ⟨areaIndex (0,3,7),true,(74737/500000)⟩,
   ⟨areaIndex (0,4,8),true,(401339/1000000)⟩, ⟨areaIndex (2,3,8),true,(134177/1000000)⟩, ⟨areaIndex (1,3,8),true,(103373/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 35,[21, 14, 63],⟨areaIndex (0,4,7),true,(118831/250000)⟩⟩, .regular ⟨.polynomial 82,[22, 76, 54],⟨areaIndex (0,4,9),true,(765681/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[51, 16, 46],⟨areaIndex (0,5,7),true,(244247/500000)⟩⟩, .regular ⟨.polynomial 73,[485, 530, 22],⟨areaIndex (0,5,7),false,(609681/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[1, 531, 23],⟨areaIndex (0,5,9),true,(756273/1000000)⟩⟩, .regular ⟨.polynomial 36,[19, 532, 495],⟨areaIndex (0,6,9),true,(399577/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[11, 533, 10],⟨areaIndex (0,8,9),true,(34547/100000)⟩⟩, .regular ⟨.polynomial 59,[64, 526, 22],⟨areaIndex (1,2,4),true,(582981/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[32, 68, 512],⟨areaIndex (1,2,8),true,(48609/125000)⟩⟩, .regular ⟨.polynomial 60,[528, 22, 72],⟨areaIndex (1,4,7),true,(92113/200000)⟩⟩,
   .regular ⟨.polynomial 37,[23, 30, 500],⟨areaIndex (1,6,9),true,(206843/500000)⟩⟩, .regular ⟨.polynomial 87,[75, 483, 38],⟨areaIndex (3,4,9),false,(687461/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(687461/1000000)⟩, ⟨areaIndex (1,6,9),true,(206843/500000)⟩, ⟨areaIndex (1,4,7),true,(92113/200000)⟩,
   ⟨areaIndex (1,2,8),true,(48609/125000)⟩, ⟨areaIndex (1,2,4),true,(582981/1000000)⟩, ⟨areaIndex (0,8,9),true,(34547/100000)⟩,
   ⟨areaIndex (0,6,9),true,(399577/1000000)⟩, ⟨areaIndex (0,5,9),true,(756273/1000000)⟩, ⟨areaIndex (0,5,7),false,(609681/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(244247/500000)⟩, ⟨areaIndex (0,4,9),true,(765681/1000000)⟩, ⟨areaIndex (0,4,7),true,(118831/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 39,[521, 516, 18],⟨areaIndex (2,4,8),true,(192769/500000)⟩⟩, .regular ⟨.polynomial 40,[522, 516, 31],⟨areaIndex (2,4,9),true,(4677/12500)⟩⟩,
   .regular ⟨.polynomial 93,[515, 511, 20],⟨areaIndex (3,4,7),true,(192769/500000)⟩⟩, .support 43 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [520, 63] ⟨areaIndex (0,2,9),true,(141301/1000000)⟩,
   .regular ⟨.polynomial 61,[38],⟨areaIndex (2,3,4),false,(813953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[503, 524, 66, 33, 16, 526, 57],⟨areaIndex (4,6,7),true,(75541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[504, 525, 67, 34, 11, 57, 35],⟨areaIndex (6,8,9),true,(40077/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[425, 523, 24, 44, 19, 529, 514],⟨areaIndex (3,7,9),true,(4013/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[505, 521, 29, 557, 66, 541, 10],⟨areaIndex (1,7,8),true,(16983/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[505, 520, 64, 558, 24, 4, 43],⟨areaIndex (2,4,8),false,(558139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,4, false⟩,[505, 75, 16, 43, 505],⟨areaIndex (0,4,6),false,(698/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[506, 76, 17, 44, 575, 15, 547],⟨areaIndex (1,2,6),true,(315459/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(315459/1000000)⟩, ⟨areaIndex (0,4,6),false,(698/3125)⟩, ⟨areaIndex (2,4,8),false,(558139/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(16983/125000)⟩, ⟨areaIndex (3,7,9),true,(4013/31250)⟩, ⟨areaIndex (6,8,9),true,(40077/250000)⟩,
   ⟨areaIndex (4,6,7),true,(75541/500000)⟩, ⟨areaIndex (2,3,4),false,(813953/1000000)⟩, ⟨areaIndex (0,2,9),true,(141301/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(192769/500000)⟩, ⟨areaIndex (2,4,9),true,(4677/12500)⟩, ⟨areaIndex (2,4,8),true,(192769/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 6,1,4, false⟩,[507, 77, 18, 45, 574, 500],⟨areaIndex (1,4,6),false,(48981/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[508, 78, 19, 46, 510, 13],⟨areaIndex (3,4,6),false,(21607/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[22, 70, 40, 75, 24, 49, 44],⟨areaIndex (4,6,9),true,(32657/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[75, 517, 554, 41, 4, 510],⟨areaIndex (0,4,7),false,(119403/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[76, 518, 555, 42, 578, 3, 504],⟨areaIndex (1,4,7),false,(58123/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[77, 519, 556, 43, 27, 2],⟨areaIndex (4,7,9),true,(189159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[508, 531, 548, 41, 582, 518, 517],⟨areaIndex (0,2,8),false,(364673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[507, 4, 20, 550, 580, 566, 26],⟨areaIndex (0,5,6),true,(161997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[508, 5, 21, 551, 58, 515],⟨areaIndex (0,6,9),false,(50009/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[509, 6, 22, 552, 509],⟨areaIndex (1,6,9),false,(539757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[17, 19, 543, 46, 586, 585, 584],⟨areaIndex (0,1,7),true,(52407/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[18, 20, 544, 47, 18],⟨areaIndex (3,4,7),false,(145441/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(145441/250000)⟩, ⟨areaIndex (0,1,7),true,(52407/500000)⟩, ⟨areaIndex (1,6,9),false,(539757/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(50009/100000)⟩, ⟨areaIndex (0,5,6),true,(161997/1000000)⟩, ⟨areaIndex (0,2,8),false,(364673/500000)⟩,
   ⟨areaIndex (4,7,9),true,(189159/1000000)⟩, ⟨areaIndex (1,4,7),false,(58123/100000)⟩, ⟨areaIndex (0,4,7),false,(119403/200000)⟩,
   ⟨areaIndex (4,6,9),true,(32657/125000)⟩, ⟨areaIndex (3,4,6),false,(21607/50000)⟩, ⟨areaIndex (1,4,6),false,(48981/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[19, 21, 545, 48, 543, 43, 530],⟨areaIndex (5,6,7),true,(56901/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[20, 538, 24, 47, 589, 588, 587],⟨areaIndex (0,1,8),true,(2108/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[21, 539, 25, 48, 40, 577, 573],⟨areaIndex (0,5,8),true,(43127/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[17, 45, 543, 548, 42, 40],⟨areaIndex (0,2,7),true,(42267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[18, 46, 544, 549, 32, 31],⟨areaIndex (1,2,7),true,(32387/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[510, 531, 544, 547, 63, 535, 64],⟨areaIndex (4,5,7),true,(62093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[6, 48, 539, 543, 552, 28, 545],⟨areaIndex (2,8,9),true,(27589/200000)⟩⟩, .regular ⟨.polynomial 62,[59, 11, 550],⟨areaIndex (0,2,5),true,(562879/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[4, 49, 548],⟨areaIndex (0,2,8),true,(417643/1000000)⟩⟩, .regular ⟨.polynomial 48,[53, 572, 25],⟨areaIndex (0,3,9),true,(37089/100000)⟩⟩,
   .regular ⟨.polynomial 80,[67, 40, 19],⟨areaIndex (0,4,9),true,(154529/200000)⟩⟩, .regular ⟨.polynomial 63,[15, 61, 10],⟨areaIndex (0,5,7),true,(15293/31250)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(15293/31250)⟩, ⟨areaIndex (0,4,9),true,(154529/200000)⟩, ⟨areaIndex (0,3,9),true,(37089/100000)⟩,
   ⟨areaIndex (0,2,8),true,(417643/1000000)⟩, ⟨areaIndex (0,2,5),true,(562879/1000000)⟩, ⟨areaIndex (2,8,9),true,(27589/200000)⟩,
   ⟨areaIndex (4,5,7),true,(62093/500000)⟩, ⟨areaIndex (1,2,7),true,(32387/200000)⟩, ⟨areaIndex (0,2,7),true,(42267/250000)⟩,
   ⟨areaIndex (0,5,8),true,(43127/100000)⟩, ⟨areaIndex (0,1,8),true,(2108/15625)⟩, ⟨areaIndex (5,6,7),true,(56901/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 76,[0, 575, 67],⟨areaIndex (0,5,9),true,(151431/200000)⟩⟩, .regular ⟨.polynomial 64,[16, 576, 539],⟨areaIndex (0,6,7),false,(31409/100000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 569, 65],⟨areaIndex (1,2,4),true,(588431/1000000)⟩⟩, .regular ⟨.polynomial 65,[10, 30, 555],⟨areaIndex (1,2,8),true,(390799/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[571, 65, 34],⟨areaIndex (1,4,7),true,(28857/62500)⟩⟩, .regular ⟨.polynomial 83,[572, 42, 26],⟨areaIndex (1,4,9),true,(383971/500000)⟩⟩,
   .regular ⟨.polynomial 2,[563, 557, 24],⟨areaIndex (2,4,9),true,(375159/1000000)⟩⟩, .regular ⟨.polynomial 77,[607, 6, 604, 39, 541],⟨areaIndex (0,1,9),true,(108017/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 560, 11, 565, 34],⟨areaIndex (0,2,7),true,(169509/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 561, 5, 566, 35],⟨areaIndex (1,2,7),true,(40791/250000)⟩⟩,
   .regular ⟨.polynomial 10,[593, 550, 11, 551, 525],⟨areaIndex (4,5,9),true,(63187/500000)⟩⟩, .regular ⟨.polynomial 54,[572, 553, 74, 561, 33],⟨areaIndex (2,4,5),true,(37617/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(37617/200000)⟩, ⟨areaIndex (4,5,9),true,(63187/500000)⟩, ⟨areaIndex (1,2,7),true,(40791/250000)⟩,
   ⟨areaIndex (0,2,7),true,(169509/1000000)⟩, ⟨areaIndex (0,1,9),true,(108017/1000000)⟩, ⟨areaIndex (2,4,9),true,(375159/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(383971/500000)⟩, ⟨areaIndex (1,4,7),true,(28857/62500)⟩, ⟨areaIndex (1,2,8),true,(390799/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(588431/1000000)⟩, ⟨areaIndex (0,6,7),false,(31409/100000)⟩, ⟨areaIndex (0,5,9),true,(151431/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 84,[608, 33, 54, 579, 26],⟨areaIndex (0,4,6),true,(113861/1000000)⟩⟩, .regular ⟨.polynomial 90,[26, 31, 588, 8, 33],⟨areaIndex (1,7,9),true,(26283/250000)⟩⟩,
   .regular ⟨.polynomial 67,[14, 552, 589, 25, 12],⟨areaIndex (5,7,9),true,(178597/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 553, 590, 36, 30],⟨areaIndex (4,7,9),true,(19227/100000)⟩⟩,
   .regular ⟨.polynomial 16,[557, 18, 556, 603, 5, 601, 549],⟨areaIndex (5,8,9),true,(8413/62500)⟩⟩, .regular ⟨.polynomial 68,[14, 59, 10, 613, 589, 4, 541],⟨areaIndex (0,2,6),true,(78467/250000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 60, 560, 50, 573, 19, 548],⟨areaIndex (2,4,6),true,(182517/1000000)⟩⟩, .regular ⟨.polynomial 69,[30, 13, 557, 587, 4, 586, 38],⟨areaIndex (5,6,9),true,(97947/500000)⟩⟩,
   .regular ⟨.polynomial 22,[558, 71, 595, 1, 62, 577, 539],⟨areaIndex (0,6,7),true,(43277/200000)⟩⟩, .regular ⟨.polynomial 23,[559, 18, 7, 2, 58, 578, 540],⟨areaIndex (1,6,7),true,(221271/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[610, 574, 571, 13, 607, 579, 537],⟨areaIndex (2,3,7),true,(3491/25000)⟩⟩, .regular ⟨.polynomial 91,[621, 568, 18, 608, 36, 572, 43],⟨areaIndex (1,3,8),true,(2619/25000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(2619/25000)⟩, ⟨areaIndex (2,3,7),true,(3491/25000)⟩, ⟨areaIndex (1,6,7),true,(221271/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(43277/200000)⟩, ⟨areaIndex (5,6,9),true,(97947/500000)⟩, ⟨areaIndex (2,4,6),true,(182517/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(78467/250000)⟩, ⟨areaIndex (5,8,9),true,(8413/62500)⟩, ⟨areaIndex (4,7,9),true,(19227/100000)⟩,
   ⟨areaIndex (5,7,9),true,(178597/1000000)⟩, ⟨areaIndex (1,7,9),true,(26283/250000)⟩, ⟨areaIndex (0,4,6),true,(113861/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 92,[21, 569, 581, 0, 14, 573, 43],⟨areaIndex (2,3,8),true,(137021/1000000)⟩⟩, .regular ⟨.polynomial 70,[617, 566, 612, 60, 29, 574, 496],⟨areaIndex (0,4,8),true,(100793/250000)⟩⟩,
   .regular ⟨.polynomial 29,[625, 10, 595, 27, 39, 500, 550],⟨areaIndex (0,3,7),true,(151159/1000000)⟩⟩, .regular ⟨.polynomial 94,[40, 567, 54, 28, 37, 11, 551],⟨areaIndex (0,7,8),true,(157337/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[620, 570, 589, 44, 616, 583, 563],⟨areaIndex (3,5,6),true,(6893/25000)⟩⟩, .regular ⟨.polynomial 57,[586, 58, 581, 50, 64, 567, 546],⟨areaIndex (4,7,8),true,(100513/500000)⟩⟩,
   .regular ⟨.polynomial 78,[504, 582, 23, 575, 588, 0, 61],⟨areaIndex (7,8,9),true,(48863/500000)⟩⟩, .regular ⟨.polynomial 79,[13, 18, 12],⟨areaIndex (0,2,4),true,(305123/500000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 48, 587],⟨areaIndex (0,2,5),true,(113773/200000)⟩⟩, .regular ⟨.polynomial 85,[24, 5, 585],⟨areaIndex (0,2,8),true,(209923/500000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 609, 62],⟨areaIndex (0,3,9),true,(14903/40000)⟩⟩, .regular ⟨.polynomial 35,[22, 14, 65],⟨areaIndex (0,4,7),true,(30083/62500)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(30083/62500)⟩, ⟨areaIndex (0,3,9),true,(14903/40000)⟩, ⟨areaIndex (0,2,8),true,(209923/500000)⟩,
   ⟨areaIndex (0,2,5),true,(113773/200000)⟩, ⟨areaIndex (0,2,4),true,(305123/500000)⟩, ⟨areaIndex (7,8,9),true,(48863/500000)⟩,
   ⟨areaIndex (4,7,8),true,(100513/500000)⟩, ⟨areaIndex (3,5,6),true,(6893/25000)⟩, ⟨areaIndex (0,7,8),true,(157337/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(151159/1000000)⟩, ⟨areaIndex (0,4,8),true,(100793/250000)⟩, ⟨areaIndex (2,3,8),true,(137021/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 82,[23, 78, 57],⟨areaIndex (0,4,9),true,(387347/500000)⟩⟩, .regular ⟨.polynomial 72,[53, 16, 48],⟨areaIndex (0,5,7),true,(61523/125000)⟩⟩,
   .regular ⟨.polynomial 73,[568, 613, 23],⟨areaIndex (0,5,7),false,(605863/1000000)⟩⟩, .regular ⟨.polynomial 73,[1, 614, 24],⟨areaIndex (0,5,9),true,(763781/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 615, 578],⟨areaIndex (0,6,9),true,(80477/200000)⟩⟩, .regular ⟨.polynomial 74,[13, 616, 10],⟨areaIndex (0,8,9),true,(348063/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[66, 609, 23],⟨areaIndex (1,2,4),true,(9234/15625)⟩⟩, .regular ⟨.polynomial 75,[33, 70, 595],⟨areaIndex (1,2,8),true,(98007/250000)⟩⟩,
   .regular ⟨.polynomial 60,[611, 22, 74],⟨areaIndex (1,4,7),true,(465353/1000000)⟩⟩, .regular ⟨.polynomial 37,[23, 31, 583],⟨areaIndex (1,6,9),true,(419403/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[77, 566, 39],⟨areaIndex (3,4,9),false,(681751/1000000)⟩⟩, .regular ⟨.polynomial 39,[604, 599, 17],⟨areaIndex (2,4,8),true,(193513/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(193513/500000)⟩, ⟨areaIndex (3,4,9),false,(681751/1000000)⟩, ⟨areaIndex (1,6,9),true,(419403/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(465353/1000000)⟩, ⟨areaIndex (1,2,8),true,(98007/250000)⟩, ⟨areaIndex (1,2,4),true,(9234/15625)⟩,
   ⟨areaIndex (0,8,9),true,(348063/1000000)⟩, ⟨areaIndex (0,6,9),true,(80477/200000)⟩, ⟨areaIndex (0,5,9),true,(763781/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(605863/1000000)⟩, ⟨areaIndex (0,5,7),true,(61523/125000)⟩, ⟨areaIndex (0,4,9),true,(387347/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 40,[605, 599, 32],⟨areaIndex (2,4,9),true,(37827/100000)⟩⟩, .regular ⟨.polynomial 93,[598, 594, 19],⟨areaIndex (3,4,7),true,(193513/500000)⟩⟩,
   .support 43 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [603, 65] ⟨areaIndex (0,2,9),true,(142611/1000000)⟩, .regular ⟨.polynomial 61,[39],⟨areaIndex (2,3,4),false,(162383/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[586, 607, 68, 34, 16, 609, 58],⟨areaIndex (4,6,7),true,(7617/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[587, 608, 69, 35, 11, 58, 36],⟨areaIndex (6,8,9),true,(160969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[71, 606, 26, 45, 19, 612, 597],⟨areaIndex (3,7,9),true,(128649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[588, 604, 29, 640, 68, 624, 10],⟨areaIndex (1,7,8),true,(136409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[588, 603, 65, 641, 24, 4, 44],⟨areaIndex (2,4,8),false,(138799/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,0,4, false⟩,[588, 78, 16, 44, 588],⟨areaIndex (0,4,6),false,(108227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[589, 79, 17, 45, 658, 15, 630],⟨areaIndex (1,2,6),true,(320677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,1,4, false⟩,[590, 80, 18, 46, 657, 583],⟨areaIndex (1,4,6),false,(37683/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,4,6),false,(37683/200000)⟩, ⟨areaIndex (1,2,6),true,(320677/1000000)⟩, ⟨areaIndex (0,4,6),false,(108227/500000)⟩,
   ⟨areaIndex (2,4,8),false,(138799/250000)⟩, ⟨areaIndex (1,7,8),true,(136409/1000000)⟩, ⟨areaIndex (3,7,9),true,(128649/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(160969/1000000)⟩, ⟨areaIndex (4,6,7),true,(7617/50000)⟩, ⟨areaIndex (2,3,4),false,(162383/200000)⟩,
   ⟨areaIndex (0,2,9),true,(142611/1000000)⟩, ⟨areaIndex (3,4,7),true,(193513/500000)⟩, ⟨areaIndex (2,4,9),true,(37827/100000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[591, 81, 19, 47, 593, 13],⟨areaIndex (3,4,6),false,(428459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,4,9, false⟩,[592, 82, 20, 48, 592],⟨areaIndex (4,6,9),false,(363849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,0,5, false⟩,[23, 73, 41, 78, 23],⟨areaIndex (0,5,6),false,(68919/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[24, 74, 42, 79, 26, 52, 47],⟨areaIndex (4,6,9),true,(26577/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[79, 602, 639, 43, 6, 595],⟨areaIndex (0,4,7),false,(148253/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[80, 603, 640, 44, 2, 595],⟨areaIndex (0,5,7),false,(602371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[81, 604, 641, 45, 664, 6, 590],⟨areaIndex (1,4,7),false,(576829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[82, 605, 642, 46, 30, 3],⟨areaIndex (4,7,9),true,(193491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[592, 4, 22, 635, 665, 651, 28],⟨areaIndex (0,5,6),true,(81389/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[593, 5, 23, 636, 61, 600],⟨areaIndex (0,6,9),false,(1237/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[594, 6, 24, 637, 594],⟨areaIndex (1,6,9),false,(535243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[19, 21, 628, 48, 671, 670, 669],⟨areaIndex (0,1,7),true,(104851/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(104851/1000000)⟩, ⟨areaIndex (1,6,9),false,(535243/1000000)⟩, ⟨areaIndex (0,6,9),false,(1237/2500)⟩,
   ⟨areaIndex (0,5,6),true,(81389/500000)⟩, ⟨areaIndex (4,7,9),true,(193491/1000000)⟩, ⟨areaIndex (1,4,7),false,(576829/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(602371/1000000)⟩, ⟨areaIndex (0,4,7),false,(148253/250000)⟩, ⟨areaIndex (4,6,9),true,(26577/100000)⟩,
   ⟨areaIndex (0,5,6),false,(68919/250000)⟩, ⟨areaIndex (4,6,9),false,(363849/1000000)⟩, ⟨areaIndex (3,4,6),false,(428459/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[20, 22, 629, 49, 20],⟨areaIndex (3,4,7),false,(23171/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[21, 23, 630, 50, 628, 44, 615],⟨areaIndex (5,6,7),true,(113929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[22, 623, 26, 49, 674, 673, 672],⟨areaIndex (0,1,8),true,(135217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[23, 624, 27, 50, 42, 662, 658],⟨areaIndex (0,5,8),true,(433993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[19, 46, 628, 633, 44, 42],⟨areaIndex (0,2,7),true,(172549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[20, 47, 629, 634, 34, 33],⟨areaIndex (1,2,7),true,(164661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[595, 616, 629, 632, 66, 620, 67],⟨areaIndex (4,5,7),true,(24999/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[6, 49, 624, 628, 637, 30, 630],⟨areaIndex (2,8,9),true,(69399/500000)⟩⟩,
   .regular ⟨.polynomial 88,[3, 52, 632],⟨areaIndex (0,2,8),true,(211443/500000)⟩⟩, .regular ⟨.polynomial 48,[54, 656, 26],⟨areaIndex (0,3,9),true,(46601/125000)⟩⟩,
   .regular ⟨.polynomial 80,[69, 41, 18],⟨areaIndex (0,4,9),true,(12219/15625)⟩⟩, .regular ⟨.polynomial 63,[14, 62, 9],⟨areaIndex (0,5,7),true,(123273/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(123273/250000)⟩, ⟨areaIndex (0,4,9),true,(12219/15625)⟩, ⟨areaIndex (0,3,9),true,(46601/125000)⟩,
   ⟨areaIndex (0,2,8),true,(211443/500000)⟩, ⟨areaIndex (2,8,9),true,(69399/500000)⟩, ⟨areaIndex (4,5,7),true,(24999/200000)⟩,
   ⟨areaIndex (1,2,7),true,(164661/1000000)⟩, ⟨areaIndex (0,2,7),true,(172549/1000000)⟩, ⟨areaIndex (0,5,8),true,(433993/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(135217/1000000)⟩, ⟨areaIndex (5,6,7),true,(113929/1000000)⟩, ⟨areaIndex (3,4,7),false,(23171/40000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 76,[0, 659, 69],⟨areaIndex (0,5,9),true,(764689/1000000)⟩⟩, .regular ⟨.polynomial 64,[15, 660, 623],⟨areaIndex (0,6,7),false,(193/625)⟩⟩,
   .regular ⟨.polynomial 50,[27, 653, 67],⟨areaIndex (1,2,4),true,(298097/500000)⟩⟩, .regular ⟨.polynomial 65,[9, 31, 639],⟨areaIndex (1,2,8),true,(39407/100000)⟩⟩,
   .regular ⟨.polynomial 89,[655, 66, 35],⟨areaIndex (1,4,7),true,(466611/1000000)⟩⟩, .regular ⟨.polynomial 2,[646, 640, 21],⟨areaIndex (2,4,9),true,(379491/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[690, 5, 687, 39, 624],⟨areaIndex (0,1,9),true,(2727/25000)⟩⟩, .regular ⟨.polynomial 4,[59, 643, 10, 648, 34],⟨areaIndex (0,2,7),true,(86529/500000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 644, 4, 649, 35],⟨areaIndex (1,2,7),true,(165877/1000000)⟩⟩, .regular ⟨.polynomial 10,[676, 633, 10, 634, 608],⟨areaIndex (4,5,9),true,(63871/500000)⟩⟩,
   .regular ⟨.polynomial 54,[655, 636, 75, 644, 33],⟨areaIndex (2,4,5),true,(95127/500000)⟩⟩, .regular ⟨.polynomial 84,[691, 31, 54, 662, 24],⟨areaIndex (0,4,6),true,(116093/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(116093/1000000)⟩, ⟨areaIndex (2,4,5),true,(95127/500000)⟩, ⟨areaIndex (4,5,9),true,(63871/500000)⟩,
   ⟨areaIndex (1,2,7),true,(165877/1000000)⟩, ⟨areaIndex (0,2,7),true,(86529/500000)⟩, ⟨areaIndex (0,1,9),true,(2727/25000)⟩,
   ⟨areaIndex (2,4,9),true,(379491/1000000)⟩, ⟨areaIndex (1,4,7),true,(466611/1000000)⟩, ⟨areaIndex (1,2,8),true,(39407/100000)⟩,
   ⟨areaIndex (1,2,4),true,(298097/500000)⟩, ⟨areaIndex (0,6,7),false,(193/625)⟩, ⟨areaIndex (0,5,9),true,(764689/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 95,[0, 76, 55, 638, 34],⟨areaIndex (0,5,6),true,(165353/1000000)⟩⟩, .regular ⟨.polynomial 96,[0, 635, 56, 23, 11],⟨areaIndex (5,6,9),true,(39651/200000)⟩⟩,
   .regular ⟨.polynomial 97,[665, 0, 52, 640, 36],⟨areaIndex (1,5,6),true,(157873/1000000)⟩⟩, .regular ⟨.polynomial 90,[27, 31, 674, 10, 34],⟨areaIndex (1,7,9),true,(26847/250000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 638, 675, 26, 14],⟨areaIndex (5,7,9),true,(182813/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 639, 676, 37, 31],⟨areaIndex (4,7,9),true,(24617/125000)⟩⟩,
   .regular ⟨.polynomial 16,[643, 20, 642, 689, 8, 687, 635],⟨areaIndex (5,8,9),true,(6749/50000)⟩⟩, .regular ⟨.polynomial 98,[29, 20, 641, 686, 2, 7, 38],⟨areaIndex (5,6,9),true,(100307/500000)⟩⟩,
   .regular ⟨.polynomial 68,[17, 63, 14, 700, 676, 8, 628],⟨areaIndex (0,2,6),true,(319893/1000000)⟩⟩, .regular ⟨.polynomial 56,[10, 64, 647, 54, 660, 22, 635],⟨areaIndex (2,4,6),true,(37049/200000)⟩⟩,
   .regular ⟨.polynomial 99,[11, 681, 27, 55, 663, 21, 637],⟨areaIndex (2,5,7),true,(121163/1000000)⟩⟩, .regular ⟨.polynomial 22,[645, 75, 682, 1, 66, 664, 626],⟨areaIndex (0,6,7),true,(27417/125000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(27417/125000)⟩, ⟨areaIndex (2,5,7),true,(121163/1000000)⟩, ⟨areaIndex (2,4,6),true,(37049/200000)⟩,
   ⟨areaIndex (0,2,6),true,(319893/1000000)⟩, ⟨areaIndex (5,6,9),true,(100307/500000)⟩, ⟨areaIndex (5,8,9),true,(6749/50000)⟩,
   ⟨areaIndex (4,7,9),true,(24617/125000)⟩, ⟨areaIndex (5,7,9),true,(182813/1000000)⟩, ⟨areaIndex (1,7,9),true,(26847/250000)⟩,
   ⟨areaIndex (1,5,6),true,(157873/1000000)⟩, ⟨areaIndex (5,6,9),true,(39651/200000)⟩, ⟨areaIndex (0,5,6),true,(165353/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 23,[646, 21, 8, 2, 62, 665, 627],⟨areaIndex (1,6,7),true,(225127/1000000)⟩⟩, .regular ⟨.polynomial 25,[697, 661, 658, 17, 694, 666, 624],⟨areaIndex (2,3,7),true,(70079/500000)⟩⟩,
   .regular ⟨.polynomial 91,[708, 655, 21, 695, 38, 659, 45],⟨areaIndex (1,3,8),true,(106241/1000000)⟩⟩, .regular ⟨.polynomial 92,[24, 656, 668, 0, 18, 660, 44],⟨areaIndex (2,3,8),true,(69997/500000)⟩⟩,
   .regular ⟨.polynomial 94,[40, 652, 56, 29, 37, 10, 636],⟨areaIndex (0,7,8),true,(160013/1000000)⟩⟩, .regular ⟨.polynomial 30,[705, 655, 674, 16, 701, 668, 648],⟨areaIndex (3,5,6),true,(278603/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[18, 13, 73, 35, 31, 40, 48],⟨areaIndex (4,6,9),true,(53327/200000)⟩⟩, .regular ⟨.polynomial 57,[672, 61, 667, 0, 67, 653, 632],⟨areaIndex (4,7,8),true,(202901/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[590, 668, 26, 661, 674, 0, 64],⟨areaIndex (7,8,9),true,(49341/500000)⟩⟩, .regular ⟨.polynomial 79,[12, 21, 11],⟨areaIndex (0,2,4),true,(621231/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 21, 673],⟨areaIndex (0,2,5),true,(289123/500000)⟩⟩, .regular ⟨.polynomial 85,[27, 6, 671],⟨areaIndex (0,2,8),true,(426071/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(426071/1000000)⟩, ⟨areaIndex (0,2,5),true,(289123/500000)⟩, ⟨areaIndex (0,2,4),true,(621231/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(49341/500000)⟩, ⟨areaIndex (4,7,8),true,(202901/1000000)⟩, ⟨areaIndex (4,6,9),true,(53327/200000)⟩,
   ⟨areaIndex (3,5,6),true,(278603/1000000)⟩, ⟨areaIndex (0,7,8),true,(160013/1000000)⟩, ⟨areaIndex (2,3,8),true,(69997/500000)⟩,
   ⟨areaIndex (1,3,8),true,(106241/1000000)⟩, ⟨areaIndex (2,3,7),true,(70079/500000)⟩, ⟨areaIndex (1,6,7),true,(225127/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 35,[24, 12, 67],⟨areaIndex (0,4,7),true,(487769/1000000)⟩⟩, .regular ⟨.polynomial 82,[25, 80, 6],⟨areaIndex (0,4,9),true,(785113/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[25, 14, 48],⟨areaIndex (0,5,7),true,(249309/500000)⟩⟩, .regular ⟨.polynomial 73,[653, 698, 22],⟨areaIndex (0,5,7),false,(601647/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[1, 699, 23],⟨areaIndex (0,5,9),true,(774431/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 700, 663],⟨areaIndex (0,6,9),true,(50667/125000)⟩⟩,
   .regular ⟨.polynomial 74,[13, 701, 9],⟨areaIndex (0,8,9),true,(70339/200000)⟩⟩, .regular ⟨.polynomial 59,[68, 694, 21],⟨areaIndex (1,2,4),true,(299461/500000)⟩⟩,
   .regular ⟨.polynomial 75,[35, 72, 680],⟨areaIndex (1,2,8),true,(197643/500000)⟩⟩, .regular ⟨.polynomial 101,[30, 20, 55],⟨areaIndex (1,5,7),true,(496929/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 30, 668],⟨areaIndex (1,6,9),true,(85103/200000)⟩⟩, .regular ⟨.polynomial 87,[79, 651, 41],⟨areaIndex (3,4,9),false,(675381/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(675381/1000000)⟩, ⟨areaIndex (1,6,9),true,(85103/200000)⟩, ⟨areaIndex (1,5,7),true,(496929/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(197643/500000)⟩, ⟨areaIndex (1,2,4),true,(299461/500000)⟩, ⟨areaIndex (0,8,9),true,(70339/200000)⟩,
   ⟨areaIndex (0,6,9),true,(50667/125000)⟩, ⟨areaIndex (0,5,9),true,(774431/1000000)⟩, ⟨areaIndex (0,5,7),false,(601647/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(249309/500000)⟩, ⟨areaIndex (0,4,9),true,(785113/1000000)⟩, ⟨areaIndex (0,4,7),true,(487769/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 39,[689, 684, 16],⟨areaIndex (2,4,8),true,(388901/1000000)⟩⟩, .regular ⟨.polynomial 93,[682, 678, 17],⟨areaIndex (3,4,7),true,(388901/1000000)⟩⟩,
   .support 43 ⟨areaIndex (2,6,9), areaIndex (0,6,9), areaIndex (0,2,9), (1023/1000)⟩ [687, 64] ⟨areaIndex (0,2,9),true,(72027/500000)⟩, .regular ⟨.polynomial 61,[40],⟨areaIndex (2,3,4),false,(404873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[670, 691, 39, 31, 15, 693, 57],⟨areaIndex (4,6,7),true,(38423/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[671, 692, 40, 32, 10, 57, 34],⟨areaIndex (6,8,9),true,(3237/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[670, 685, 62, 723, 66, 707, 8],⟨areaIndex (1,7,8),true,(137067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[671, 686, 63, 724, 21, 3, 44],⟨areaIndex (2,4,8),false,(552093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,4, false⟩,[671, 25, 14, 44, 671],⟨areaIndex (0,4,6),false,(52031/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[672, 26, 15, 45, 741, 13, 713],⟨areaIndex (1,2,6),true,(326007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,1,4, false⟩,[673, 27, 16, 46, 740, 666],⟨areaIndex (1,4,6),false,(89653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[674, 28, 17, 47, 676, 11],⟨areaIndex (3,4,6),false,(424501/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,4,6),false,(424501/1000000)⟩, ⟨areaIndex (1,4,6),false,(89653/500000)⟩, ⟨areaIndex (1,2,6),true,(326007/1000000)⟩,
   ⟨areaIndex (0,4,6),false,(52031/250000)⟩, ⟨areaIndex (2,4,8),false,(552093/1000000)⟩, ⟨areaIndex (1,7,8),true,(137067/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(3237/20000)⟩, ⟨areaIndex (4,6,7),true,(38423/250000)⟩, ⟨areaIndex (2,3,4),false,(404873/500000)⟩,
   ⟨areaIndex (0,2,9),true,(72027/500000)⟩, ⟨areaIndex (3,4,7),true,(388901/1000000)⟩, ⟨areaIndex (2,4,8),true,(388901/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 6,4,9, false⟩,[675, 29, 18, 48, 675],⟨areaIndex (4,6,9),false,(179333/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,0,5, false⟩,[21, 71, 37, 48, 21],⟨areaIndex (0,5,6),false,(134191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[22, 72, 38, 49, 24, 52, 44],⟨areaIndex (4,6,9),true,(271239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[77, 685, 722, 39, 6, 678],⟨areaIndex (0,4,7),false,(588377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[78, 686, 723, 40, 2, 678],⟨areaIndex (0,5,7),false,(598059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[79, 687, 724, 41, 747, 6, 673],⟨areaIndex (1,4,7),false,(285863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[80, 688, 725, 42, 28, 3],⟨areaIndex (4,7,9),true,(99273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[81, 689, 726, 43, 26, 47],⟨areaIndex (5,7,9),true,(5727/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[676, 5, 21, 719, 61, 683],⟨areaIndex (0,6,9),false,(488433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[677, 6, 22, 720, 677],⟨areaIndex (1,6,9),false,(264887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[18, 20, 711, 44, 754, 753, 752],⟨areaIndex (0,1,7),true,(104891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[19, 21, 712, 45, 710, 41, 697],⟨areaIndex (5,6,7),true,(28579/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(28579/250000)⟩, ⟨areaIndex (0,1,7),true,(104891/1000000)⟩, ⟨areaIndex (1,6,9),false,(264887/500000)⟩,
   ⟨areaIndex (0,6,9),false,(488433/1000000)⟩, ⟨areaIndex (5,7,9),true,(5727/31250)⟩, ⟨areaIndex (4,7,9),true,(99273/500000)⟩,
   ⟨areaIndex (1,4,7),false,(285863/500000)⟩, ⟨areaIndex (0,5,7),false,(598059/1000000)⟩, ⟨areaIndex (0,4,7),false,(588377/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(271239/1000000)⟩, ⟨areaIndex (0,5,6),false,(134191/500000)⟩, ⟨areaIndex (4,6,9),false,(179333/500000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[20, 705, 23, 44, 37, 743, 739],⟨areaIndex (0,5,8),true,(6834/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[17, 41, 709, 714, 39, 37],⟨areaIndex (0,2,7),true,(176417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[18, 42, 710, 715, 30, 29],⟨areaIndex (1,2,7),true,(83737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,4,5, false⟩,[676, 697, 710, 713, 64, 701, 65],⟨areaIndex (4,5,7),true,(31469/250000)⟩⟩,
   .regular ⟨.polynomial 88,[2, 47, 712],⟨areaIndex (0,2,8),true,(42943/100000)⟩⟩, .regular ⟨.polynomial 80,[65, 35, 14],⟨areaIndex (0,4,9),true,(198167/250000)⟩⟩,
   .regular ⟨.polynomial 63,[65, 54, 6],⟨areaIndex (0,5,7),true,(99801/200000)⟩⟩, .regular ⟨.polynomial 76,[0, 738, 11],⟨areaIndex (0,5,9),true,(775269/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 739, 702],⟨areaIndex (0,6,7),false,(302433/1000000)⟩⟩, .regular ⟨.polynomial 50,[23, 732, 59],⟨areaIndex (1,2,4),true,(151063/250000)⟩⟩,
   .regular ⟨.polynomial 65,[7, 27, 718],⟨areaIndex (1,2,8),true,(397541/1000000)⟩⟩, .regular ⟨.polynomial 89,[734, 58, 30],⟨areaIndex (1,4,7),true,(471819/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(471819/1000000)⟩, ⟨areaIndex (1,2,8),true,(397541/1000000)⟩, ⟨areaIndex (1,2,4),true,(151063/250000)⟩,
   ⟨areaIndex (0,6,7),false,(302433/1000000)⟩, ⟨areaIndex (0,5,9),true,(775269/1000000)⟩, ⟨areaIndex (0,5,7),true,(99801/200000)⟩,
   ⟨areaIndex (0,4,9),true,(198167/250000)⟩, ⟨areaIndex (0,2,8),true,(42943/100000)⟩, ⟨areaIndex (4,5,7),true,(31469/250000)⟩,
   ⟨areaIndex (1,2,7),true,(83737/500000)⟩, ⟨areaIndex (0,2,7),true,(176417/1000000)⟩, ⟨areaIndex (0,5,8),true,(6834/15625)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 102,[69, 59, 12],⟨areaIndex (1,5,7),true,(124329/250000)⟩⟩, .regular ⟨.polynomial 2,[726, 720, 18],⟨areaIndex (2,4,9),true,(192273/500000)⟩⟩,
   .regular ⟨.polynomial 103,[63, 721, 18],⟨areaIndex (2,5,9),true,(397427/1000000)⟩⟩, .regular ⟨.polynomial 77,[771, 7, 768, 36, 705],⟨areaIndex (0,1,9),true,(4421/40000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 724, 11, 729, 32],⟨areaIndex (0,2,7),true,(176983/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 725, 6, 730, 33],⟨areaIndex (1,2,7),true,(168751/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[757, 714, 12, 715, 689],⟨areaIndex (4,5,9),true,(64649/500000)⟩⟩, .regular ⟨.polynomial 54,[736, 717, 69, 725, 31],⟨areaIndex (2,4,5),true,(1541/8000)⟩⟩,
   .regular ⟨.polynomial 84,[772, 29, 50, 743, 22],⟨areaIndex (0,4,6),true,(11877/100000)⟩⟩, .regular ⟨.polynomial 95,[0, 73, 51, 719, 32],⟨areaIndex (0,5,6),true,(171533/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[23, 27, 753, 10, 30],⟨areaIndex (1,7,9),true,(109971/1000000)⟩⟩, .regular ⟨.polynomial 67,[16, 717, 754, 23, 14],⟨areaIndex (5,7,9),true,(188599/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(188599/1000000)⟩, ⟨areaIndex (1,7,9),true,(109971/1000000)⟩, ⟨areaIndex (0,5,6),true,(171533/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(11877/100000)⟩, ⟨areaIndex (2,4,5),true,(1541/8000)⟩, ⟨areaIndex (4,5,9),true,(64649/500000)⟩,
   ⟨areaIndex (1,2,7),true,(168751/1000000)⟩, ⟨areaIndex (0,2,7),true,(176983/1000000)⟩, ⟨areaIndex (0,1,9),true,(4421/40000)⟩,
   ⟨areaIndex (2,5,9),true,(397427/1000000)⟩, ⟨areaIndex (2,4,9),true,(192273/500000)⟩, ⟨areaIndex (1,5,7),true,(124329/250000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 13,[18, 718, 755, 33, 27],⟨areaIndex (4,7,9),true,(202573/1000000)⟩⟩, .regular ⟨.polynomial 98,[25, 19, 719, 764, 1, 4, 33],⟨areaIndex (5,6,9),true,(103389/500000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 56, 12, 778, 754, 5, 706],⟨areaIndex (0,2,6),true,(326319/1000000)⟩⟩, .regular ⟨.polynomial 56,[7, 57, 725, 48, 738, 21, 713],⟨areaIndex (2,4,6),true,(94131/500000)⟩⟩,
   .regular ⟨.polynomial 22,[722, 66, 759, 0, 58, 741, 703],⟨areaIndex (0,6,7),true,(5561/25000)⟩⟩, .regular ⟨.polynomial 23,[723, 19, 6, 1, 54, 742, 704],⟨areaIndex (1,6,7),true,(229317/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[774, 738, 735, 13, 771, 743, 701],⟨areaIndex (2,3,7),true,(140731/1000000)⟩⟩, .regular ⟨.polynomial 104,[784, 732, 18, 772, 32, 734, 38],⟨areaIndex (1,3,8),true,(54053/500000)⟩⟩,
   .regular ⟨.polynomial 92,[22, 733, 745, 0, 14, 737, 38],⟨areaIndex (2,3,8),true,(5733/40000)⟩⟩, .regular ⟨.polynomial 30,[781, 731, 750, 11, 777, 744, 724],⟨areaIndex (3,5,6),true,(35489/125000)⟩⟩,
   .regular ⟨.polynomial 100,[13, 10, 64, 30, 28, 34, 41],⟨areaIndex (4,6,9),true,(274281/1000000)⟩⟩, .regular ⟨.polynomial 57,[748, 53, 743, 0, 58, 729, 708],⟨areaIndex (4,7,8),true,(51373/250000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(51373/250000)⟩, ⟨areaIndex (4,6,9),true,(274281/1000000)⟩, ⟨areaIndex (3,5,6),true,(35489/125000)⟩,
   ⟨areaIndex (2,3,8),true,(5733/40000)⟩, ⟨areaIndex (1,3,8),true,(54053/500000)⟩, ⟨areaIndex (2,3,7),true,(140731/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(229317/1000000)⟩, ⟨areaIndex (0,6,7),true,(5561/25000)⟩, ⟨areaIndex (2,4,6),true,(94131/500000)⟩,
   ⟨areaIndex (0,2,6),true,(326319/1000000)⟩, ⟨areaIndex (5,6,9),true,(103389/500000)⟩, ⟨areaIndex (4,7,9),true,(202573/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 79,[9, 15, 8],⟨areaIndex (0,2,4),true,(633351/1000000)⟩⟩, .regular ⟨.polynomial 82,[16, 724, 2],⟨areaIndex (0,6,9),false,(121761/250000)⟩⟩,
   .regular ⟨.polynomial 82,[17, 68, 3],⟨areaIndex (0,4,9),true,(798387/1000000)⟩⟩, .regular ⟨.polynomial 72,[17, 10, 39],⟨areaIndex (0,5,7),true,(508289/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[726, 771, 16],⟨areaIndex (0,5,7),false,(595861/1000000)⟩⟩, .regular ⟨.polynomial 73,[1, 772, 17],⟨areaIndex (0,5,9),true,(12342/15625)⟩⟩,
   .regular ⟨.polynomial 36,[13, 773, 736],⟨areaIndex (0,6,9),true,(10211/25000)⟩⟩, .regular ⟨.polynomial 59,[57, 766, 15],⟨areaIndex (1,2,4),true,(607269/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[0, 724, 30],⟨areaIndex (1,2,9),true,(48901/500000)⟩⟩, .regular ⟨.polynomial 75,[27, 62, 753],⟨areaIndex (1,2,8),true,(199409/500000)⟩⟩,
   .regular ⟨.polynomial 60,[769, 16, 65],⟨areaIndex (1,4,7),true,(476009/1000000)⟩⟩, .regular ⟨.polynomial 86,[770, 72, 12],⟨areaIndex (1,4,9),true,(198199/250000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(198199/250000)⟩, ⟨areaIndex (1,4,7),true,(476009/1000000)⟩, ⟨areaIndex (1,2,8),true,(199409/500000)⟩,
   ⟨areaIndex (1,2,9),true,(48901/500000)⟩, ⟨areaIndex (1,2,4),true,(607269/1000000)⟩, ⟨areaIndex (0,6,9),true,(10211/25000)⟩,
   ⟨areaIndex (0,5,9),true,(12342/15625)⟩, ⟨areaIndex (0,5,7),false,(595861/1000000)⟩, ⟨areaIndex (0,5,7),true,(508289/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(798387/1000000)⟩, ⟨areaIndex (0,6,9),false,(121761/250000)⟩, ⟨areaIndex (0,2,4),true,(633351/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 37,[18, 25, 742],⟨areaIndex (1,6,9),true,(13509/31250)⟩⟩, .regular ⟨.polynomial 106,[676, 725, 34],⟨areaIndex (3,5,9),false,(75253/100000)⟩⟩,
   .regular ⟨.polynomial 40,[763, 757, 25],⟨areaIndex (2,4,9),true,(388573/1000000)⟩⟩, .regular ⟨.polynomial 93,[756, 752, 15],⟨areaIndex (3,4,7),true,(97873/250000)⟩⟩,
   .regular ⟨.polynomial 61,[32],⟨areaIndex (2,3,4),false,(6459/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[743, 764, 31, 26, 797, 770, 759],⟨areaIndex (3,4,6),true,(11941/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[742, 757, 53, 795, 17, 1, 34],⟨areaIndex (2,4,8),false,(34293/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[742, 20, 12, 34, 811, 11, 10],⟨areaIndex (1,2,6),true,(332313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,3,5, true⟩,[743, 21, 13, 35, 744, 762, 6],⟨areaIndex (3,5,6),false,(25639/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,0,5, false⟩,[16, 57, 28, 35, 16],⟨areaIndex (0,5,6),false,(51821/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,4,9, true⟩,[17, 58, 29, 36, 19, 39, 33],⟨areaIndex (4,6,9),true,(69689/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[21, 753, 790, 30, 17, 33],⟨areaIndex (5,7,9),true,(190311/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(190311/1000000)⟩, ⟨areaIndex (4,6,9),true,(69689/250000)⟩, ⟨areaIndex (0,5,6),false,(51821/200000)⟩,
   ⟨areaIndex (3,5,6),false,(25639/62500)⟩, ⟨areaIndex (1,2,6),true,(332313/1000000)⟩, ⟨areaIndex (2,4,8),false,(34293/62500)⟩,
   ⟨areaIndex (3,4,6),true,(11941/40000)⟩, ⟨areaIndex (2,3,4),false,(6459/8000)⟩, ⟨areaIndex (3,4,7),true,(97873/250000)⟩,
   ⟨areaIndex (2,4,9),true,(388573/1000000)⟩, ⟨areaIndex (3,5,9),false,(75253/100000)⟩, ⟨areaIndex (1,6,9),true,(13509/31250)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,9, true⟩,[740, 1, 11, 783, 44, 747],⟨areaIndex (0,6,9),false,(95933/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,1,9, true⟩,[741, 2, 12, 784, 741],⟨areaIndex (1,6,9),false,(522257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,0,9, true⟩,[0, 756, 39, 32, 46, 1],⟨areaIndex (0,7,9),false,(163953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[10, 11, 776, 32, 774, 29, 761],⟨areaIndex (5,6,7),true,(11499/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[9, 28, 772, 777, 20, 18],⟨areaIndex (1,2,7),true,(85263/500000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(85263/500000)⟩, ⟨areaIndex (5,6,7),true,(11499/100000)⟩, ⟨areaIndex (0,7,9),false,(163953/1000000)⟩,
   ⟨areaIndex (1,6,9),false,(522257/1000000)⟩, ⟨areaIndex (0,6,9),false,(95933/200000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,6),true,(11877/100000)⟩, ⟨areaIndex (0,4,9),true,(798387/1000000)⟩, ⟨areaIndex (0,5,6),false,(51821/200000)⟩,
   ⟨areaIndex (0,5,7),true,(508289/1000000)⟩, ⟨areaIndex (0,5,9),true,(12342/15625)⟩, ⟨areaIndex (0,6,9),true,(10211/25000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(163953/1000000)⟩, ⟨areaIndex (1,2,4),true,(607269/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(332313/1000000)⟩, ⟨areaIndex (1,2,7),true,(85263/500000)⟩, ⟨areaIndex (1,2,9),true,(48901/500000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(476009/1000000)⟩, ⟨areaIndex (1,4,9),true,(198199/250000)⟩,
   ⟨areaIndex (1,6,9),true,(13509/31250)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,8),true,(5733/40000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(1541/8000)⟩,
   ⟨areaIndex (2,4,6),true,(94131/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(388573/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(11941/40000)⟩, ⟨areaIndex (3,4,7),true,(97873/250000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,6),false,(25639/62500)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(69689/250000)⟩, ⟨areaIndex (5,6,7),true,(11499/100000)⟩,
   ⟨areaIndex (5,6,9),true,(103389/500000)⟩, ⟨areaIndex (5,7,9),true,(190311/1000000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩]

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
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hsub : exported.all (state61.contains) = true := by decide +kernel
  intro e he
  exact hb62 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlppStage0
