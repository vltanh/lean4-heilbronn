module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((23981/200000),(937353/4000000)), ((105987/1000000),(266491/1000000)), ((1382651/2000000),(881577/1000000)), ((131659/200000),(907/1000)), ((105987/1000000),(266491/1000000)), ((321717/400000),(199473/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((452567/1000000),(769289/1000000)), ((42581/200000),(566779/1000000)), ((352143/500000),(87867/100000)), ((118417/200000),(416869/500000)), ((839573/1000000),(1)), ((23981/200000),(680741/2000000))]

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
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false, Bracket.fact (3,5,6) true,
   Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (0,6,9) false, Bracket.fact (0,4,6) false, Bracket.fact (1,6,8) false,
   Bracket.fact (1,4,6) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(129768346087/500000000000)⟩, ⟨areaIndex (2,3,4),false,(1679153039/2000000000)⟩, ⟨areaIndex (1,5,9),false,(1855464247857/2000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(894013/1000000)⟩, ⟨areaIndex (1,4,7),false,(331651/500000)⟩, ⟨areaIndex (1,3,4),false,(894013/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(32331942771/50000000000)⟩, ⟨areaIndex (1,2,5),false,(15470926407/20000000000)⟩, ⟨areaIndex (1,2,4),false,(77559/100000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(176019/200000)⟩, ⟨areaIndex (0,4,7),false,(133438122291/200000000000)⟩,
   ⟨areaIndex (0,3,9),false,(157419/200000)⟩, ⟨areaIndex (0,3,5),false,(43873/50000)⟩, ⟨areaIndex (0,3,4),false,(82303265907/100000000000)⟩,
   ⟨areaIndex (0,2,8),false,(734655680991/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(38677427721/50000000000)⟩, ⟨areaIndex (0,2,4),false,(80782511317/100000000000)⟩,
   ⟨areaIndex (0,2,3),false,(3309365510319/4000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(635849/2000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(34514467983/100000000000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(87559/200000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105987/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(306154192091/400000000000)⟩, ⟨areaIndex (1,3,4),true,(733509/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(849669/2000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(802821597831/2000000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(1518040849933/4000000000000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(2345613790323/4000000000000)⟩, ⟨areaIndex (0,2,8),true,(20543874371/50000000000)⟩, ⟨areaIndex (0,2,5),true,(3152191254867/8000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(4433266402019/8000000000000)⟩, ⟨areaIndex (0,2,3),true,(98421547189/200000000000)⟩, ⟨areaIndex (0,1,9),true,(20133800113/200000000000)⟩,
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
  exact ⟨box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (129768346087/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (331651/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (32331942771/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (77559/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (176019/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (133438122291/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (157419/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (734655680991/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (34514467983/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (87559/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105987/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (306154192091/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (802821597831/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (2345613790323/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (3152191254867/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (20133800113/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,4,6,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,4,6,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 4 2 5 6 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 8 1 3 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 2 4 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 2 4 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 2 5 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 4 0 2 6 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 4 0 5 6 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 6 0 4 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 7 0 3 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 7 1 3 4 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 7 1 3 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 9 0 1 3 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 6 1 2 4 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 9 0 1 4 6

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,4,6,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,4,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (1,4,7) 6

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨0,2,4,6,7⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 6 0 1 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 5 6 0 2 3 4

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 7 9 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,3,4,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,4,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,5,7) 6

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨0,5,6,7,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,3,6) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 74, 33],⟨areaIndex (0,4,8),false,(637033/1000000)⟩⟩, .regular ⟨.polynomial 1,[14, 75, 32],⟨areaIndex (0,5,8),false,(34573/50000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 61, 35],⟨areaIndex (1,4,8),false,(708013/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 50, 36],⟨areaIndex (2,4,8),false,(653577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[76, 70, 74, 71, 15],⟨areaIndex (0,6,9),true,(1097/10000)⟩⟩, .regular ⟨.polynomial 5,[62, 54, 59, 56, 2],⟨areaIndex (1,6,9),true,(63903/500000)⟩⟩,
   .regular ⟨.polynomial 6,[84, 42, 82, 51, 2],⟨areaIndex (0,2,7),true,(68659/500000)⟩⟩, .regular ⟨.polynomial 7,[72, 43, 71, 52, 3],⟨areaIndex (1,2,7),true,(100151/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[56, 44, 55, 53, 4],⟨areaIndex (2,3,7),true,(22397/200000)⟩⟩, .regular ⟨.polynomial 9,[95, 42, 83, 71, 23],⟨areaIndex (1,3,8),true,(643/6250)⟩⟩,
   .regular ⟨.polynomial 10,[89, 43, 84, 58, 24],⟨areaIndex (2,3,8),true,(67013/500000)⟩⟩, .regular ⟨.polynomial 11,[59, 40, 2, 44, 11],⟨areaIndex (3,4,7),true,(288809/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(288809/1000000)⟩, ⟨areaIndex (2,3,8),true,(67013/500000)⟩, ⟨areaIndex (1,3,8),true,(643/6250)⟩,
   ⟨areaIndex (2,3,7),true,(22397/200000)⟩, ⟨areaIndex (1,2,7),true,(100151/1000000)⟩, ⟨areaIndex (0,2,7),true,(68659/500000)⟩,
   ⟨areaIndex (1,6,9),true,(63903/500000)⟩, ⟨areaIndex (0,6,9),true,(1097/10000)⟩, ⟨areaIndex (2,4,8),false,(653577/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(708013/1000000)⟩, ⟨areaIndex (0,5,8),false,(34573/50000)⟩, ⟨areaIndex (0,4,8),false,(637033/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[90, 46, 85, 60, 26],⟨areaIndex (2,4,5),true,(141037/1000000)⟩⟩, .regular ⟨.polynomial 13,[86, 34, 83, 37, 12],⟨areaIndex (4,5,9),true,(114893/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[94, 57, 84, 77, 17],⟨areaIndex (0,2,9),true,(103609/1000000)⟩⟩, .regular ⟨.polynomial 15,[57, 85, 52, 88, 55, 87, 32],⟨areaIndex (5,6,9),true,(61361/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 97, 72, 90, 76, 87, 21],⟨areaIndex (0,7,8),true,(111949/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 83, 42, 2, 62, 85, 27],⟨areaIndex (2,5,7),true,(99187/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 8, 54, 80, 62, 78, 27],⟨areaIndex (4,7,8),true,(37367/250000)⟩⟩, .regular ⟨.polynomial 19,[1, 9, 55, 80, 60, 79, 28],⟨areaIndex (5,7,8),true,(163521/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[59, 105, 87, 85, 13, 77, 24],⟨areaIndex (0,2,6),true,(46839/500000)⟩⟩, .regular ⟨.polynomial 21,[5, 106, 16, 79, 89, 78, 24],⟨areaIndex (0,5,6),true,(99747/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[95, 16, 8, 105, 90, 79, 32],⟨areaIndex (1,5,6),true,(98981/1000000)⟩⟩, .regular ⟨.polynomial 23,[98, 59, 56, 16, 97, 68, 22],⟨areaIndex (2,3,7),true,(1863/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(1863/15625)⟩, ⟨areaIndex (1,5,6),true,(98981/1000000)⟩, ⟨areaIndex (0,5,6),true,(99747/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(46839/500000)⟩, ⟨areaIndex (5,7,8),true,(163521/1000000)⟩, ⟨areaIndex (4,7,8),true,(37367/250000)⟩,
   ⟨areaIndex (2,5,7),true,(99187/1000000)⟩, ⟨areaIndex (0,7,8),true,(111949/1000000)⟩, ⟨areaIndex (5,6,9),true,(61361/500000)⟩,
   ⟨areaIndex (0,2,9),true,(103609/1000000)⟩, ⟨areaIndex (4,5,9),true,(114893/1000000)⟩, ⟨areaIndex (2,4,5),true,(141037/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[58, 16, 82, 0, 85, 69, 29],⟨areaIndex (2,5,7),true,(26043/250000)⟩⟩, .regular ⟨.polynomial 25,[87, 61, 58, 17, 15, 70, 22],⟨areaIndex (2,3,7),true,(123017/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[112, 48, 86, 96, 108, 58, 29],⟨areaIndex (0,3,7),true,(957/8000)⟩⟩, .regular ⟨.polynomial 27,[70, 4, 81, 69, 90, 53, 35],⟨areaIndex (5,6,9),true,(64987/500000)⟩⟩,
   .regular ⟨.polynomial 28,[113, 0, 85, 96, 111, 14, 30],⟨areaIndex (0,4,6),true,(19187/200000)⟩⟩, .regular ⟨.polynomial 29,[2, 95, 57],⟨areaIndex (0,3,9),true,(489/1600)⟩⟩,
   .regular ⟨.polynomial 30,[1, 97, 53],⟨areaIndex (0,4,7),true,(56387/200000)⟩⟩, .regular ⟨.polynomial 31,[23, 91, 5],⟨areaIndex (1,2,3),true,(39521/125000)⟩⟩,
   .regular ⟨.polynomial 32,[77, 68, 13],⟨areaIndex (2,4,8),true,(83867/250000)⟩⟩, .regular ⟨.polynomial 33,[8, 69, 13],⟨areaIndex (2,5,8),true,(360693/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[67, 63, 15],⟨areaIndex (3,4,7),true,(83867/250000)⟩⟩, .regular ⟨.polynomial 35,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,7),true,(83867/250000)⟩, ⟨areaIndex (2,5,8),true,(360693/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(83867/250000)⟩, ⟨areaIndex (1,2,3),true,(39521/125000)⟩, ⟨areaIndex (0,4,7),true,(56387/200000)⟩,
   ⟨areaIndex (0,3,9),true,(489/1600)⟩, ⟨areaIndex (0,4,6),true,(19187/200000)⟩, ⟨areaIndex (5,6,9),true,(64987/500000)⟩,
   ⟨areaIndex (0,3,7),true,(957/8000)⟩, ⟨areaIndex (2,3,7),true,(123017/1000000)⟩, ⟨areaIndex (2,5,7),true,(26043/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[54, 10, 9, 29, 109, 23, 70],⟨areaIndex (4,5,7),true,(19989/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[53, 79, 15, 16, 6, 82, 0],⟨areaIndex (4,6,7),true,(23311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[54, 80, 16, 17, 108, 81, 24],⟨areaIndex (4,6,9),true,(205677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,5, false⟩,[54, 75, 22, 32, 55, 37],⟨areaIndex (0,5,7),false,(330141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[55, 76, 23, 33, 10, 86, 67],⟨areaIndex (3,7,9),true,(29979/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[55, 74, 112, 115, 126, 46],⟨areaIndex (1,4,8),false,(169999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[56, 75, 113, 116, 124, 102, 98],⟨areaIndex (1,7,8),true,(114017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[57, 76, 114, 117, 121, 44],⟨areaIndex (2,4,8),false,(29361/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[57, 75, 113, 118, 121, 8],⟨areaIndex (2,5,8),false,(672977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[57, 4, 111, 18, 132, 13, 108],⟨areaIndex (1,2,7),true,(14921/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,1,2, false⟩,[57, 8, 113, 17, 133, 111, 0],⟨areaIndex (1,2,6),true,(71523/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[57, 69, 113, 16, 134, 112, 110],⟨areaIndex (1,2,7),true,(25613/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(25613/200000)⟩, ⟨areaIndex (1,2,6),true,(71523/500000)⟩, ⟨areaIndex (1,2,7),true,(14921/125000)⟩,
   ⟨areaIndex (2,5,8),false,(672977/1000000)⟩, ⟨areaIndex (2,4,8),false,(29361/50000)⟩, ⟨areaIndex (1,7,8),true,(114017/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(169999/250000)⟩, ⟨areaIndex (3,7,9),true,(29979/250000)⟩, ⟨areaIndex (0,5,7),false,(330141/500000)⟩,
   ⟨areaIndex (4,6,9),true,(205677/1000000)⟩, ⟨areaIndex (4,6,7),true,(23311/200000)⟩, ⟨areaIndex (4,5,7),true,(19989/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,1,9, false⟩,[8, 68, 115, 26, 128, 101, 98],⟨areaIndex (1,6,9),true,(17873/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[58, 23, 109, 1, 130, 125, 123],⟨areaIndex (0,7,8),true,(17869/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[59, 24, 110, 2, 108, 37, 84],⟨areaIndex (4,5,7),true,(101739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[58, 93, 28, 4, 107, 96, 0],⟨areaIndex (4,6,7),true,(116977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[58, 88, 9, 4, 110, 39, 76],⟨areaIndex (4,5,7),true,(103337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[58, 86, 108, 43, 140, 71, 70],⟨areaIndex (0,2,8),false,(729357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,4, true⟩,[57, 15, 5, 111, 139, 124],⟨areaIndex (0,4,6),true,(1509/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[58, 16, 6, 112, 139, 128, 123],⟨areaIndex (0,5,6),true,(155519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[57, 21, 101, 30, 143, 142, 141],⟨areaIndex (0,1,7),true,(104203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[13, 38, 93, 102, 135, 133],⟨areaIndex (0,2,7),true,(30567/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,4, false⟩,[14, 39, 94, 103, 75, 57],⟨areaIndex (0,4,7),false,(652839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[15, 40, 95, 104, 107, 48],⟨areaIndex (2,3,7),true,(131137/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(131137/1000000)⟩, ⟨areaIndex (0,4,7),false,(652839/1000000)⟩, ⟨areaIndex (0,2,7),true,(30567/200000)⟩,
   ⟨areaIndex (0,1,7),true,(104203/1000000)⟩, ⟨areaIndex (0,5,6),true,(155519/1000000)⟩, ⟨areaIndex (0,4,6),true,(1509/15625)⟩,
   ⟨areaIndex (0,2,8),false,(729357/1000000)⟩, ⟨areaIndex (4,5,7),true,(103337/1000000)⟩, ⟨areaIndex (4,6,7),true,(116977/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(101739/1000000)⟩, ⟨areaIndex (0,7,8),true,(17869/125000)⟩, ⟨areaIndex (1,6,9),true,(17873/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[15, 40, 96, 35, 106, 90, 87],⟨areaIndex (3,7,9),true,(62041/500000)⟩⟩, .regular ⟨.polynomial 36,[118, 113, 9],⟨areaIndex (1,4,7),true,(302977/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[140, 129, 4, 7, 3],⟨areaIndex (0,2,6),true,(101551/1000000)⟩⟩, .regular ⟨.polynomial 38,[149, 28, 138, 123, 68],⟨areaIndex (0,3,7),true,(25481/200000)⟩⟩,
   .regular ⟨.polynomial 18,[109, 54, 100, 126, 31, 124, 73],⟨areaIndex (4,7,8),true,(31407/200000)⟩⟩, .regular ⟨.polynomial 19,[40, 55, 101, 126, 31, 125, 74],⟨areaIndex (5,7,8),true,(166343/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[100, 18, 124, 6, 127, 111, 71],⟨areaIndex (2,5,7),true,(13561/125000)⟩⟩, .regular ⟨.polynomial 25,[129, 103, 100, 19, 57, 112, 25],⟨areaIndex (2,3,7),true,(2061/15625)⟩⟩,
   .regular ⟨.polynomial 39,[152, 29, 136, 125, 148, 94, 70],⟨areaIndex (0,4,6),true,(100279/1000000)⟩⟩, .regular ⟨.polynomial 40,[148, 95, 117, 13, 144, 111, 86],⟨areaIndex (3,5,6),true,(32221/125000)⟩⟩,
   .regular ⟨.polynomial 41,[118, 89, 104, 105, 57, 9, 34],⟨areaIndex (4,7,9),true,(9999/100000)⟩⟩, .regular ⟨.polynomial 29,[7, 137, 10],⟨areaIndex (0,3,9),true,(344487/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(344487/1000000)⟩, ⟨areaIndex (4,7,9),true,(9999/100000)⟩, ⟨areaIndex (3,5,6),true,(32221/125000)⟩,
   ⟨areaIndex (0,4,6),true,(100279/1000000)⟩, ⟨areaIndex (2,3,7),true,(2061/15625)⟩, ⟨areaIndex (2,5,7),true,(13561/125000)⟩,
   ⟨areaIndex (5,7,8),true,(166343/1000000)⟩, ⟨areaIndex (4,7,8),true,(31407/200000)⟩, ⟨areaIndex (0,3,7),true,(25481/200000)⟩,
   ⟨areaIndex (0,2,6),true,(101551/1000000)⟩, ⟨areaIndex (1,4,7),true,(302977/1000000)⟩, ⟨areaIndex (3,7,9),true,(62041/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 30,[3, 139, 20],⟨areaIndex (0,4,7),true,(19391/62500)⟩⟩, .regular ⟨.polynomial 42,[74, 5, 118],⟨areaIndex (3,4,7),false,(614673/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[119, 110, 9],⟨areaIndex (2,4,8),true,(68607/200000)⟩⟩, .regular ⟨.polynomial 43,[120, 110, 4],⟨areaIndex (2,4,9),true,(28599/100000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 112, 10],⟨areaIndex (2,5,8),true,(367831/1000000)⟩⟩, .regular ⟨.polynomial 34,[110, 106, 12],⟨areaIndex (3,4,7),true,(68607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[94, 120, 22, 15, 153, 126, 112],⟨areaIndex (3,4,6),true,(68287/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[95, 121, 23, 16, 6, 124, 26],⟨areaIndex (4,6,7),true,(30119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[96, 122, 24, 17, 150, 4, 66],⟨areaIndex (4,6,9),true,(109457/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 117, 31, 23, 9, 127, 108],⟨areaIndex (3,7,9),true,(125067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[96, 115, 153, 156, 25, 142, 20],⟨areaIndex (1,7,8),true,(14749/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,0,2, false⟩,[24, 3, 150, 14, 161, 25],⟨areaIndex (0,2,6),true,(51209/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(51209/500000)⟩, ⟨areaIndex (1,7,8),true,(14749/125000)⟩, ⟨areaIndex (3,7,9),true,(125067/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(109457/500000)⟩, ⟨areaIndex (4,6,7),true,(30119/250000)⟩, ⟨areaIndex (3,4,6),true,(68287/250000)⟩,
   ⟨areaIndex (3,4,7),true,(68607/200000)⟩, ⟨areaIndex (2,5,8),true,(367831/1000000)⟩, ⟨areaIndex (2,4,9),true,(28599/100000)⟩,
   ⟨areaIndex (2,4,8),true,(68607/200000)⟩, ⟨areaIndex (3,4,7),false,(614673/1000000)⟩, ⟨areaIndex (0,4,7),true,(19391/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[93, 16, 144, 36, 165, 160, 158],⟨areaIndex (0,7,8),true,(143483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[91, 121, 2, 37, 143, 72, 109],⟨areaIndex (4,5,7),true,(103633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[87, 8, 131, 18, 173, 172, 171],⟨areaIndex (0,1,7),true,(104341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[88, 9, 132, 19, 129, 17, 113],⟨areaIndex (5,6,7),true,(111251/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[145, 140, 8],⟨areaIndex (1,4,7),true,(76619/250000)⟩⟩, .regular ⟨.polynomial 38,[175, 11, 164, 149, 94],⟨areaIndex (0,3,7),true,(128903/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[135, 80, 126, 152, 15, 150, 99],⟨areaIndex (4,7,8),true,(158049/1000000)⟩⟩, .regular ⟨.polynomial 19,[24, 81, 127, 152, 14, 151, 100],⟨areaIndex (5,7,8),true,(8397/50000)⟩⟩,
   .regular ⟨.polynomial 24,[126, 44, 150, 24, 153, 137, 97],⟨areaIndex (2,5,7),true,(54289/500000)⟩⟩, .regular ⟨.polynomial 39,[177, 12, 161, 150, 173, 119, 95],⟨areaIndex (0,4,6),true,(50803/500000)⟩⟩,
   .regular ⟨.polynomial 41,[142, 113, 128, 129, 81, 12, 58],⟨areaIndex (4,7,9),true,(100143/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 161, 13],⟨areaIndex (0,3,9),true,(34697/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(34697/100000)⟩, ⟨areaIndex (4,7,9),true,(100143/1000000)⟩, ⟨areaIndex (0,4,6),true,(50803/500000)⟩,
   ⟨areaIndex (2,5,7),true,(54289/500000)⟩, ⟨areaIndex (5,7,8),true,(8397/50000)⟩, ⟨areaIndex (4,7,8),true,(158049/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(128903/1000000)⟩, ⟨areaIndex (1,4,7),true,(76619/250000)⟩, ⟨areaIndex (5,6,7),true,(111251/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(104341/1000000)⟩, ⟨areaIndex (4,5,7),true,(103633/1000000)⟩, ⟨areaIndex (0,7,8),true,(143483/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[2, 163, 16],⟨areaIndex (0,4,7),true,(157541/500000)⟩⟩, .regular ⟨.polynomial 32,[142, 133, 6],⟨areaIndex (2,4,8),true,(344049/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[143, 133, 3],⟨areaIndex (2,4,9),true,(286143/1000000)⟩⟩, .regular ⟨.polynomial 34,[132, 128, 8],⟨areaIndex (3,4,7),true,(344049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[116, 142, 44, 16, 3, 145, 14],⟨areaIndex (4,6,7),true,(121107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[117, 143, 45, 17, 171, 2, 87],⟨areaIndex (4,6,9),true,(43789/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[48, 138, 17, 44, 6, 148, 129],⟨areaIndex (3,7,9),true,(125383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[117, 136, 174, 177, 16, 163, 14],⟨areaIndex (1,7,8),true,(118403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,0,2, false⟩,[45, 3, 171, 10, 182, 46],⟨areaIndex (0,2,6),true,(102729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[111, 141, 1, 57, 163, 92, 129],⟨areaIndex (4,5,7),true,(103663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[61, 14, 142, 13, 122, 104],⟨areaIndex (0,5,7),false,(653407/1000000)⟩⟩, .regular ⟨.polynomial 44,[0, 174, 19],⟨areaIndex (0,5,6),false,(112289/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,6),false,(112289/250000)⟩, ⟨areaIndex (0,5,7),false,(653407/1000000)⟩, ⟨areaIndex (4,5,7),true,(103663/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(102729/1000000)⟩, ⟨areaIndex (1,7,8),true,(118403/1000000)⟩, ⟨areaIndex (3,7,9),true,(125383/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(43789/200000)⟩, ⟨areaIndex (4,6,7),true,(121107/1000000)⟩, ⟨areaIndex (3,4,7),true,(344049/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(286143/1000000)⟩, ⟨areaIndex (2,4,8),true,(344049/1000000)⟩, ⟨areaIndex (0,4,7),true,(157541/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[165, 160, 7],⟨areaIndex (1,4,7),true,(307107/1000000)⟩⟩, .regular ⟨.polynomial 45,[53, 175, 177, 176, 2],⟨areaIndex (0,6,9),true,(7557/62500)⟩⟩,
   .regular ⟨.polynomial 38,[196, 10, 185, 170, 115],⟨areaIndex (0,3,7),true,(8069/62500)⟩⟩, .regular ⟨.polynomial 18,[156, 101, 147, 173, 13, 171, 120],⟨areaIndex (4,7,8),true,(31637/200000)⟩⟩,
   .regular ⟨.polynomial 39,[196, 10, 180, 169, 192, 138, 114],⟨areaIndex (0,4,6),true,(101609/1000000)⟩⟩, .regular ⟨.polynomial 41,[161, 132, 147, 148, 100, 10, 77],⟨areaIndex (4,7,9),true,(3131/31250)⟩⟩,
   .regular ⟨.polynomial 29,[3, 180, 11],⟨areaIndex (0,3,9),true,(347487/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 182, 14],⟨areaIndex (0,4,7),true,(78929/250000)⟩⟩,
   .regular ⟨.polynomial 32,[161, 152, 4],⟨areaIndex (2,4,8),true,(68837/200000)⟩⟩, .regular ⟨.polynomial 43,[162, 152, 3],⟨areaIndex (2,4,9),true,(17887/62500)⟩⟩,
   .regular ⟨.polynomial 34,[151, 147, 6],⟨areaIndex (3,4,7),true,(68837/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[135, 161, 63, 14, 3, 164, 13],⟨areaIndex (4,6,7),true,(15149/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(15149/125000)⟩, ⟨areaIndex (3,4,7),true,(68837/200000)⟩, ⟨areaIndex (2,4,9),true,(17887/62500)⟩,
   ⟨areaIndex (2,4,8),true,(68837/200000)⟩, ⟨areaIndex (0,4,7),true,(78929/250000)⟩, ⟨areaIndex (0,3,9),true,(347487/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(3131/31250)⟩, ⟨areaIndex (0,4,6),true,(101609/1000000)⟩, ⟨areaIndex (4,7,8),true,(31637/200000)⟩,
   ⟨areaIndex (0,3,7),true,(8069/62500)⟩, ⟨areaIndex (0,6,9),true,(7557/62500)⟩, ⟨areaIndex (1,4,7),true,(307107/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[136, 162, 64, 15, 190, 2, 106],⟨areaIndex (4,6,9),true,(43791/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[67, 157, 36, 63, 6, 167, 148],⟨areaIndex (3,7,9),true,(125449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[136, 155, 193, 196, 35, 182, 13],⟨areaIndex (1,7,8),true,(59237/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[129, 159, 0, 75, 181, 110, 147],⟨areaIndex (4,5,7),true,(25917/250000)⟩⟩,
   .regular ⟨.polynomial 38,[210, 5, 199, 184, 129],⟨areaIndex (0,3,7),true,(129131/1000000)⟩⟩, .regular ⟨.polynomial 18,[170, 115, 161, 187, 8, 185, 134],⟨areaIndex (4,7,8),true,(158203/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[210, 5, 194, 183, 206, 152, 128],⟨areaIndex (0,4,6),true,(10161/100000)⟩⟩, .regular ⟨.polynomial 41,[175, 146, 161, 162, 114, 5, 91],⟨areaIndex (4,7,9),true,(50101/500000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 194, 6],⟨areaIndex (0,3,9),true,(17379/50000)⟩⟩, .regular ⟨.polynomial 30,[2, 196, 9],⟨areaIndex (0,4,7),true,(157901/500000)⟩⟩,
   .regular ⟨.polynomial 32,[175, 166, 4],⟨areaIndex (2,4,8),true,(344203/1000000)⟩⟩, .regular ⟨.polynomial 43,[176, 166, 3],⟨areaIndex (2,4,9),true,(143101/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(143101/500000)⟩, ⟨areaIndex (2,4,8),true,(344203/1000000)⟩, ⟨areaIndex (0,4,7),true,(157901/500000)⟩,
   ⟨areaIndex (0,3,9),true,(17379/50000)⟩, ⟨areaIndex (4,7,9),true,(50101/500000)⟩, ⟨areaIndex (0,4,6),true,(10161/100000)⟩,
   ⟨areaIndex (4,7,8),true,(158203/1000000)⟩, ⟨areaIndex (0,3,7),true,(129131/1000000)⟩, ⟨areaIndex (4,5,7),true,(25917/250000)⟩,
   ⟨areaIndex (1,7,8),true,(59237/500000)⟩, ⟨areaIndex (3,7,9),true,(125449/1000000)⟩, ⟨areaIndex (4,6,9),true,(43791/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[165, 161, 6],⟨areaIndex (3,4,7),true,(344203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[149, 175, 77, 28, 3, 178, 9],⟨areaIndex (4,6,7),true,(121203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[150, 176, 78, 29, 205, 3, 158],⟨areaIndex (4,6,8),true,(177949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[81, 171, 50, 77, 6, 181, 162],⟨areaIndex (3,7,9),true,(125461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,1,2, false⟩,[77, 2, 203, 9, 223, 201, 88],⟨areaIndex (1,2,6),true,(145729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 6,1,9, false⟩,[78, 3, 204, 10, 217, 191, 187],⟨areaIndex (1,6,9),true,(180039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[64, 12, 167, 171, 184, 6, 173],⟨areaIndex (2,8,9),true,(122231/1000000)⟩⟩, .regular ⟨.polynomial 36,[196, 191, 5],⟨areaIndex (1,4,7),true,(307203/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[226, 7, 215, 200, 145],⟨areaIndex (0,3,7),true,(64567/500000)⟩⟩, .regular ⟨.polynomial 18,[186, 131, 177, 203, 10, 201, 150],⟨areaIndex (4,7,8),true,(79103/500000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 208, 6],⟨areaIndex (0,3,9),true,(69519/200000)⟩⟩, .regular ⟨.polynomial 34,[176, 172, 1],⟨areaIndex (3,4,7),true,(172103/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(172103/500000)⟩, ⟨areaIndex (0,3,9),true,(69519/200000)⟩, ⟨areaIndex (4,7,8),true,(79103/500000)⟩,
   ⟨areaIndex (0,3,7),true,(64567/500000)⟩, ⟨areaIndex (1,4,7),true,(307203/1000000)⟩, ⟨areaIndex (2,8,9),true,(122231/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(180039/1000000)⟩, ⟨areaIndex (1,2,6),true,(145729/1000000)⟩, ⟨areaIndex (3,7,9),true,(125461/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(177949/1000000)⟩, ⟨areaIndex (4,6,7),true,(121203/1000000)⟩, ⟨areaIndex (3,4,7),true,(344203/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[90, 180, 59, 86, 1, 190, 171],⟨areaIndex (3,7,9),true,(125463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[159, 178, 216, 219, 58, 205, 5],⟨areaIndex (1,7,8),true,(23697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,3,9, true⟩,[39, 58, 213, 90, 3, 176, 1],⟨areaIndex (3,6,9),true,(190677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[105, 12, 198, 204, 207, 3, 176],⟨areaIndex (3,6,7),true,(31839/250000)⟩⟩,
   .regular ⟨.polynomial 46,[80, 187, 0],⟨areaIndex (2,3,6),true,(17613/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(17613/50000)⟩, ⟨areaIndex (3,6,7),true,(31839/250000)⟩, ⟨areaIndex (3,6,9),true,(190677/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(23697/200000)⟩, ⟨areaIndex (3,7,9),true,(125463/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(155519/1000000)⟩, ⟨areaIndex (0,5,6),false,(112289/250000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(7557/62500)⟩, ⟨areaIndex (1,2,4),false,(77559/100000)⟩,
   ⟨areaIndex (1,2,6),true,(145729/1000000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(180039/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(23697/200000)⟩, ⟨areaIndex (2,3,6),true,(17613/50000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(122231/1000000)⟩, ⟨areaIndex (3,4,6),true,(68287/250000)⟩, ⟨areaIndex (3,6,9),true,(190677/1000000)⟩]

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
  have hsub : exported.all (state12.contains) = true := by decide +kernel
  intro e he
  exact hb13 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhlStage0
