module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((937353/4000000),(697543/2000000)), ((105987/1000000),(266491/1000000)), ((1382651/2000000),(881577/1000000)), ((131659/200000),(907/1000)), ((105987/1000000),(266491/1000000)), ((321717/400000),(199473/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((452567/1000000),(769289/1000000)), ((42581/200000),(566779/1000000)), ((352143/500000),(87867/100000)), ((118417/200000),(416869/500000)), ((839573/1000000),(1)), ((23981/200000),(680741/2000000))]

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
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (1,6,8) false, Bracket.fact (1,4,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(129768346087/500000000000)⟩, ⟨areaIndex (2,3,5),false,(373957348477/400000000000)⟩, ⟨areaIndex (2,3,4),false,(1679153039/2000000000)⟩,
   ⟨areaIndex (1,3,5),false,(197557496949/200000000000)⟩, ⟨areaIndex (1,3,4),false,(894013/1000000)⟩, ⟨areaIndex (1,2,8),false,(32331942771/50000000000)⟩,
   ⟨areaIndex (1,2,5),false,(15470926407/20000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(3052107/4000000)⟩,
   ⟨areaIndex (0,4,9),false,(3184628724903/4000000000000)⟩, ⟨areaIndex (0,3,5),false,(3052107/4000000)⟩, ⟨areaIndex (0,3,4),false,(2882911383751/4000000000000)⟩,
   ⟨areaIndex (0,2,8),false,(2937292094133/4000000000000)⟩, ⟨areaIndex (0,2,5),false,(2690667332739/4000000000000)⟩, ⟨areaIndex (0,2,4),false,(1474877646321/2000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(1681785812689/2000000000000)⟩, ⟨areaIndex (0,1,7),false,(163201557573/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(635849/2000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(34514467983/100000000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(87559/200000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(306154192091/400000000000)⟩,
   ⟨areaIndex (1,3,4),true,(733509/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(849669/2000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(160408531503/500000000000)⟩, ⟨areaIndex (0,4,8),true,(658823815599/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(3298884796453/8000000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(629826566171/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(1948704453389/4000000000000)⟩, ⟨areaIndex (0,2,3),true,(4219442897377/8000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(332497272683/2000000000000)⟩, ⟨areaIndex (0,1,8),true,(811830614127/4000000000000)⟩, ⟨areaIndex (0,1,7),true,(50170995281/500000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105987/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(1117088616249/4000000000000)⟩, ⟨areaIndex (0,1,2),true,(796439786157/8000000000000)⟩]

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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (373957348477/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (3052107/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (3184628724903/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (3052107/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (2882911383751/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (2937292094133/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (2690667332739/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (1474877646321/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (1681785812689/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (163201557573/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (635849/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (34514467983/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (87559/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (849669/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (160408531503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (658823815599/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (3298884796453/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (629826566171/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1948704453389/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (4219442897377/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (332497272683/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (811830614127/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (50170995281/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105987/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (1117088616249/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (796439786157/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 6 0 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 0 3 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 4 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 8 0 2 4 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 6 7 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,4,6,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,4,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[(0,1,8),(0,1,7)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (1,2,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,4,7) 6

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨1,2,4,6,8⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 7 1 3 4 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 6 0 2 3 4

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,3,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,3,6) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨1,4,6,8,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,4,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,3,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[60, 58, 28],⟨areaIndex (0,3,4),true,(515411/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 61, 29],⟨areaIndex (0,4,8),false,(66841/125000)⟩⟩,
   .regular ⟨.polynomial 1,[62, 59, 29],⟨areaIndex (0,3,5),true,(506817/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 43, 31],⟨areaIndex (2,4,8),false,(653577/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[68, 35, 65, 42, 0],⟨areaIndex (0,2,7),true,(63999/500000)⟩⟩, .regular ⟨.polynomial 4,[60, 36, 58, 43, 1],⟨areaIndex (1,2,7),true,(100151/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[78, 34, 66, 57, 17],⟨areaIndex (1,3,8),true,(26137/200000)⟩⟩, .regular ⟨.polynomial 6,[72, 35, 67, 48, 18],⟨areaIndex (2,3,8),true,(19701/125000)⟩⟩,
   .regular ⟨.polynomial 6,[19, 8, 68, 49, 73],⟨areaIndex (3,4,8),false,(58071/250000)⟩⟩, .regular ⟨.polynomial 7,[80, 38, 68, 60, 20],⟨areaIndex (1,4,5),true,(4333/40000)⟩⟩,
   .regular ⟨.polynomial 8,[74, 39, 69, 51, 21],⟨areaIndex (2,4,5),true,(76207/500000)⟩⟩, .regular ⟨.polynomial 9,[77, 29, 67, 55, 19],⟨areaIndex (1,7,9),true,(104849/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(104849/1000000)⟩, ⟨areaIndex (2,4,5),true,(76207/500000)⟩, ⟨areaIndex (1,4,5),true,(4333/40000)⟩,
   ⟨areaIndex (3,4,8),false,(58071/250000)⟩, ⟨areaIndex (2,3,8),true,(19701/125000)⟩, ⟨areaIndex (1,3,8),true,(26137/200000)⟩,
   ⟨areaIndex (1,2,7),true,(100151/1000000)⟩, ⟨areaIndex (0,2,7),true,(63999/500000)⟩, ⟨areaIndex (2,4,8),false,(653577/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(506817/1000000)⟩, ⟨areaIndex (0,4,8),false,(66841/125000)⟩, ⟨areaIndex (0,3,4),true,(515411/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[50, 5, 43, 63, 49, 61, 19],⟨areaIndex (4,7,8),true,(76597/500000)⟩⟩, .regular ⟨.polynomial 11,[48, 6, 44, 63, 47, 62, 20],⟨areaIndex (5,7,8),true,(166329/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 56, 42, 83, 74, 62, 12],⟨areaIndex (1,3,6),true,(121989/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 46, 43, 10, 75, 53, 13],⟨areaIndex (2,3,7),true,(32019/250000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 10, 6, 0, 66, 54, 20],⟨areaIndex (2,5,7),true,(26389/250000)⟩⟩, .regular ⟨.polynomial 15,[81, 41, 55, 77, 12, 45, 17],⟨areaIndex (0,4,7),true,(793/3125)⟩⟩,
   .regular ⟨.polynomial 16,[59, 37, 47, 51, 7, 43, 19],⟨areaIndex (4,6,7),true,(93449/1000000)⟩⟩, .regular ⟨.polynomial 17,[60, 37, 48, 49, 8, 42, 20],⟨areaIndex (4,7,9),true,(93449/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[68, 63, 1],⟨areaIndex (1,4,7),true,(279449/1000000)⟩⟩, .regular ⟨.polynomial 19,[59, 52, 8],⟨areaIndex (2,4,8),true,(169597/500000)⟩⟩,
   .regular ⟨.polynomial 20,[50, 46, 9],⟨areaIndex (3,4,7),true,(169597/500000)⟩⟩, .support 21 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [90, 39] ⟨areaIndex (0,7,8),true,(138201/1000000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(138201/1000000)⟩, ⟨areaIndex (3,4,7),true,(169597/500000)⟩, ⟨areaIndex (2,4,8),true,(169597/500000)⟩,
   ⟨areaIndex (1,4,7),true,(279449/1000000)⟩, ⟨areaIndex (4,7,9),true,(93449/1000000)⟩, ⟨areaIndex (4,6,7),true,(93449/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(793/3125)⟩, ⟨areaIndex (2,5,7),true,(26389/250000)⟩, ⟨areaIndex (2,3,7),true,(32019/250000)⟩,
   ⟨areaIndex (1,3,6),true,(121989/1000000)⟩, ⟨areaIndex (5,7,8),true,(166329/1000000)⟩, ⟨areaIndex (4,7,8),true,(76597/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[37, 56, 1, 20, 84, 14, 45],⟨areaIndex (4,5,7),true,(104181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[37, 54, 84, 86, 97, 30],⟨areaIndex (1,4,8),false,(649617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[38, 55, 85, 87, 95, 76, 6],⟨areaIndex (1,7,8),true,(59003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[38, 55, 85, 88, 43, 41],⟨areaIndex (0,2,8),false,(717899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[39, 56, 86, 89, 99, 32],⟨areaIndex (1,5,8),false,(45979/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[40, 57, 87, 90, 94, 32, 19],⟨areaIndex (2,4,8),false,(278481/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[41, 58, 88, 91, 94, 6],⟨areaIndex (2,5,8),false,(323761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[41, 12, 88, 14, 105, 87, 84],⟨areaIndex (1,2,7),true,(132531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[40, 17, 82, 0, 100, 94, 93],⟨areaIndex (0,7,8),true,(19511/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[40, 70, 79, 88, 85, 75, 63],⟨areaIndex (3,4,6),true,(242261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[41, 71, 80, 89, 14, 73, 9],⟨areaIndex (4,6,7),true,(2919/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(2919/25000)⟩, ⟨areaIndex (3,4,6),true,(242261/1000000)⟩, ⟨areaIndex (0,7,8),true,(19511/125000)⟩,
   ⟨areaIndex (1,2,7),true,(132531/1000000)⟩, ⟨areaIndex (2,5,8),false,(323761/500000)⟩, ⟨areaIndex (2,4,8),false,(278481/500000)⟩,
   ⟨areaIndex (1,5,8),false,(45979/62500)⟩, ⟨areaIndex (0,2,8),false,(717899/1000000)⟩, ⟨areaIndex (1,7,8),true,(59003/500000)⟩,
   ⟨areaIndex (1,4,8),false,(649617/1000000)⟩, ⟨areaIndex (4,5,7),true,(104181/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[42, 72, 81, 90, 83, 14, 56],⟨areaIndex (4,6,8),true,(164051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[42, 68, 9, 4, 27, 26, 57],⟨areaIndex (4,5,7),true,(53023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[42, 3, 86, 23, 108, 35, 97],⟨areaIndex (0,5,6),true,(136047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,1,3, false⟩,[12, 2, 81, 87, 90, 32],⟨areaIndex (1,3,6),true,(123719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[42, 17, 78, 24, 113, 112, 111],⟨areaIndex (0,1,7),true,(120443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[10, 28, 72, 79, 105, 102],⟨areaIndex (0,2,7),true,(75101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[11, 29, 73, 80, 44, 33],⟨areaIndex (3,4,7),false,(597983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 29, 74, 26, 82, 69, 65],⟨areaIndex (3,7,9),true,(15663/125000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 16, 75],⟨areaIndex (1,2,8),true,(343537/1000000)⟩⟩, .regular ⟨.polynomial 24,[93, 88, 9],⟨areaIndex (1,4,7),true,(7569/25000)⟩⟩,
   .regular ⟨.polynomial 25,[101, 88, 1, 94, 19],⟨areaIndex (1,2,6),true,(110001/1000000)⟩⟩, .regular ⟨.polynomial 26,[97, 95, 7, 37, 51],⟨areaIndex (1,5,6),true,(9461/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(9461/100000)⟩, ⟨areaIndex (1,2,6),true,(110001/1000000)⟩, ⟨areaIndex (1,4,7),true,(7569/25000)⟩,
   ⟨areaIndex (1,2,8),true,(343537/1000000)⟩, ⟨areaIndex (3,7,9),true,(15663/125000)⟩, ⟨areaIndex (3,4,7),false,(597983/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(75101/500000)⟩, ⟨areaIndex (0,1,7),true,(120443/1000000)⟩, ⟨areaIndex (1,3,6),true,(123719/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(136047/1000000)⟩, ⟨areaIndex (4,5,7),true,(53023/500000)⟩, ⟨areaIndex (4,6,8),true,(164051/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[120, 25, 47, 97, 52],⟨areaIndex (0,3,7),true,(159573/1000000)⟩⟩, .regular ⟨.polynomial 10,[87, 42, 80, 100, 27, 98, 56],⟨areaIndex (4,7,8),true,(8063/50000)⟩⟩,
   .regular ⟨.polynomial 28,[101, 81, 78, 17, 43, 88, 23],⟨areaIndex (2,3,7),true,(35673/250000)⟩⟩, .regular ⟨.polynomial 15,[115, 75, 89, 111, 9, 79, 51],⟨areaIndex (0,4,7),true,(261717/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[117, 73, 93, 13, 51, 88, 66],⟨areaIndex (3,5,6),true,(64887/250000)⟩⟩, .regular ⟨.polynomial 17,[94, 71, 82, 83, 42, 9, 28],⟨areaIndex (4,7,9),true,(12719/125000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 110, 10],⟨areaIndex (0,3,9),true,(377877/1000000)⟩⟩, .regular ⟨.polynomial 19,[93, 86, 5],⟨areaIndex (2,4,8),true,(17363/50000)⟩⟩,
   .regular ⟨.polynomial 20,[84, 80, 6],⟨areaIndex (3,4,7),true,(17363/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[70, 93, 18, 119, 56, 98, 86],⟨areaIndex (3,4,6),true,(272953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,1,5, false⟩,[29, 89, 24, 16, 128, 64, 28],⟨areaIndex (1,5,7),false,(163341/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[30, 90, 25, 17, 4, 98, 81],⟨areaIndex (3,7,9),true,(8119/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(8119/62500)⟩, ⟨areaIndex (1,5,7),false,(163341/250000)⟩, ⟨areaIndex (3,4,6),true,(272953/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(17363/50000)⟩, ⟨areaIndex (2,4,8),true,(17363/50000)⟩, ⟨areaIndex (0,3,9),true,(377877/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(12719/125000)⟩, ⟨areaIndex (3,5,6),true,(64887/250000)⟩, ⟨areaIndex (0,4,7),true,(261717/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(35673/250000)⟩, ⟨areaIndex (4,7,8),true,(8063/50000)⟩, ⟨areaIndex (0,3,7),true,(159573/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[71, 88, 118, 120, 19, 109, 14],⟨areaIndex (1,7,8),true,(123607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[70, 7, 117, 9, 134, 116, 113],⟨areaIndex (1,2,7),true,(132599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[69, 11, 111, 0, 129, 123, 122],⟨areaIndex (0,7,8),true,(39601/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[69, 99, 15, 16, 17, 101, 25],⟨areaIndex (4,6,7),true,(120073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[69, 95, 3, 2, 54, 53, 84],⟨areaIndex (4,5,7),true,(106561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[67, 8, 103, 14, 138, 137, 136],⟨areaIndex (0,1,7),true,(24111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[68, 9, 104, 15, 102, 13, 87],⟨areaIndex (5,6,7),true,(13931/125000)⟩⟩, .regular ⟨.polynomial 23,[5, 6, 98],⟨areaIndex (1,2,8),true,(174603/500000)⟩⟩,
   .regular ⟨.polynomial 24,[116, 111, 4],⟨areaIndex (1,4,7),true,(306073/1000000)⟩⟩, .regular ⟨.polynomial 25,[124, 111, 1, 117, 42],⟨areaIndex (1,2,6),true,(27703/250000)⟩⟩,
   .regular ⟨.polynomial 27,[142, 13, 69, 119, 74],⟨areaIndex (0,3,7),true,(162093/1000000)⟩⟩, .regular ⟨.polynomial 10,[109, 64, 102, 122, 15, 120, 78],⟨areaIndex (4,7,8),true,(162341/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(162341/1000000)⟩, ⟨areaIndex (0,3,7),true,(162093/1000000)⟩, ⟨areaIndex (1,2,6),true,(27703/250000)⟩,
   ⟨areaIndex (1,4,7),true,(306073/1000000)⟩, ⟨areaIndex (1,2,8),true,(174603/500000)⟩, ⟨areaIndex (5,6,7),true,(13931/125000)⟩,
   ⟨areaIndex (0,1,7),true,(24111/200000)⟩, ⟨areaIndex (4,5,7),true,(106561/1000000)⟩, ⟨areaIndex (4,6,7),true,(120073/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(39601/250000)⟩, ⟨areaIndex (1,2,7),true,(132599/1000000)⟩, ⟨areaIndex (1,7,8),true,(123607/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[123, 103, 100, 10, 65, 110, 45],⟨areaIndex (2,3,7),true,(71351/500000)⟩⟩, .regular ⟨.polynomial 17,[114, 91, 102, 103, 62, 13, 48],⟨areaIndex (4,7,9),true,(4101/40000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 130, 14],⟨areaIndex (0,3,9),true,(384997/1000000)⟩⟩, .regular ⟨.polynomial 19,[113, 106, 3],⟨areaIndex (2,4,8),true,(348341/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[104, 100, 4],⟨areaIndex (3,4,7),true,(348341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[48, 108, 14, 35, 2, 116, 99],⟨areaIndex (3,7,9),true,(65413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[89, 106, 136, 138, 12, 127, 9],⟨areaIndex (1,7,8),true,(124049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[88, 5, 135, 27, 152, 134, 131],⟨areaIndex (1,2,7),true,(66303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[87, 7, 129, 0, 147, 141, 140],⟨areaIndex (0,7,8),true,(31681/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[87, 117, 33, 11, 12, 119, 16],⟨areaIndex (4,6,7),true,(120559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[87, 113, 3, 2, 72, 71, 102],⟨areaIndex (4,5,7),true,(106601/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 4, 114],⟨areaIndex (1,2,8),true,(69931/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(69931/200000)⟩, ⟨areaIndex (4,5,7),true,(106601/1000000)⟩, ⟨areaIndex (4,6,7),true,(120559/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(31681/200000)⟩, ⟨areaIndex (1,2,7),true,(66303/500000)⟩, ⟨areaIndex (1,7,8),true,(124049/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(65413/500000)⟩, ⟨areaIndex (3,4,7),true,(348341/1000000)⟩, ⟨areaIndex (2,4,8),true,(348341/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(384997/1000000)⟩, ⟨areaIndex (4,7,9),true,(4101/40000)⟩, ⟨areaIndex (2,3,7),true,(71351/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[132, 127, 2],⟨areaIndex (1,4,7),true,(306559/1000000)⟩⟩, .regular ⟨.polynomial 25,[140, 127, 1, 133, 58],⟨areaIndex (1,2,6),true,(27719/250000)⟩⟩,
   .regular ⟨.polynomial 27,[158, 9, 85, 135, 90],⟨areaIndex (0,3,7),true,(16243/100000)⟩⟩, .regular ⟨.polynomial 10,[125, 80, 118, 138, 11, 136, 94],⟨areaIndex (4,7,8),true,(81243/500000)⟩⟩,
   .regular ⟨.polynomial 28,[139, 119, 116, 8, 81, 126, 61],⟨areaIndex (2,3,7),true,(142703/1000000)⟩⟩, .regular ⟨.polynomial 17,[130, 107, 118, 119, 78, 11, 64],⟨areaIndex (4,7,9),true,(102679/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 146, 12],⟨areaIndex (0,3,9),true,(24141/62500)⟩⟩, .regular ⟨.polynomial 19,[129, 122, 3],⟨areaIndex (2,4,8),true,(174243/500000)⟩⟩,
   .regular ⟨.polynomial 20,[120, 116, 4],⟨areaIndex (3,4,7),true,(174243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[64, 124, 12, 51, 2, 132, 115],⟨areaIndex (3,7,9),true,(130989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[103, 4, 150, 42, 167, 149, 146],⟨areaIndex (1,2,7),true,(132607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[102, 6, 144, 0, 162, 156, 155],⟨areaIndex (0,7,8),true,(79203/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(79203/500000)⟩, ⟨areaIndex (1,2,7),true,(132607/1000000)⟩, ⟨areaIndex (3,7,9),true,(130989/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(174243/500000)⟩, ⟨areaIndex (2,4,8),true,(174243/500000)⟩, ⟨areaIndex (0,3,9),true,(24141/62500)⟩,
   ⟨areaIndex (4,7,9),true,(102679/1000000)⟩, ⟨areaIndex (2,3,7),true,(142703/1000000)⟩, ⟨areaIndex (4,7,8),true,(81243/500000)⟩,
   ⟨areaIndex (0,3,7),true,(16243/100000)⟩, ⟨areaIndex (1,2,6),true,(27719/250000)⟩, ⟨areaIndex (1,4,7),true,(306559/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[102, 132, 48, 10, 11, 134, 13],⟨areaIndex (4,6,7),true,(7539/62500)⟩⟩, .regular ⟨.polynomial 24,[145, 140, 0],⟨areaIndex (1,4,7),true,(4791/15625)⟩⟩,
   .regular ⟨.polynomial 27,[170, 5, 97, 147, 102],⟨areaIndex (0,3,7),true,(40619/250000)⟩⟩, .regular ⟨.polynomial 10,[137, 92, 130, 150, 7, 148, 106],⟨areaIndex (4,7,8),true,(81253/500000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 156, 6],⟨areaIndex (0,3,9),true,(77293/200000)⟩⟩, .regular ⟨.polynomial 19,[139, 132, 1],⟨areaIndex (2,4,8),true,(174253/500000)⟩⟩,
   .regular ⟨.polynomial 20,[130, 126, 2],⟨areaIndex (3,4,7),true,(174253/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[116, 139, 64, 165, 161, 1, 123],⟨areaIndex (4,6,8),true,(177361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[75, 135, 8, 62, 3, 143, 126],⟨areaIndex (3,7,9),true,(16377/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[116, 133, 163, 165, 39, 154, 7],⟨areaIndex (1,7,8),true,(3103/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[79, 2, 148, 154, 155, 3, 130],⟨areaIndex (3,6,7),true,(64789/500000)⟩⟩, .regular ⟨.polynomial 23,[12, 1, 138],⟨areaIndex (1,2,8),true,(349727/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(349727/1000000)⟩, ⟨areaIndex (3,6,7),true,(64789/500000)⟩, ⟨areaIndex (1,7,8),true,(3103/25000)⟩,
   ⟨areaIndex (3,7,9),true,(16377/125000)⟩, ⟨areaIndex (4,6,8),true,(177361/1000000)⟩, ⟨areaIndex (3,4,7),true,(174253/500000)⟩,
   ⟨areaIndex (2,4,8),true,(174253/500000)⟩, ⟨areaIndex (0,3,9),true,(77293/200000)⟩, ⟨areaIndex (4,7,8),true,(81253/500000)⟩,
   ⟨areaIndex (0,3,7),true,(40619/250000)⟩, ⟨areaIndex (1,4,7),true,(4791/15625)⟩, ⟨areaIndex (4,6,7),true,(7539/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[2, 96, 125],⟨areaIndex (1,8,9),true,(321969/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 142, 2],⟨areaIndex (2,3,6),true,(365281/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[165, 152, 2, 158, 83],⟨areaIndex (1,2,6),true,(110887/1000000)⟩⟩, .regular ⟨.polynomial 33,[159, 2, 157, 153, 84],⟨areaIndex (1,6,9),true,(145447/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[184, 9, 111, 161, 116],⟨areaIndex (0,3,7),true,(81241/500000)⟩⟩, .regular ⟨.polynomial 10,[151, 106, 144, 164, 11, 162, 120],⟨areaIndex (4,7,8),true,(40627/250000)⟩⟩,
   .regular ⟨.polynomial 17,[155, 132, 143, 144, 103, 9, 89],⟨areaIndex (4,7,9),true,(102711/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 171, 10],⟨areaIndex (0,3,9),true,(193249/500000)⟩⟩,
   .regular ⟨.polynomial 34,[154, 146, 1],⟨areaIndex (2,4,9),true,(288711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[88, 148, 21, 75, 1, 156, 139],⟨areaIndex (3,7,9),true,(131021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[75, 4, 142, 146, 157, 1, 148],⟨areaIndex (2,8,9),true,(123437/1000000)⟩⟩, .regular ⟨.polynomial 35,[168, 107, 1],⟨areaIndex (1,3,9),true,(32887/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(32887/100000)⟩, ⟨areaIndex (2,8,9),true,(123437/1000000)⟩, ⟨areaIndex (3,7,9),true,(131021/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(288711/1000000)⟩, ⟨areaIndex (0,3,9),true,(193249/500000)⟩, ⟨areaIndex (4,7,9),true,(102711/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(40627/250000)⟩, ⟨areaIndex (0,3,7),true,(81241/500000)⟩, ⟨areaIndex (1,6,9),true,(145447/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(110887/1000000)⟩, ⟨areaIndex (2,3,6),true,(365281/1000000)⟩, ⟨areaIndex (1,8,9),true,(321969/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,3,9, true⟩,[61, 53, 163, 72, 0, 146, 2],⟨areaIndex (3,6,9),true,(191373/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(191373/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(136047/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(110887/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(145447/1000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,3,6),true,(365281/1000000)⟩, ⟨areaIndex (2,3,8),true,(19701/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(123437/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(272953/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(191373/1000000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhhhStage0
